//! An event port serves public text streams. Only the HTTP transport subscribes to them.
//! Dropping the listener retires the routes, then cancels any remaining socket work.

use super::{ColumnValue, DataSink, MAX_REQUEST_BODY_BYTES, Tile, request_path};
use futures_util::stream;
use http_body_util::{BodyExt, Full, Limited, StreamBody, combinators::UnsyncBoxBody};
use hyper::{
    Request, Response,
    body::{Bytes, Frame, Incoming},
    server::conn::http1,
    service::service_fn,
};
use hyper_util::rt::TokioIo;
use smol_str::SmolStr;
use std::{collections::HashMap, convert::Infallible, io, sync::Arc, thread, time::Duration};
use tokio::{
    net::{TcpListener, TcpStream},
    sync::{Notify, broadcast, oneshot, watch},
    task::JoinSet,
    time::timeout,
};

const CLIENTS: usize = 64;
const CONNECTIONS: usize = 256;
const MESSAGES: usize = 32;
const BYTES: usize = 64 * 1024;
const KEEPALIVE: Duration = Duration::from_secs(10);
const PROGRESS: Duration = Duration::from_secs(30);
const SHUTDOWN: Duration = Duration::from_millis(500);

// None retires every subscriber present at an oversized contribution. No bytes
// of an oversized message enter the ring.
type Routes = HashMap<String, broadcast::Sender<Option<SmolStr>>>;
type Body = UnsyncBoxBody<Bytes, Infallible>;

/// A dedicated HTTP/1 listener shared by the event paths on this port.
pub struct EventServer {
    routes: watch::Sender<Routes>,
    worker: Option<(oneshot::Sender<()>, thread::JoinHandle<()>)>,
}

impl EventServer {
    pub(crate) fn new(port: u16) -> Result<Self, Box<dyn std::error::Error + Send + Sync>> {
        Ok(Self::listen(
            std::net::TcpListener::bind((super::BIND_ADDRESS, port))?,
            PROGRESS,
        )?)
    }

    fn listen(listener: std::net::TcpListener, progress: Duration) -> io::Result<Self> {
        listener.set_nonblocking(true)?;
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()?;
        let listener = {
            let _guard = runtime.enter();
            TcpListener::from_std(listener)?
        };
        let (routes, table) = watch::channel(HashMap::new());
        let (stop, closing) = oneshot::channel();
        let worker = thread::Builder::new()
            .name("HTTP events".into())
            .spawn(move || runtime.block_on(serve(listener, table, closing, progress)))?;
        Ok(Self {
            routes,
            worker: Some((stop, worker)),
        })
    }

    pub(crate) fn register(&self, path: String) -> Arc<dyn DataSink> {
        let messages = broadcast::Sender::new(MESSAGES);
        let sink = EventSink(messages.downgrade());
        self.routes
            .send_modify(|routes| assert!(routes.insert(path, messages).is_none()));
        Arc::new(sink)
    }

    pub(crate) fn unregister(&self, path: &str) {
        self.routes.send_modify(|routes| {
            routes.remove(path);
        });
    }
}

impl Drop for EventServer {
    fn drop(&mut self) {
        self.routes.send_modify(HashMap::clear);
        if let Some((stop, worker)) = self.worker.take() {
            let _ = stop.send(());
            let _ = worker.join();
        }
    }
}

struct EventSink(broadcast::WeakSender<Option<SmolStr>>);

impl DataSink for EventSink {
    fn process(&self, tile: &Tile) {
        let Tile::DataFunction { codomain, .. } = tile else {
            unreachable!("events receives a collection of strings")
        };
        let Tile::Scalar(ColumnValue::Strings(messages)) = &**codomain else {
            unreachable!("an event is a string")
        };
        let Some(sender) = self.0.upgrade() else {
            return;
        };
        for message in messages.iter() {
            // A send with no receivers keeps nothing. The scheduler never waits for a socket.
            let _ = sender.send((message.len() <= BYTES).then(|| message.clone()));
        }
    }
}

async fn serve(
    listener: TcpListener,
    table: watch::Receiver<Routes>,
    mut closing: oneshot::Receiver<()>,
    progress: Duration,
) {
    let mut jobs = JoinSet::new();
    loop {
        tokio::select! {
            _ = &mut closing => break,
            _ = jobs.join_next(), if !jobs.is_empty() => (),
            accepted = listener.accept(), if jobs.len() < CONNECTIONS => match accepted {
                Ok((socket, _)) => {
                    jobs.spawn(connection(socket, table.clone(), progress));
                }
                Err(error) => {
                    log::warn!("HTTP events accept failed: {error}");
                    tokio::time::sleep(Duration::from_millis(50)).await;
                }
            }
        }
    }
    drop(listener);
    // A receiver woken by route retirement can finish its HTTP response.
    // Do not let an unread socket or a partial request hold the port.
    let _ = timeout(SHUTDOWN, async {
        while jobs.join_next().await.is_some() {}
    })
    .await;
}

async fn connection(socket: TcpStream, routes: watch::Receiver<Routes>, progress: Duration) {
    let pulse = Arc::new(Notify::new());
    let service = service_fn(|request| async {
        Ok::<_, Infallible>(respond(request, &routes, pulse.clone()).await)
    });
    let mut http = http1::Builder::new()
        .keep_alive(false)
        .serve_connection(TokioIo::new(socket), service);
    // A body frame is requested only while Hyper has room for it. Heartbeats
    // keep idle streams alive. A full socket eventually stops all further polls.
    loop {
        tokio::select! {
            result = &mut http => {
                if let Err(error) = result {
                    log::debug!("HTTP event connection ended: {error}");
                }
                break
            }
            result = timeout(progress, pulse.notified()) => {
                if result.is_err() {
                    break;
                }
            }
        }
    }
}

fn error(status: u16) -> Response<Body> {
    Response::builder()
        .status(status)
        .body(Full::new(Bytes::new()).boxed_unsync())
        .unwrap()
}

async fn respond(
    request: Request<Incoming>,
    routes: &watch::Receiver<Routes>,
    pulse: Arc<Notify>,
) -> Response<Body> {
    if request.method() != hyper::Method::GET {
        return error(404);
    }
    let Ok(path) = request_path(&request.uri().to_string()) else {
        return error(400);
    };
    let Some(route) = routes.borrow().get(&path).map(broadcast::Sender::downgrade) else {
        return error(404);
    };
    if request
        .headers()
        .get(hyper::header::CONTENT_LENGTH)
        .and_then(|v| v.to_str().ok()?.parse::<u64>().ok())
        .is_some_and(|n| n > MAX_REQUEST_BODY_BYTES as u64)
    {
        return error(413);
    }
    let body = match Limited::new(request.into_body(), MAX_REQUEST_BODY_BYTES)
        .collect()
        .await
    {
        Ok(body) => body.to_bytes(),
        Err(e) if e.is::<http_body_util::LengthLimitError>() => return error(413),
        Err(_) => return error(400),
    };
    if std::str::from_utf8(&body).is_err() {
        return error(400);
    }
    // A reload may have retired the original route while the body arrived.
    let Some(route) = route.upgrade() else {
        return error(404);
    };
    // One listener thread admits all clients. There is no await between the check
    // and the subscription. A client starts at the current tail, even on reconnect.
    if route.receiver_count() >= CLIENTS {
        return error(503);
    }
    let rows = stream::unfold((route.subscribe(), pulse), |(mut rows, pulse)| async move {
        let data = match timeout(KEEPALIVE, rows.recv()).await {
            Ok(Ok(Some(message))) => frame(&message),
            Ok(Ok(None) | Err(_)) => return None,
            Err(_) => ":\n\n".to_owned(),
        };
        pulse.notify_one();
        Some((
            Ok::<_, Infallible>(Frame::data(Bytes::from(data))),
            (rows, pulse),
        ))
    });
    Response::builder()
        .header("Content-Type", "text/event-stream; charset=utf-8")
        .header("Cache-Control", "no-cache")
        .body(StreamBody::new(rows).boxed_unsync())
        .unwrap()
}

/// A CRLF is one line break. Prefix even an empty last line, since the client
/// removes the final LF of the data buffer when it dispatches an event.
fn frame(text: &str) -> String {
    use std::fmt::Write;
    let mut event = String::new();
    for line in text.replace("\r\n", "\n").replace('\r', "\n").split('\n') {
        writeln!(event, "data: {line}").unwrap();
    }
    event.push('\n');
    event
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn event_data_cannot_supply_protocol_fields() {
        assert_eq!(frame(""), "data: \n\n");
        assert_eq!(
            frame(" x\r\nid: 7\r\revent: e\n雪\n"),
            "data:  x\ndata: id: 7\ndata: \ndata: event: e\ndata: 雪\ndata: \n\n"
        );
    }

    #[test]
    fn a_full_ring_disconnects_only_the_reader_that_lost_its_place() {
        let messages = broadcast::Sender::new(MESSAGES);
        let mut slow = messages.subscribe();
        let mut current = messages.subscribe();
        for n in 0..=MESSAGES {
            messages.send(n).unwrap();
            assert_eq!(current.try_recv().unwrap(), n);
        }
        assert_eq!(messages.len(), MESSAGES);
        assert_eq!(
            slow.try_recv(),
            Err(broadcast::error::TryRecvError::Lagged(1))
        );
    }

    #[test]
    fn a_stalled_peer_releases_its_slot_even_when_it_never_closes_the_socket() {
        use std::{
            io::{BufRead, BufReader, Write},
            time::Instant,
        };
        let listener = std::net::TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap();
        let progress = Duration::from_secs(1);
        let server = EventServer::listen(listener, progress).unwrap();
        let _sink = server.register("/events".to_owned());
        let messages = server.routes.borrow()["/events"].clone();
        // A small advertised receive window fills even on loopback.
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_io()
            .build()
            .unwrap();
        let mut socket = runtime.block_on(async {
            let socket = tokio::net::TcpSocket::new_v4().unwrap();
            socket.set_recv_buffer_size(4096).unwrap();
            socket.connect(address).await.unwrap().into_std().unwrap()
        });
        socket.set_nonblocking(false).unwrap();
        socket
            .set_read_timeout(Some(Duration::from_secs(5)))
            .unwrap();
        socket
            .write_all(b"GET /events HTTP/1.1\r\nHost: localhost\r\n\r\n")
            .unwrap();
        let mut reader = BufReader::new(socket);
        let mut head = String::new();
        while !head.ends_with("\r\n\r\n") {
            assert_ne!(reader.read_line(&mut head).unwrap(), 0);
        }
        assert!(head.starts_with("HTTP/1.1 200"), "{head}");
        // A slow reader that makes progress lasts longer than the deadline.
        for _ in 0..6 {
            thread::sleep(progress / 5);
            messages.send(Some(SmolStr::new("hello"))).unwrap();
            let mut chunk = String::new();
            while !chunk.ends_with("\n\n\r\n") {
                assert_ne!(reader.read_line(&mut chunk).unwrap(), 0);
            }
            assert!(chunk.contains("data: hello\n\n"));
        }
        let data = SmolStr::new("x".repeat(BYTES));
        let start = Instant::now();
        // Never overflow the ring. The reader can disappear only by cancellation
        // of the connection, not because the producer overwrote a queued message.
        while messages.receiver_count() != 0 {
            if messages.is_empty() {
                let _ = messages.send(Some(data.clone()));
            }
            assert!(
                start.elapsed() < Duration::from_secs(8),
                "unread socket still subscribed"
            );
            thread::sleep(Duration::from_millis(3));
        }
        assert!(start.elapsed() >= progress);
        drop(reader);
    }
}
