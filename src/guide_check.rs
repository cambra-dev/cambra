//! Checking the language guide's chapters against the compiler.
//!
//! A chapter under `guide/` is Markdown whose fenced blocks say what they are
//! (`guide/AUTHORING.md`, "Code blocks"): a program, what it prints, what it is refused with, a
//! conversation with it while it serves. [`check_chapter`] plays a chapter through
//! [`crate::embed`] and reports the first block the compiler disagrees with.
//!
//! It is library code because two builds run it: the native suite (`tests/it/guide.rs`), and the
//! WebAssembly module under Node (`guide/wasm/test.mjs`), which checks that the build the
//! guide's pages load answers every block as the native compiler does.

use std::collections::BTreeMap;

use crate::embed::{self, Failure, Session};

/// One fenced block, or one `try` comment.
#[derive(Debug, Clone)]
struct Block {
    /// The second word of the info string, or `try` for a comment.
    kind: String,
    /// The words after the kind: `key=value`, or a bare word whose value is empty.
    attrs: BTreeMap<String, String>,
    text: String,
    /// The 1-based line the block opens on.
    line: usize,
}

impl Block {
    fn has(&self, word: &str) -> bool {
        self.attrs.contains_key(word)
    }

    fn file_name(&self) -> String {
        self.attrs
            .get("name")
            .cloned()
            .unwrap_or_else(|| "main.cambra".to_string())
    }
}

/// The blocks of `markdown` that the guide's conventions give a meaning to.
fn blocks(markdown: &str) -> Vec<Block> {
    let mut out = Vec::new();
    let mut lines = markdown.lines().enumerate();
    while let Some((at, line)) = lines.next() {
        let trimmed = line.trim_start();
        if let Some(directive) = trimmed
            .strip_prefix("<!-- try:")
            .and_then(|rest| rest.strip_suffix("-->"))
        {
            out.push(Block {
                kind: "try".to_string(),
                attrs: BTreeMap::new(),
                text: directive.trim().to_string(),
                line: at + 1,
            });
            continue;
        }
        let ticks = trimmed.chars().take_while(|c| *c == '`').count();
        if ticks < 3 {
            continue;
        }
        let fence = &trimmed[..ticks];
        let mut words = trimmed[ticks..].split_whitespace();
        let _language = words.next();
        let kind = words.next().unwrap_or("").to_string();
        let attrs = words
            .map(|word| match word.split_once('=') {
                Some((key, value)) => (key.to_string(), value.to_string()),
                None => (word.to_string(), String::new()),
            })
            .collect();
        let mut text = String::new();
        for (_, body) in lines.by_ref() {
            if body.trim() == fence {
                break;
            }
            text.push_str(body);
            text.push('\n');
        }
        out.push(Block {
            kind,
            attrs,
            text,
            line: at + 1,
        });
    }
    out
}

type ProgramFiles = Vec<(String, String)>;

/// A program a chapter has shown and not yet run.
struct Pending {
    files: ProgramFiles,
    root: String,
    stdin: String,
    line: usize,
}

/// One chapter being played.
struct Chapter<'a> {
    name: &'a str,
    /// Every file of each `group=`, gathered before any block runs.
    groups: BTreeMap<String, ProgramFiles>,
    /// The last `run` or `check` program, until a block that states its result runs it.
    pending: Option<Pending>,
    /// The last program a block ran or started, which a `try` edits.
    shown: Option<(ProgramFiles, String)>,
    /// The program a `try` produced, until a block states its result.
    tried: Option<(ProgramFiles, String)>,
    /// A `reload` block's version, until the next block says whether it is refused.
    reload: Option<(ProgramFiles, String, usize)>,
    session: Option<Session>,
    /// What the session printed and no `= ` line has matched yet.
    printed: Vec<String>,
    /// Where [`bless_chapter`] is running: each `text output` block that differs from what its
    /// program printed, as the block's line and the text to put in it.
    blessed: Option<Vec<(usize, String)>>,
}

impl Chapter<'_> {
    fn error(&self, line: usize, message: impl std::fmt::Display) -> String {
        format!("guide/{}:{line}: {message}", self.name)
    }

    fn program(&self, block: &Block) -> (ProgramFiles, String) {
        let root = block.file_name();
        let files = match block.attrs.get("group") {
            Some(group) => self.groups[group].clone(),
            None => vec![(root.clone(), block.text.clone())],
        };
        (files, root)
    }

    /// Run a program nothing stated the result of: it compiles and runs to its end.
    fn flush(&mut self) -> Result<(), String> {
        if let Some(pending) = self.pending.take()
            && let Err(failure) = embed::run(&pending.files, &pending.root, &pending.stdin)
        {
            return Err(self.error(
                pending.line,
                format!("the program is refused:\n{}", failure.rendered),
            ));
        }
        self.install_reload()
    }

    /// Reload with the version a `reload` block gave, which no `text error` block refused.
    fn install_reload(&mut self) -> Result<(), String> {
        let Some((files, root, line)) = self.reload.take() else {
            return Ok(());
        };
        let Some(session) = self.session.as_mut() else {
            return Err(self.error(line, "a `reload` block follows no `serve` block"));
        };
        match session.reload(&files, &root) {
            Ok(_) => {
                let printed = session.take_printed();
                self.printed.extend(printed);
                Ok(())
            }
            Err(failure) => Err(self.error(
                line,
                format!("the reload is refused:\n{}", failure.rendered),
            )),
        }
    }

    fn expect_error(&self, block: &Block, result: Result<String, Failure>) -> Result<(), String> {
        let rendered = match result {
            Ok(got) => {
                return Err(self.error(block.line, format!("expected a refusal, got:\n{got}")));
            }
            Err(failure) => failure.rendered,
        };
        for expected in block.text.lines().map(str::trim).filter(|l| !l.is_empty()) {
            if !rendered.contains(expected) {
                return Err(self.error(
                    block.line,
                    format!("the report does not contain {expected:?}:\n{rendered}"),
                ));
            }
        }
        Ok(())
    }

    fn expect_output(
        &mut self,
        block: &Block,
        result: Result<String, Failure>,
    ) -> Result<(), String> {
        match result {
            Ok(got) if got.trim_end() == block.text.trim_end() => Ok(()),
            Ok(got) if self.blessed.is_some() => {
                self.blessed.as_mut().unwrap().push((block.line, got));
                Ok(())
            }
            Ok(got) => Err(self.error(
                block.line,
                format!(
                    "output differs\n--- the block states\n{}\n--- the program printed\n{got}",
                    block.text.trim_end()
                ),
            )),
            Err(failure) => Err(self.error(
                block.line,
                format!("the program is refused:\n{}", failure.rendered),
            )),
        }
    }

    /// The result of the program the block states the result of: a `try`'s, or the pending one.
    fn result(&mut self, block: &Block) -> Result<Result<String, Failure>, String> {
        if block.has("try") {
            let Some((files, root)) = self.tried.take() else {
                return Err(self.error(block.line, "a block marked `try` follows no `try` comment"));
            };
            return Ok(embed::run(&files, &root, "").map(|lines| lines.join("\n")));
        }
        if let Some((files, root, _)) = self.reload.take() {
            let Some(session) = self.session.as_mut() else {
                return Err(self.error(block.line, "a `reload` block follows no `serve` block"));
            };
            return Ok(session.reload(&files, &root));
        }
        let Some(pending) = self.pending.take() else {
            return Err(self.error(block.line, "the block states the result of no program"));
        };
        if pending.root.ends_with(".check") {
            let root = pending.root.trim_end_matches(".check").to_string();
            return Ok(embed::check(&pending.files, &root));
        }
        Ok(embed::run(&pending.files, &pending.root, &pending.stdin).map(|lines| lines.join("\n")))
    }

    fn play(&mut self, block: &Block) -> Result<(), String> {
        match block.kind.as_str() {
            "run" | "check" => {
                self.flush()?;
                let (files, root) = self.program(block);
                self.shown = Some((files.clone(), root.clone()));
                // A group runs once, from its root; its other files only join it. A `check`
                // block is checked on its own whichever group it is in.
                if block.kind == "run" && block.has("group") && !block.has("root") {
                    return Ok(());
                }
                let root = match block.kind == "check" {
                    true => format!("{root}.check"),
                    false => root,
                };
                self.pending = Some(Pending {
                    files,
                    root,
                    stdin: String::new(),
                    line: block.line,
                });
            }
            "stdin" => match self.pending.as_mut() {
                Some(pending) => pending.stdin = block.text.clone(),
                None => {
                    return Err(self.error(block.line, "a `stdin` block follows no `run` block"));
                }
            },
            "output" => {
                let result = self.result(block)?;
                self.expect_output(block, result)?;
            }
            "error" => {
                let result = self.result(block)?;
                self.expect_error(block, result)?;
            }
            "try" => {
                self.flush()?;
                let Some((label, edit)) = block.text.split_once('|') else {
                    return Err(self.error(block.line, "a `try` is `label | text => replacement`"));
                };
                let Some((search, replacement)) = edit.split_once("=>") else {
                    return Err(self.error(block.line, "a `try` is `label | text => replacement`"));
                };
                // `\n` in either side is a line break, so an edit can span lines.
                let (search, replacement) = (
                    search.trim().replace("\\n", "\n"),
                    replacement.trim().replace("\\n", "\n"),
                );
                let (search, replacement) = (search.as_str(), replacement.as_str());
                if label.trim().is_empty() {
                    return Err(self.error(block.line, "a `try` has a label"));
                }
                let Some((files, root)) = self.shown.clone() else {
                    return Err(self.error(block.line, "a `try` follows no program"));
                };
                let mut edited = files;
                for (name, text) in &mut edited {
                    if *name != root {
                        continue;
                    }
                    let count = text.matches(search).count();
                    if count != 1 {
                        return Err(self.error(
                            block.line,
                            format!("{search:?} occurs {count} times in the program, not once"),
                        ));
                    }
                    *text = text.replacen(search, replacement, 1);
                }
                self.tried = Some((edited, root));
            }
            "serve" => {
                self.flush()?;
                let (files, root) = self.program(block);
                self.shown = Some((files.clone(), root.clone()));
                if block.has("group") && !block.has("root") {
                    return Ok(());
                }
                self.printed.clear();
                match Session::start(&files, &root) {
                    Ok(mut session) => {
                        self.printed.extend(session.take_printed());
                        self.session = Some(session);
                    }
                    Err(failure) => {
                        return Err(self.error(
                            block.line,
                            format!("the program is refused:\n{}", failure.rendered),
                        ));
                    }
                }
            }
            "reload" => {
                self.flush()?;
                let (files, root) = self.program(block);
                self.shown = Some((files.clone(), root.clone()));
                self.reload = Some((files, root, block.line));
            }
            "session" => {
                self.flush()?;
                self.converse(block)?;
            }
            // Shown, not run.
            "direction" | "fragment" | "" => {}
            // A block of another document's vocabulary, such as a shell command.
            _ => {}
        }
        Ok(())
    }

    /// Play a `text session` block against the running program.
    fn converse(&mut self, block: &Block) -> Result<(), String> {
        let lines: Vec<&str> = block.text.lines().collect();
        let mut at = 0;
        while at < lines.len() {
            let line = lines[at];
            at += 1;
            if line.trim().is_empty() {
                continue;
            }
            if let Some(expected) = line.strip_prefix("= ") {
                if self.printed.is_empty() {
                    return Err(self.error(
                        block.line + at,
                        format!("the program printed nothing, expected {expected}"),
                    ));
                }
                let got = self.printed.remove(0);
                if got != expected {
                    return Err(self.error(
                        block.line + at,
                        format!("the program printed {got}, expected {expected}"),
                    ));
                }
                continue;
            }
            let Some(sent) = line.strip_prefix("> ") else {
                return Err(self.error(
                    block.line + at,
                    format!("a reply with no request before it: {line}"),
                ));
            };
            let mut reply = Vec::new();
            while at < lines.len() && !lines[at].starts_with("> ") && !lines[at].starts_with("= ") {
                reply.push(lines[at]);
                at += 1;
            }
            let expected = reply.join("\n").trim_end().to_string();
            let Some(session) = self.session.as_mut() else {
                return Err(self.error(block.line, "a `session` block follows no `serve` block"));
            };
            let got = if sent == "stdin-close" {
                session.close_stdin();
                session.advance();
                String::new()
            } else if let Some(text) = sent.strip_prefix("stdin ") {
                session.send_line(text);
                session.advance();
                String::new()
            } else {
                let mut parts = sent.splitn(3, ' ');
                let (method, target) = (parts.next().unwrap_or(""), parts.next().unwrap_or(""));
                let response = session.request(method, target, parts.next().unwrap_or(""));
                let body = response.body.trim_end().to_string();
                match response.status {
                    200 => body,
                    status => format!("{status} {body}"),
                }
            };
            let printed = session.take_printed();
            self.printed.extend(printed);
            if got != expected {
                return Err(self.error(
                    block.line + at,
                    format!("`{sent}` was answered\n{got}\nand the block states\n{expected}"),
                ));
            }
        }
        if !self.printed.is_empty() {
            return Err(self.error(
                block.line,
                format!(
                    "the program printed values no `= ` line states: {:?}",
                    self.printed
                ),
            ));
        }
        Ok(())
    }
}

/// Play every block of the chapter `name`, whose text is `markdown`, and report the first block
/// the compiler disagrees with as `guide/<name>:<line>: <what differs>`.
pub fn check_chapter(name: &str, markdown: &str) -> Result<(), String> {
    play_chapter(name, markdown, None).map(|_| ())
}

/// The chapter with each `text output` block rewritten to what its program prints. Every other
/// difference is reported as [`check_chapter`] reports it: a refusal, a reply and a diagnostic
/// are claims an author checks by reading.
pub fn bless_chapter(name: &str, markdown: &str) -> Result<String, String> {
    let blessed = play_chapter(name, markdown, Some(Vec::new()))?;
    let mut lines: Vec<&str> = markdown.lines().collect();
    // From the last block up, so a rewrite moves no block above it.
    for (line, text) in blessed.iter().rev() {
        let opening = lines[line - 1].trim_start();
        let fence = &opening[..opening.chars().take_while(|c| *c == '`').count()];
        let close = (*line..lines.len())
            .find(|at| lines[*at].trim() == fence)
            .ok_or_else(|| format!("guide/{name}:{line}: the block is never closed"))?;
        lines.splice(*line..close, text.lines());
    }
    Ok(lines.join("\n") + "\n")
}

fn play_chapter(
    name: &str,
    markdown: &str,
    blessed: Option<Vec<(usize, String)>>,
) -> Result<Vec<(usize, String)>, String> {
    let blocks = blocks(markdown);
    let mut groups: BTreeMap<String, ProgramFiles> = BTreeMap::new();
    for block in &blocks {
        if let Some(group) = block.attrs.get("group") {
            groups
                .entry(group.clone())
                .or_default()
                .push((block.file_name(), block.text.clone()));
        }
    }
    let mut chapter = Chapter {
        name,
        groups,
        pending: None,
        shown: None,
        tried: None,
        reload: None,
        session: None,
        printed: Vec::new(),
        blessed,
    };
    for block in &blocks {
        chapter.play(block)?;
    }
    chapter.flush()?;
    Ok(chapter.blessed.unwrap_or_default())
}

#[cfg(test)]
mod tests {
    use super::blocks;

    #[test]
    fn blocks_are_read_as_authoring_states() {
        let markdown = indoc::indoc! {r#"
            # Title

            ```python run name=a.cambra group=g root
            1 + 1
            ```

            <!-- try: Break it | 1 + 1 => 1 + -->

            ````text error try
            expected expression
            ````
        "#};
        let blocks = blocks(markdown);
        let kinds: Vec<&str> = blocks.iter().map(|b| b.kind.as_str()).collect();
        assert_eq!(kinds, ["run", "try", "error"]);
        assert_eq!(blocks[0].file_name(), "a.cambra");
        assert_eq!(blocks[0].attrs["group"], "g");
        assert!(blocks[0].has("root"));
        assert_eq!(blocks[0].text, "1 + 1\n");
        assert_eq!(blocks[1].text, "Break it | 1 + 1 => 1 +");
        assert!(blocks[2].has("try"));
    }
}
