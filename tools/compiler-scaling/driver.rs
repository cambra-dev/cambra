use cambra::ccl::{
    Expr,
    context::{Phase, compile_to},
    load::LoadedProgram,
};
use std::{path::Path, time::Instant};

fn nodes(expr: &Expr) -> usize {
    let mut count = 1;
    expr.walk_children(|child| count += nodes(child));
    count
}

fn main() {
    let args: Vec<_> = std::env::args_os().collect();
    let [_, phase, path] = args.as_slice() else {
        eprintln!("usage: compiler-scaling PHASE SOURCE");
        std::process::exit(2);
    };
    if phase == "check" {
        cambra::cli::main();
        return;
    }
    let phase = match phase.to_str() {
        Some("anf") => Phase::Anf,
        Some("pre-infer") => Phase::OpaqueOutput,
        Some("infer") => Phase::Infer,
        Some("inline") => Phase::Inline,
        Some("planning") => Phase::Planning,
        _ => {
            eprintln!("unknown compiler phase: {phase:?}");
            std::process::exit(2);
        }
    };
    let source = std::fs::read_to_string(Path::new(path)).expect("benchmark source");
    let start = Instant::now();
    let loaded = LoadedProgram::test(source);
    let load_ns = start.elapsed().as_nanos();
    let start = Instant::now();
    match compile_to(&loaded, phase) {
        Ok(expr) => {
            let compile_ns = start.elapsed().as_nanos();
            println!("{load_ns}\t{compile_ns}\t{}", nodes(&expr));
        }
        Err(errors) => {
            eprintln!("{errors:?}");
            std::process::exit(3);
        }
    }
}
