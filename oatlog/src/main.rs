use clap::{Parser, Subcommand, ValueEnum};
use std::{
    fs::{self, File},
    io::{self, Read as _},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[derive(Parser)]
#[command(version, about, long_about = None)]
struct Cli {
    /// Input file (.egg), if not stdin.
    input: Option<PathBuf>,

    #[command(subcommand)]
    command: Commands,
}
#[derive(Subcommand)]
enum Commands {
    Compile {
        /// Output file (.rs), if not stdout.
        #[arg(short, long, value_name = "FILE")]
        output: Option<PathBuf>,

        /// Relaxed egglog compat
        #[arg(short, long)]
        relaxed_compat: bool,
    },
    Shrink {
        /// Take an egglog program that does not match egglog and shrink it.
        expected: Verdict,

        /// shrink needs an output file (../`shrink_scratch/src/main.rs`)
        output: PathBuf,
    },
    Fuzz {
        /// fuzz needs an output file (../`shrink_scratch/src/main.rs`)
        output: PathBuf,
    },
}

fn main() {
    use std::fmt::Write as _;
    init_logging();

    let cli = Cli::parse();

    if let Commands::Fuzz { output } = &cli.command {
        fuzz(output.clone());
        return;
    }

    let mut ret = String::new();
    let input = if let Some(path) = cli.input {
        match path.extension().and_then(std::ffi::OsStr::to_str) {
            Some("rs") => {
                let rust_file_content = fs::read_to_string(path).unwrap();
                let egglog = extract_egglog_from_rust(&rust_file_content);
                assert!(
                    !egglog.is_empty(),
                    "provided .rs file appears to lack `compile_egraph[_strict|_relaxed]!((..))`"
                );
                writeln!(
                    ret,
                    concat!(
                        "/*",
                        "\n",
                        "===== EXTRACTED EGGLOG START =====",
                        "\n",
                        "{}",
                        "\n",
                        "===== EXTRACTED EGGLOG END   =====",
                        "\n",
                        "*/"
                    ),
                    egglog
                )
                .unwrap();
                egglog
            }
            Some("egglog" | "egg") => fs::read_to_string(path).unwrap(),
            other => {
                println!("warning: unknown extension {other:?}, assuming egglog file");
                fs::read_to_string(path).unwrap()
            }
        }
    } else {
        let mut input = String::new();
        io::stdin().lock().read_to_string(&mut input).unwrap();
        input
    };

    match cli.command {
        Commands::Compile {
            output,
            relaxed_compat,
        } => {
            tracing::trace!("compiling...");
            ret.push_str(&oatlog::compile_str(&input, !relaxed_compat));
            use std::io::Write as _;
            match output {
                Some(path) => fs::write(path, ret).unwrap(),
                None => io::stdout().lock().write_all(ret.as_bytes()).unwrap(),
            }
        }
        Commands::Shrink { expected, output } => {
            println!("{ret}");
            shrink(input, output, expected);
        }
        Commands::Fuzz { .. } => {
            panic!()
        }
    }
}

fn init_logging() {
    use std::time::Instant;
    use tracing_subscriber::{filter::targets::Targets, fmt, layer::Layer as _};

    /// A timer to add `{ms}ms` to logs.
    #[derive(Debug, Clone, Copy, Eq, PartialEq)]
    pub struct UptimeMilliseconds(Instant);

    impl fmt::time::FormatTime for UptimeMilliseconds {
        fn format_time(&self, w: &mut fmt::format::Writer<'_>) -> std::fmt::Result {
            let ms = self.0.elapsed().as_millis();
            write!(w, "[{ms}ms]")
        }
    }

    tracing::subscriber::set_global_default(
        Targets::new()
            //.with_target("h2", tracing::Level::INFO)
            .with_default(tracing::Level::TRACE)
            .with_subscriber(
                tracing_subscriber::FmtSubscriber::builder()
                    .with_max_level(tracing::Level::INFO)
                    .with_timer(UptimeMilliseconds(Instant::now()))
                    .with_writer(std::io::stderr)
                    .finish(),
            ),
    )
    .expect("enable global logger");
}

fn fuzz(output: PathBuf) {
    static FILE_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let file_lock = FILE_LOCK.try_lock().unwrap();

    let output = output.canonicalize().unwrap();
    let wd = output.parent().unwrap();

    tracing::info!(?wd);

    tracing::info!("starting fuzz testing...");

    let mut file = open_source_file_checked(&output);
    set_file_contents(&mut file, &empty_contents());

    let mut iterations = 0;
    let (failing_program, failing_verdict) = loop {
        let program = oatlog_core::generate();
        tracing::info!("testing program {program}");

        tracing::info!("iteration {iterations}");
        iterations += 1;

        let verdict = get_verdict(program.clone(), &mut file, wd);

        tracing::info!("got verdict {verdict:?}");

        match verdict {
            AllCorrect | GenErr => {}
            Mismatched | NoCompile => break (program, verdict),
        }
    };

    set_file_contents(&mut file, &empty_contents());
    drop(file_lock);

    tracing::info!("FOUND FAILURE ({failing_verdict:?}), RUNNING SHRINK");
    shrink(failing_program, output.clone(), failing_verdict);
}

fn shrink(program: String, output: PathBuf, wanted_verdict: Verdict) {
    static FILE_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let file_lock = FILE_LOCK.try_lock().unwrap();

    // let Some(output) = output else {
    //     let mut smaller = program;
    //     while let Some(nxt) = oatlog_core::shrink(smaller.clone()).next() {
    //         smaller = nxt;
    //         println!("{smaller}\n");
    //     }
    //     println!("(when no output is pro
    //     return;
    // };

    let output = output.canonicalize().unwrap();
    let wd = output.parent().unwrap();

    // make sure we do not overwrite the wrong file.

    tracing::info!(?wd);

    let mut file = open_source_file_checked(&output);
    set_file_contents(&mut file, &empty_contents());

    inner(program, wd, &mut file, wanted_verdict);
    set_file_contents(&mut file, &empty_contents());
    drop(file_lock);

    fn inner(mut program: String, wd: &Path, file: &mut File, wanted_verdict: Verdict) {
        let mut get_verdict = |program| get_verdict(program, file, wd);
        let initial_verdict = get_verdict(program.clone());
        assert_eq!(initial_verdict, wanted_verdict);
        loop {
            let mut progress = false;
            for smaller in oatlog_core::shrink(program.clone()) {
                let got_verdict = get_verdict(smaller.clone());
                tracing::info!(?got_verdict);
                if got_verdict == wanted_verdict {
                    progress = true;
                    println!("smaller:\n{program}\n");
                    program = smaller;
                    break;
                }
            }
            if !progress {
                break;
            }
        }
        println!("minimal example\n{program}");
    }
}

#[derive(Clone, Debug, PartialEq, Eq, ValueEnum)]
enum Verdict {
    AllCorrect,
    Mismatched,
    NoCompile,
    GenErr,
}
use Verdict::{AllCorrect, GenErr, Mismatched, NoCompile};

fn get_verdict(program: String, file: &mut File, wd: &Path) -> Verdict {
    // println!("testing program:\n{program}\n");
    if let Err(err) = oatlog_core::try_compile(&program) {
        tracing::error!("{err}");
        return GenErr;
    }
    let contents = test_contents(&program);
    set_file_contents(file, &contents);

    let mut child = Command::new("cargo")
        .arg("build")
        .current_dir(wd)
        .stderr(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()
        .unwrap();

    let compile_ok = child.wait().unwrap().success();

    let mut compile_output = String::new();
    child
        .stderr
        .unwrap()
        .read_to_string(&mut compile_output)
        .unwrap();

    if !compile_ok {
        eprintln!("{compile_output}");
        return NoCompile;
    }
    let test_ok = Command::new("cargo")
        .arg("run")
        .arg("--quiet")
        .current_dir(wd)
        .stderr(Stdio::inherit())
        .stdout(Stdio::null())
        .status()
        .unwrap()
        .success();
    if test_ok { AllCorrect } else { Mismatched }
}

fn set_file_contents(file: &mut fs::File, contents: &str) {
    use std::io::{Seek as _, Write as _};
    file.rewind().unwrap();
    file.set_len(0).unwrap();
    write!(file, "{contents}").unwrap();
}

const MAGIC_HEADER: &str = "// AUTO GENERATED CODE FOR SHRINKING. THIS WILL BE OVERWRITTEN.";
fn open_source_file_checked(output: &Path) -> std::fs::File {
    assert_eq!(Some(std::ffi::OsStr::new("main.rs")), output.file_name());
    let mut file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(false)
        .open(output)
        .unwrap();
    let mut current_contents = String::new();
    file.read_to_string(&mut current_contents).unwrap();
    assert!(current_contents.starts_with(MAGIC_HEADER));
    file
}

// reset to this after running shrink.
fn empty_contents() -> String {
    format!("{MAGIC_HEADER}\nfn main() {{}}\n")
}

fn test_contents(program: &str) -> String {
    format!(
        "{MAGIC_HEADER}
const INPUT: &str = r#\"
{program}
\"#;

oatlog::compile_egraph_strict!(r#\"
{program}
\"#);

use std::collections::BTreeMap;

static EGGLOG_COUNT_REGEX: std::sync::LazyLock<regex::Regex> =
    std::sync::LazyLock::new(|| regex::Regex::new(r\"(.*): ([0-9]+)\").unwrap());

fn main() {{
    let mut egglog = egglog::EGraph::default();
    let msgs = match egglog.parse_and_run_program(None, INPUT) {{
        Ok(msgs) => msgs,
        Err(err) => {{
            eprintln!(\"egglog failed to parse: {{err}}\");
            return;
        }},
    }};
    for msg in msgs {{
        println!(\"egglog msg: {{msg}}\");
    }}
    let mut theory = Theory::new();

    for i in 0..5 {{
        println!(\"step {{i}}\");
        check_ok(&mut egglog, &theory);

        let _: Vec<_> = egglog.parse_and_run_program(None, \"(run 1)\").unwrap();
        theory.step();
    }}
    check_ok(&mut egglog, &theory);

    let oatlog_counts = theory.get_relation_entry_count();

    println!(\"ALL OK: {{oatlog_counts:?}}\");
}}

fn check_ok(egglog: &mut egglog::EGraph, theory: &Theory) {{
    let egglog_counts: BTreeMap<_, _> = egglog
        .parse_and_run_program(None, \"(print-size)\")
        .unwrap()
        .into_iter()
        .flat_map(|msg| {{
            msg.lines()
                .map(|msg| {{
                    let caps = EGGLOG_COUNT_REGEX.captures(msg.trim()).unwrap();
                    let relation: String = caps.get(1).unwrap().as_str().to_owned();
                    let count: usize = caps.get(2).unwrap().as_str().parse().unwrap();
                    (relation, count)
                }})
                .collect::<Vec<_>>()
        }})
        .collect();

    let oatlog_counts = theory.get_relation_entry_count();

    // dbg!(&theory);
    for (&relation, &oatlog_count) in oatlog_counts.iter() {{
        assert_eq!(egglog_counts[relation], oatlog_count, \"mismatch in {{relation}}\");
    }}
}}
"
    )
}

fn extract_egglog_from_rust(rust_src: &str) -> String {
    let macro_re = regex::Regex::new(r"compile_egraph(?:_strict|_relaxed)?!\s*\(").unwrap();
    let mut lines = Vec::new();

    for m in macro_re.find_iter(rust_src) {
        // Ignore invocations inside `//` line comments.
        let line_start = rust_src[..m.start()].rfind('\n').map_or(0, |idx| idx + 1);
        if rust_src[line_start..m.start()].contains("//") {
            continue;
        }

        let Some(macro_body) = slice_balanced_delim(&rust_src[m.end()..], b'(', b')') else {
            continue;
        };

        for chunk in extract_egglog_chunks(macro_body) {
            for line in chunk.lines() {
                if let Some(comment) = line.trim().strip_prefix("//") {
                    lines.push(format!(";{comment}"));
                } else {
                    lines.push(line.to_owned());
                }
            }
        }
    }

    lines.join("\n")
}

/// Given a slice starting immediately after an opening delimiter `open`, returns the interior up
/// to its matching closing delimiter `close` (respecting string literals and `//` line comments).
fn slice_balanced_delim(src: &str, open: u8, close: u8) -> Option<&str> {
    let bytes = src.as_bytes();
    let mut i = 0;
    let mut depth = 1_usize;

    while i < bytes.len() {
        match bytes[i] {
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                i += 2;
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'r' if i + 1 < bytes.len() && (bytes[i + 1] == b'"' || bytes[i + 1] == b'#') => {
                if let Some((_, next)) = parse_raw_string(src, i) {
                    i = next;
                } else {
                    i += 1;
                }
            }
            b'"' => {
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 2;
                    } else if bytes[i] == b'"' {
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
            }
            b if b == open => {
                depth += 1;
                i += 1;
            }
            b if b == close => {
                depth -= 1;
                if depth == 0 {
                    return Some(&src[..i]);
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    None
}

/// Parses a Rust raw string literal starting at `start` (pointing at `'r'`), returning
/// `(inner_contents, end_index)` if valid.
fn parse_raw_string(src: &str, start: usize) -> Option<(&str, usize)> {
    let bytes = src.as_bytes();
    if bytes.get(start) != Some(&b'r') {
        return None;
    }
    let mut i = start + 1;
    let mut hashes = 0_usize;
    while bytes.get(i) == Some(&b'#') {
        hashes += 1;
        i += 1;
    }
    if bytes.get(i) != Some(&b'"') {
        return None;
    }
    let content_start = i + 1;
    i = content_start;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            let mut matched = 0_usize;
            while matched < hashes && bytes.get(i + 1 + matched) == Some(&b'#') {
                matched += 1;
            }
            if matched == hashes {
                return Some((&src[content_start..i], i + 1 + hashes));
            }
        }
        i += 1;
    }
    None
}

/// Extracts top-level `(...)` egglog blocks or string literals from a macro argument body,
/// skipping inline `{ ... }` Rust `#[prim_func]` blocks.
fn extract_egglog_chunks(body: &str) -> Vec<&str> {
    let bytes = body.as_bytes();
    let mut chunks = Vec::new();
    let mut i = 0;

    while i < bytes.len() {
        match bytes[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                i += 2;
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' => {
                if let Some(inner) = slice_balanced_delim(&body[i + 1..], b'(', b')') {
                    chunks.push(inner);
                    i += 1 + inner.len() + 1;
                } else {
                    break;
                }
            }
            b'{' => {
                if let Some(inner) = slice_balanced_delim(&body[i + 1..], b'{', b'}') {
                    i += 1 + inner.len() + 1;
                } else {
                    break;
                }
            }
            b'r' => {
                if let Some((inner, next)) = parse_raw_string(body, i) {
                    chunks.push(inner);
                    i = next;
                } else {
                    i += 1;
                }
            }
            b'"' => {
                let content_start = i + 1;
                i = content_start;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 2;
                    } else if bytes[i] == b'"' {
                        chunks.push(&body[content_start..i]);
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
            }
            _ => i += 1,
        }
    }

    chunks
}

#[cfg(test)]
mod tests {
    use super::extract_egglog_from_rust;

    #[test]
    fn extracts_all_compile_egraph_macro_variants() {
        let src = r#"
// oatlog::compile_egraph!((
//     (datatype Ignored (X))
// ));
oatlog::compile_egraph!((
    // comment line
    (datatype A (A0))
));
oatlog::compile_egraph_strict!((
    (datatype B (B0))
));
oatlog::compile_egraph_relaxed!(
    (
        (datatype C (C0))
    )
    {
        fn helper() {}
    }
    (
        (relation R (C))
    )
);
"#;
        let extracted = extract_egglog_from_rust(src);
        assert!(!extracted.contains("Ignored"));
        assert!(extracted.contains("; comment line"));
        assert!(extracted.contains("(datatype A (A0))"));
        assert!(extracted.contains("(datatype B (B0))"));
        assert!(extracted.contains("(datatype C (C0))"));
        assert!(extracted.contains("(relation R (C))"));
        assert!(!extracted.contains("fn helper"));
    }

    #[test]
    fn extracts_single_line_include_and_raw_string() {
        let single =
            r#"oatlog::compile_egraph_strict!(((include "oatlog-bench/input/math.egg")));"#;
        assert_eq!(
            extract_egglog_from_rust(single),
            r#"(include "oatlog-bench/input/math.egg")"#
        );

        let raw = r##"oatlog::compile_egraph_relaxed!(r#"(datatype D (D0))"#);"##;
        assert_eq!(extract_egglog_from_rust(raw), "(datatype D (D0))");
    }
}
