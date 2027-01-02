//! oatlog-core is the main library. This file is the entry point to the compiler.

mod codegen;
mod frontend;
mod hir;
mod ids;
mod index_selection;
mod lir;
mod query_planning;
mod tir;
mod todo;
mod typed_set;
mod typed_vec;
mod union_find;

pub use oatlog_runtime as runtime;

#[cfg(test)]
mod expect_tests;
#[cfg(test)]
mod frontend_tests;

use frontend::MResult;
use itertools::Itertools as _;
use std::{collections::BTreeMap, panic::UnwindSafe, time::Instant};

fn to_egglog_ast(program: &str) -> MResult<frontend::egglog_ast::Program> {
    let program = program.to_string().leak();
    Ok(frontend::egglog_ast::Program {
        statements: frontend::egglog_ast::parse_program(
            frontend::parse_str_to_sexps(program)?
                .into_iter()
                .flat_map(frontend::ParseInput::unwrap)
                .collect_vec(),
        )?,
    })
}
fn from_egglog_ast(ast: frontend::egglog_ast::Program) -> String {
    ast.to_string()
}

pub fn generate() -> String {
    frontend::egglog_ast::generate()
}

#[must_use]
pub fn shrink(program: String) -> Box<dyn Iterator<Item = String>> {
    use frontend::egglog_ast::Shrink as _;
    let ast = match to_egglog_ast(&program) {
        Ok(ast) => ast,
        Err(e) => {
            tracing::info!("{e:?}");
            return Box::new([].into_iter());
        }
    };

    Box::new(ast.shrink().map(from_egglog_ast))
}

#[must_use]
pub fn format_program(program: String) -> String {
    from_egglog_ast(to_egglog_ast(&program).unwrap())
}

/// Optional codegen features omitted by default to minimize generated code size
/// and compile time.
#[allow(clippy::struct_excessive_bools)]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct CodegenFeatures {
    pub budgets: bool,
    pub checkpoints: bool,
    pub explanations: bool,
    pub match_cap: bool,
    pub stats: bool,
}

impl CodegenFeatures {
    /// All optional codegen features disabled.
    #[must_use]
    pub const fn minimal() -> Self {
        Self {
            budgets: false,
            checkpoints: false,
            explanations: false,
            match_cap: false,
            stats: false,
        }
    }

    /// All optional codegen features enabled.
    #[must_use]
    pub const fn all() -> Self {
        Self {
            budgets: true,
            checkpoints: true,
            explanations: true,
            match_cap: true,
            stats: true,
        }
    }

    /// Resolve optional codegen features from Cargo feature flags.
    #[must_use]
    pub const fn from_cargo_features() -> Self {
        Self {
            budgets: cfg!(feature = "budgets"),
            checkpoints: cfg!(feature = "checkpoints"),
            explanations: cfg!(feature = "explanations"),
            match_cap: cfg!(feature = "match-cap"),
            stats: cfg!(feature = "stats"),
        }
    }
}

/// Try to compile egglog program into a string
///
/// # Errors
///
/// This function will return an error if some parsing error occurs.
///
/// # Panics
///
/// Internal error or unsupported feature.
pub fn try_compile(input: &str) -> Result<(), String> {
    let input = Input::String(input.to_string().leak());
    let config = Configuration {
        file_not_found: FileNotFoundAction::EmitError,
        panic_action: PanicAction::CatchAsErr,
        egglog_compat: EgglogCompatibility::PostStep,
        features: CodegenFeatures::minimal(),
    };

    match universal(input, config) {
        Ok(_) => Ok(()),
        Err(CompileError::Err(err)) => Err(err.to_error_message()),
        Err(CompileError::Panic { message }) => Err(format!("PANIC: {message}")),
    }
}

#[cfg(test)]
pub(crate) fn try_compile_tokens(input: proc_macro2::TokenStream) -> Result<(), String> {
    let input = Input::Tokens(input);
    let config = Configuration {
        file_not_found: FileNotFoundAction::EmitError,
        panic_action: PanicAction::CatchAsErr,
        egglog_compat: EgglogCompatibility::PostStep,
        features: CodegenFeatures::minimal(),
    };

    match universal(input, config) {
        Ok(_) => Ok(()),
        Err(CompileError::Err(err)) => Err(err.to_error_message()),
        Err(CompileError::Panic { message }) => Err(format!("PANIC: {message}")),
    }
}

#[must_use]
pub fn compile_str(input: &str, strict_egglog_compat: bool) -> String {
    compile_str_with_features(input, strict_egglog_compat, CodegenFeatures::minimal())
}

#[must_use]
pub fn compile_str_with_features(
    input: &str,
    strict_egglog_compat: bool,
    features: CodegenFeatures,
) -> String {
    let input = Input::String(input.to_string().leak());
    let config = Configuration {
        file_not_found: FileNotFoundAction::EmitError,
        panic_action: PanicAction::Passthrough,
        egglog_compat: if strict_egglog_compat {
            EgglogCompatibility::PostStep
        } else {
            EgglogCompatibility::PostSaturation
        },
        features,
    };

    match universal(input, config) {
        Ok(Output::Tokens(tokens)) => format_tokens(&tokens),
        Err(err) => match err {
            CompileError::Panic { .. } => unreachable!(),
            CompileError::Err(err) => panic!("{}", err.to_error_message()),
        },
    }
}

#[must_use]
pub fn compile(
    input: proc_macro2::TokenStream,
    strict_egglog_compat: bool,
) -> proc_macro2::TokenStream {
    compile_with_features(
        input,
        strict_egglog_compat,
        CodegenFeatures::from_cargo_features(),
    )
}

#[must_use]
pub fn compile_with_features(
    input: proc_macro2::TokenStream,
    strict_egglog_compat: bool,
    features: CodegenFeatures,
) -> proc_macro2::TokenStream {
    let input = Input::Tokens(input);
    let config = Configuration {
        file_not_found: FileNotFoundAction::EmitError,
        panic_action: PanicAction::Passthrough,
        egglog_compat: if strict_egglog_compat {
            EgglogCompatibility::PostStep
        } else {
            EgglogCompatibility::PostSaturation
        },
        features,
    };

    match universal(input, config) {
        Ok(Output::Tokens(tokens)) => tokens,
        Err(err) => match err {
            CompileError::Panic { .. } => unreachable!(),
            CompileError::Err(err) => err.to_compile_error(None, None),
        },
    }
}

#[must_use]
pub fn compile_rustdoc(input: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    let input = Input::Tokens(input);
    let config = Configuration {
        file_not_found: FileNotFoundAction::ImmediatePanic,
        panic_action: PanicAction::Passthrough,
        egglog_compat: EgglogCompatibility::PostStep,
        features: CodegenFeatures::from_cargo_features(),
    };

    match universal(input, config) {
        Ok(Output::Tokens(tokens)) => tokens,
        Err(err) => match err {
            CompileError::Panic { .. } => unreachable!(),
            CompileError::Err(err) => panic!("{}", err.to_error_message()),
        },
    }
}

enum Input {
    Tokens(proc_macro2::TokenStream),
    String(&'static str),
}
impl Input {
    fn into_sexp(self) -> frontend::MResult<Vec<frontend::ParseInput>> {
        match self {
            Input::Tokens(x) => frontend::parse_to_sexps(x),
            Input::String(x) => frontend::parse_str_to_sexps(x),
        }
    }
    fn digest(&self) -> String {
        match self {
            Input::Tokens(x) => blake3::hash(x.to_string().as_bytes()),
            Input::String(x) => blake3::hash(x.as_bytes()),
        }
        .to_string()[..5]
            .to_string()
    }
}

#[derive(Copy, Clone, Default)]
enum FileNotFoundAction {
    /// just call panic!()
    ImmediatePanic,
    /// treat it as a regular error (include spans etc)
    #[default]
    EmitError,
}

#[derive(Copy, Clone, Default)]
enum PanicAction {
    /// Catch panic via `catch_unwind` and return it as a `CompileError::Panic`
    CatchAsErr,
    /// Do nothing with panics
    #[default]
    Passthrough,
}

/// Specify when oatlog matches egglog (after every step, or after saturation).
#[derive(Copy, Clone, Default)]
enum EgglogCompatibility {
    /// Equal after step.
    ///
    /// Create identical e-nodes, modulo e-class naming, after each `(run 1)`.
    #[default]
    PostStep,
    /// Equal after saturation.
    ///
    /// Create identical e-graph after saturation.
    ///
    /// Necessary to optimize relations using invariant column permutations.
    PostSaturation,
}
impl EgglogCompatibility {
    fn allow_column_invariant_permutations(self) -> bool {
        match self {
            Self::PostStep => false,
            Self::PostSaturation => true,
        }
    }
}

#[derive(Copy, Clone, Default)]
struct Configuration {
    file_not_found: FileNotFoundAction,
    panic_action: PanicAction,
    egglog_compat: EgglogCompatibility,
    features: CodegenFeatures,
}

enum CompileError {
    #[allow(unused)]
    Panic {
        message: String,
    },
    Err(frontend::span::MError),
}

/// In case we wanted to emit eqlog, or other targets.
enum Output {
    Tokens(proc_macro2::TokenStream),
    // EqLog(String), etc...
}

/// This is intentionally not pub.
/// This is the single entry point to the compiler
fn universal(input: Input, config: Configuration) -> Result<Output, CompileError> {
    let epoch = Instant::now();

    return tracing::info_span!("oatlog", digest = input.digest()).in_scope(|| {
        let compile = || compile_impl(input.into_sexp()?, config);
        let output = match config.panic_action {
            PanicAction::CatchAsErr => match panic_to_err(compile) {
                Ok(output) => output.map_err(CompileError::Err),
                Err(message) => Err(CompileError::Panic { message }),
            },
            PanicAction::Passthrough => compile().map_err(CompileError::Err),
        };
        let ms = epoch.elapsed().as_millis();
        tracing::info!("oatlog compilation finished in {ms}ms");

        output
    });

    fn compile_impl(sexps: Vec<frontend::ParseInput>, config: Configuration) -> MResult<Output> {
        let mut parser = frontend::Parser::new();
        tracing::trace!("reading input...");
        parser.ingest_all(sexps, config)?;

        tracing::trace!("hir processing");
        let hir = parser
            .emit_hir()
            .optimize(config)
            .transform_into_seminaive();

        tracing::trace!("tir processing");
        let (_, _, lir) = query_planning::emit_lir_theory(hir);

        tracing::trace!("lir processing");
        let generated_tokens = codegen::codegen(&lir);
        Ok(Output::Tokens(generated_tokens))
    }

    fn panic_to_err<B>(f: impl FnOnce() -> B + UnwindSafe) -> Result<B, String> {
        std::panic::catch_unwind(f).map_err(|err| match err.downcast::<String>() {
            Ok(s) => *s,
            Err(err) => match err.downcast::<&str>() {
                Ok(s) => s.to_string(),
                Err(_err) => "unknown panic payload".to_string(),
            },
        })
    }
}

/// Format tokens using rustfmt, for use in expect tests or CLI
fn format_tokens(tokens: &proc_macro2::TokenStream) -> String {
    use std::{
        io::Write as _,
        process::{Command, Output, Stdio},
    };
    let child = Command::new("rustfmt")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("formatting with rustfmt inside CLI or a unit test");
    child
        .stdin
        .as_ref()
        .unwrap()
        .write_all(tokens.to_string().as_bytes())
        .unwrap();
    let Output {
        status,
        stdout,
        stderr,
    } = child.wait_with_output().unwrap();

    assert!(stderr.is_empty(), "{}", String::from_utf8(stderr).unwrap());
    assert_eq!(status.code(), Some(0));
    String::from_utf8(stdout).unwrap().replace("\r\n", "\n")
}

trait MultiMapCollect<K, V> {
    fn collect_multimap(self) -> BTreeMap<K, Vec<V>>;
}
impl<K: Ord, V, T: Iterator<Item = (K, V)>> MultiMapCollect<K, V> for T {
    fn collect_multimap(self) -> BTreeMap<K, Vec<V>> {
        let mut map: BTreeMap<K, Vec<V>> = BTreeMap::new();
        for (k, v) in self {
            map.entry(k).or_default().push(v);
        }
        map
    }
}
