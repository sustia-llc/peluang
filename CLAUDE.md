# CLAUDE.md

`peluang` is a library-first crate (`src/lib.rs`) implementing finite
categorical probability — Markov-category structure on finite stochastic
kernels — and a Gaussian vector on exact rationals conditioned on one
coordinate, beside a Lean 4 library under `lean/` that proves the statements
the crate's witness tests pin. `THEOREM_MAP.md` is the bridge.
`lean/Peluang/Instances/Stoch/` is about Mathlib's `Stoch` and its full
subcategory `BorelStoch`: its theorems have opt-outs and no row.
`crates/sensors` is the workspace member `peluang-sensors`, an experiment on
`gaussian::Gaussian` with two benches. `model/`
holds a second Lake project, `model/lean/`: the Lean definitions that Aeneas
generates from seven functions of `src/`, and theorems about them.
`model/MODEL_MAP.md` has a row for eleven of the theorems, and `RESULTS.md`
states what the two libraries prove.

## Build & Test

- Rust gates, each in its own shell call with output to a file:
  `cargo metadata --locked`, `cargo fmt --all --check`,
  `cargo clippy --all-targets -- -D warnings` and `cargo nextest run`, each
  over the feature matrix: default, `--features f64-prob`,
  `--features parallel`, `--features async`, `--all-features`;
  `cargo run --example weather_sprinkler` (exits 0);
  `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --all-features`,
  ``rg -n '^\s*(///|//!).*`{3}' src/ crates/`` (must print nothing),
  `cargo tree --duplicates --all-features` (prints nothing).
- Rust gates of `crates/sensors`: the root gates above run no test, bench or
  example of it. `cargo clippy -p peluang-sensors
  --all-targets -- -D warnings`, `cargo nextest run -p peluang-sensors`,
  `cargo test --locked -p peluang-sensors --bench sensor_rows` (each case of
  the bench once), `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps -p
  peluang-sensors`. No gate and no workflow runs the bench `gaussian_calls`:
  it needs `valgrind` and a `gungraun-runner` of the version in
  `Cargo.lock`. Both harnesses write to `target/` of the checkout, also
  with `--target-dir`.
- `examples/u1_model_choice.rs` is built by the `--all-targets` clippy
  lanes. No gate and no workflow runs it. `cargo run --release --example
  u1_model_choice` runs it: it exits 0 when its assertions P0 to P7 hold,
  and its three comparisons do not change the exit code.
- WASM gate (compile-only, `--lib` only; never `--workspace` or
  `--all-targets` on a wasm target): `cargo check --lib --target
  wasm32-wasip1`, `cargo check --lib --features parallel --target
  wasm32-wasip1-threads`, `cargo check --lib --features async --target
  wasm32-wasip1-threads`, `cargo check --lib --target
  wasm32-unknown-unknown`. The targets are installed with `rustup target
  add wasm32-wasip1 wasm32-wasip1-threads wasm32-unknown-unknown`.
- Bridge gate: `python3 -I scripts/check_copies.py`,
  `sha256sum --check --strict scripts/lean-bridge.sha256`,
  `python3 -I scripts/test_lakefile_names.py`,
  `python3 -I scripts/test_check_copies.py`,
  `python3 -I scripts/test_check_theorem_map.py`,
  `python3 -I scripts/test_print_axioms.py`,
  `python3 -I scripts/test_check_lean_source.py`,
  `python3 -I scripts/test_probe_selftest.py`,
  `python3 -I scripts/test_check_lake_log.py`,
  `python3 -I scripts/test_check_fingerprints.py`,
  `python3 -I scripts/test_fingerprint_selftest.py`,
  `python3 -I scripts/test_model_files.py`,
  `python3 -I scripts/test_regenerate_model.py`,
  `python3 -I scripts/test_check_model.py`,
  `python3 -I scripts/test_model_selftest.py`,
  `python3 -I scripts/check_lean_source.py`, then
  `python3 -I scripts/check_theorem_map.py`.
  `.github/workflows/theorem-map.yml` runs its job under Python `3.12` and
  under Python `3.14`.
  The plugin `lean-bridge` writes these files: the files `scripts/*.py`,
  the linter `lean/PeluangLint.lean`, `Audit.lean`, `Lint.lean` and
  `Plant/*.lean` under `lean/PeluangTest/`, the linter
  `model/lean/PeluangModelLint.lean`, `Audit.lean`, `Lint.lean` and
  `Plant/*.lean` under `model/lean/PeluangModelTest/`, and the workflow
  files `.github/workflows/lean.yml`, `.github/workflows/theorem-map.yml`
  and `.github/workflows/lean-model.yml`.
  `scripts/lean-bridge.sha256` lists each one with its sha256 hash, and its
  first line holds the plugin version. The first two commands compare the
  files with that list. No listed file is edited in this repo. A new module
  of `PeluangTest` gets a `public import` line in the root file
  `lean/PeluangTest.lean`.
  `lean-bridge.toml` gives `check_theorem_map.py` the forbidden witness text
  `f64-prob`, and names the model root `model`. `scripts/check_model.py`,
  `scripts/model_selftest.py` and `scripts/regenerate_model.py` take that
  root as their last argument.
- Lean gates, in order, each to a log file:
  1. `env -C lean lake exe cache get`, then `env -C lean lake build
     --no-build Mathlib` (fail closed: a non-zero exit from either stops the
     gate; never fall through to a cold build).
  2. `rm -f lean/.lake/build/lib/lean/PeluangTest/Audit.trace`, then
     `env -C lean lake build > <log> 2>&1`, which must exit 0. Then
     `python3 -I scripts/check_lake_log.py <log>` must exit 0. It fails on
     a line with `warning:`, on a line with `error:`, and when the log does
     not hold exactly one audit line. An audit line starts with
     `info: PeluangTest/Audit.lean:`, a position, and
     `peluangTest audit: <n> files, <n> imported`. A log with a line that
     holds `] Replayed PeluangTest.Audit` counts no audit line. The
     script reads the `lean_lib` lines of `lean/lakefile.lean`. The test
     library is the one name that ends in `Test`, here `PeluangTest`. The
     library is that name without `Test`, and the linter is the library
     name with `Lint`. The script fails when the count of names that end in
     `Test` is not 1, and when the count of lines for the library, or for
     the linter, is not 1.
     The build runs Mathlib's style linters (`weak.linter.mathlibStandardSet`
     in `lean/lakefile.lean`, header linter off) and, through
     `lean/PeluangTest/Lint.lean`, `#lint checkType in Peluang` (the
     default Batteries linters and `checkType`), whose findings are
     build errors. The linter `lean/PeluangLint.lean` runs in every
     `PeluangTest` module that imports it. A hidden constant (an
     `example`'s `_example`) with an axiom outside `{propext,
     Classical.choice, Quot.sound}` is a build error. A hidden constant
     without an `_example` name component is a build error. A command that
     adds a constant to the module is a build error.
     `lean/PeluangTest/Audit.lean` runs `#peluang_test_audit`. Each other
     `.lean` file of `PeluangTest` must be reached by an import chain from
     `Audit.lean`, and each file must import `PeluangLint` directly. Each
     test module holds no constant. Its only extension
     entries are in `moduleDocExt`, `modPkgExt`, `extraModUses` and
     `deprecatedModuleExt`. The modules of the plant list in
     `PeluangLint.lean` are the only exception. Each file under
     `lean/PeluangTest/Plant/` must be a listed plant. In a `PeluangTest`
     module outside the plant list, `#guard_msgs` and `#guard_panic` are
     build errors. `Audit.lean` holds only its header, its module
     docstring and one `#peluang_test_audit`. It imports
     `PeluangTest.Lint` directly. `lean/PeluangTest/Lint.lean` must exist.
     After its header it holds only module docstrings and exactly one
     `#lint checkType in Peluang`. Another form of `#lint` there is a
     build error.
  3. `python3 -I scripts/check_lean_source.py`: no `sorry`/`admit`/
     `native_decide`/`sorryAx` term, no standalone `native` word, none of
     the words `opaque`, `unsafe`, `partial`, `implemented_by` and `extern`,
     and no `axiom` declaration under `lean/` outside `lean/.lake`, with
     comments, docstrings, string and char literals excluded. `sorryAx` is
     allowed under `lean/PeluangTest/Plant/`, and `partial` is allowed in
     `lean/PeluangLint.lean`.
  4. `python3 -I scripts/print_axioms.py` (needs step 2): every constant
     of the `Peluang` / `Peluang.*` modules depends only on the axioms of
     `Peluang.Linter.allowedAxioms` (`{propext, Classical.choice,
     Quot.sound}`), which its probe reads from `PeluangLint`; a constant of
     those modules that has a declaration range is not opaque, unsafe or
     partial, and has neither the attribute `implemented_by` nor `extern`;
     every file under `lean/Peluang/` is imported from `lean/Peluang.lean`;
     the theorems `check_theorem_map.py` scans equal the library's source
     theorems; the Lean id of each `THEOREM_MAP.md` row without the
     `mathlib:` prefix is a constant of those modules; the Lean id of each
     row with the `mathlib:` prefix is a constant of the probe environment.
  5. `python3 -I scripts/probe_selftest.py` (after step 4): it runs
     `lake build --no-build Mathlib` first, and stops with one failure when
     that call does not exit 0. The probe
     reports an axiom failure for exactly the six planted
     `sorry`/`native_decide` constants of a planted module, and a kind
     failure for exactly its six kind plants: an `opaque` declaration, two
     `partial def`, an `unsafe def`, a definition with `@[implemented_by]`
     and a definition with `@[extern]` (the tree is restored afterwards).
  6. `python3 -I scripts/check_fingerprints.py` (needs step 2): one line
     per statement of the closure of the `THEOREM_MAP.md` rows (the id,
     the kind, a hash of the statement and its print) equals its line of
     the tracked file `THEOREM_MAP.lock`; its ok line is
     `check_fingerprints: ok (<n> line(s))`. Then
     `python3 -I scripts/fingerprint_selftest.py`: a planted module with a
     changed hypothesis, binder kind and definition value gives three
     `changed` lines, and a changed binder name none (the tree is restored
     afterwards). `THEOREM_MAP.lock` is not edited by hand. A new or
     changed statement is written with
     `scripts/check_fingerprints.py --accept <id>[,<id>…]` after its row is
     read against its anchor and its witness is falsified; `--refresh`
     rewrites stale lines and the header. The script fails, compares no
     line and writes no file when the tag of the `mathlib` line of
     `lean/lakefile.lean` is not the `inputRev` of `mathlib` in
     `lean/lake-manifest.json`.
- Model gates, after the Lean gates, in order, each to a log file, with
  `model` as the last argument of each script:
  1. `env -C model/lean lake exe cache get`, then `env -C model/lean lake
     build --no-build Mathlib` (fail closed, as Lean gate 1), then
     `env -C model/lean lake build Aeneas`, whose log no script reads.
  2. `rm -f model/lean/.lake/build/lib/lean/PeluangModelTest/Audit.trace`,
     then `env -C model/lean lake build > <log> 2>&1`, which must exit 0,
     then `python3 -I scripts/check_lake_log.py <log> model`. The lakefile
     has four `lean_lib` lines: `PeluangModelGen`, `PeluangModel`,
     `PeluangModelLint` and `PeluangModelTest`. The rules of Lean gate 2
     for `PeluangTest` hold for `PeluangModelTest`, and
     `model/lean/PeluangModelTest/Lint.lean` runs `#lint checkType in
     PeluangModel`.
  3. `python3 -I scripts/check_lean_source.py model`.
  4. `python3 -I scripts/print_axioms.py model`: the rules of Lean gate 4
     for a constant of `Peluang` hold for each constant of the modules
     `PeluangModel`, `PeluangModel.*`, `PeluangModelGen` and
     `PeluangModelGen.*`. It reads no `THEOREM_MAP.md`, and a
     `model/THEOREM_MAP.md` is a failure. Then
     `python3 -I scripts/probe_selftest.py model`, which also plants a
     module in `PeluangModelGen`.
  5. `python3 -I scripts/check_model.py model` (needs step 2): each of the
     seven lines of `model/generated.sha256` has the hash of its file; each
     theorem of `PeluangModel` is the Lean id of a row of
     `model/MODEL_MAP.md`, is named as a model theorem in a row, or has the
     line `-- MODEL_MAP: none (<reason>)` above it; each row names
     constants that exist; the one constant of `FunsExternal.lean` whose
     value is `Classical.arbitrary _` has the mark `(c)` in a row. Then
     `python3 -I scripts/model_selftest.py model`. Then
     `env -C model sha256sum --check --strict generated.sha256`.
  6. On a machine with a `charon` and an `aeneas` binary at the commits of
     `model/model.toml`: `python3 -I scripts/regenerate_model.py --check
     <charon> <aeneas> model` prints no path. No workflow runs this step,
     and `.github/workflows/lean-model.yml` runs neither self-test.
- `model/lean/PeluangModelGen/Types.lean`, `Funs.lean` and
  `model/generated.sha256` are written by `python3 -I
  scripts/regenerate_model.py <charon> <aeneas> model` and are not edited.
  The manifest lists `src/error.rs`, `src/finset.rs`, `src/kernel.rs`,
  `src/markov.rs` and `src/prob.rs`: after an edit of one of them, step 5
  fails until the model is generated again.
- Pin: `lean/lean-toolchain` `leanprover/lean4:v4.37.1`; `lean/lakefile.lean`
  Mathlib `@ git "v4.37.1"`; `lean/lake-manifest.json` Mathlib rev
  `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The model has the same
  toolchain, Mathlib tag and Mathlib rev in `model/lean/`, with Aeneas at
  `5a1b6eb7abc81e3ec82724c23a4b027d5b7c0a91` and `Peluang` from
  `../../lean`. `model/model.toml` pins that Aeneas commit and Charon
  `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9`.
- Witness tests use `Exact` weights and carry no `f64-prob` gate, so they
  run in every feature lane. Tests on `f64` weights run under `f64-prob`
  with declared tolerances.
- `tests/oracle_pragmatic.rs` has `Exact` weights and `f64` reference data,
  read from `tests/fixtures/aif-v0.16.0-policy.tsv`. It carries no
  `f64-prob` gate and runs in every feature lane. It compares in rationals:
  each `pragmatic` value within `1/10^12`, and each predicted state and
  outcome with `==`.

## Lifecycle of a proof + witness change

1. Lean statement and proof under `lean/Peluang/`.
2. A `THEOREM_MAP.md` row: fully qualified Lean id → `tests/formalization_lean/<file>.rs::<fn>` → anchor.
3. The Rust test carrying `/// THEOREM_MAP: <id>` directly above `#[test]`;
   a.s.-equality theorems compare with `as_equal`, equalities with `==`.
4. Falsify the witness: perturb the engine, see the test fail with observed vs
   expected in the message, restore.
5. `scripts/check_theorem_map.py` green.
6. `scripts/check_fingerprints.py --accept <id>` for each new or changed
   statement, then gate 6 green.

## Conventions

- Library code returns `crate::error::Error` (`thiserror`); `anyhow` only in
  examples and tests. `crates/sensors` returns its own `SensorsError`. No
  `unwrap()` in `src/` or `crates/sensors/src/`: `[workspace.lints.clippy]`
  denies `unwrap_used`, and `clippy.toml` allows it in tests.
  `expect("invariant: …")` only where a precondition makes the other branch
  unreachable.
- `[workspace.package]` holds the version of both packages.
- No code blocks in docstrings (`[lib] doctest = false`). Usage lives in
  `examples/` and `tests/`.
- Lean/Mathlib move together as a pair, pinned in `lean/lean-toolchain`,
  `lean/lakefile.lean` and `lean/lake-manifest.json`; never `lake update`,
  in `lean/` or in `model/lean/`.
- Anchors cite Fritz 2020 (arXiv:1908.07021) by definition/theorem number
  with its PDF page (`Lemma 12.5 (a) (p. 59)`, `Remark 13.10 (pp. 77–78)`),
  or by section number for a statement with no number (`§6 (p. 25)`), and Fritz–Klingler 2022 (arXiv:2207.05740 v3) by definition/lemma/
  proposition/remark/example/corollary number with its PDF page
  (`Def. 20, Remark 21 (p. 24)`); the number can carry "proof", a case or
  an equation number of the proof, a footnote number or "the text after it"
  (`Lemma 30, proof, (20) (p. 32)`,
  `Corollary 32, the text after it (p. 35)`).
  Milnor, "Games against Nature", and Radner–Marschak, "Note on Some
  Proposed Decision Criteria", two chapters of one volume, are cited by
  section or equation number with the page of a file of the two chapters,
  which is the printed page minus 48 (`Milnor 1954, §1 (p. 2)`,
  `Radner–Marschak 1954, eq. (3) (p. 14), (p. 15)`); a docstring that cites
  one of them also gives the printed page. Peng (arXiv:1002.4546 v1) is
  cited by definition number with its PDF page (`Def. 1.1 (iii) (p. 10)`),
  and Troffaes (arXiv:1807.03705 v1) by equation or section number with
  its PDF page (`eq. (6) (p. 5)`); an item of it with no number is named
  (`the lower and upper expected utility (p. 4)`).
  A `THEOREM_MAP.md` row that cites no paper has the anchor cell
  `no paper anchor`.
- PR per phase; tags `vX.Y.Z` are pins; `CHANGELOG.md` follows Keep a
  Changelog.

## Gotchas (do not regress)

- Every `lake` command runs as `env -C lean lake …`, never `lake -d lean
  …`. elan picks the toolchain from the working directory's
  `lean-toolchain`, not from `-d`: from the repo root, `lake -d lean`
  runs the elan default toolchain. `lake -d lean exe cache get` also
  exits 1 after downloading (`no such file or directory … lean-toolchain`).
  CI uses `working-directory: lean`; `scripts/print_axioms.py` runs `lake`
  with `cwd=lean/`.
- `lake exe cache get` exits 0 ("No files to download") while a Mathlib
  olean is missing; `lake build --no-build Mathlib` exits 3 on it, and
  `lake exe cache get!` restores it.
- `scripts/print_axioms.py` audits the oleans on disk; it refuses to run
  when `lake build --no-build Peluang PeluangLint` reports the build stale
  (a probe on a stale build audits deleted or edited sources).
  `scripts/check_fingerprints.py` and `scripts/fingerprint_selftest.py`
  refuse a stale build in the same way. `scripts/probe_selftest.py` builds `PeluangLint` before it plants its
  module.
- `lean_lib Peluang` takes the default root; an `.andSubmodules` glob
  fails the build while `lean/Peluang/` does not exist. Every file under
  `lean/Peluang/` is reached through an import from `lean/Peluang.lean`.
- `lean_lib PeluangTest` (second default target) builds every file under
  `lean/PeluangTest/` through `globs := #[.andSubmodules `PeluangTest]`.
  It holds `example`s, the `#lint` file `Lint.lean`, the audit file
  `Audit.lean` and the plants under `Plant/`. The two declaration plants
  define the constants `PeluangTest.Plant.moduleTheorem` and
  `PeluangTest.Plant.plainTheorem`. `print_axioms.py` does not audit it,
  and `check_lean_source.py` scans it. `Lint.lean` and `Audit.lean` are
  plain (non-`module`) files, reached through the glob and not imported
  from `lean/PeluangTest.lean`. `lean_lib PeluangLint` is not a default
  target. The `PeluangTest` imports build it.
- Lean files use the module system (`module`, `public import`, theorems in
  a `public section`), matching the Mathlib files they import.
- The first `lake build Aeneas` of a checkout can print a `warning:` line,
  which `check_lake_log.py` fails: it runs before the `lake build` whose
  log the script reads.
- `model/lean/.lake/packages` is the model's own packages folder, with its
  own Mathlib cache.
- No theorem of `PeluangModel` is about `Exact`: each theorem of a row of
  `model/MODEL_MAP.md` is over a carrier `P : Type` with a `Prob P`.
  The model is generated from the crate with no Cargo feature on. With
  `parallel`, `prob::sum` has another body, and `Kernel::compose` calls
  `prob::sum`: no theorem of `PeluangModel` is about `sum` or `compose` of
  such a build. A new theorem of `PeluangModel` gets a row of
  `model/MODEL_MAP.md`, a mention as a model theorem in a row, or an
  opt-out line, and an `example` under `model/lean/PeluangModelTest/` that
  applies it at variables.
