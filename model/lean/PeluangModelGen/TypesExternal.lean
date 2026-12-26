-- Written by hand from the template `TypesExternal_Template.lean` that Aeneas generates.
-- [peluang]: external types.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048

/-- [alloc::collections::TryReserveError]
    Source: '/rustc/library/alloc/src/collections/mod.rs', lines 71:0-71:26
    Name pattern: [alloc::collections::TryReserveError]
    Visibility: public -/
@[rust_type "alloc::collections::TryReserveError"]
structure alloc.collections.TryReserveError where

/-- [num_bigint::bigint::BigInt]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-bigint-0.4.8/src/bigint.rs', lines 60:0-60:17
    Name pattern: [num_bigint::bigint::BigInt]
    Visibility: public -/
@[rust_type "num_bigint::bigint::BigInt"]
structure num_bigint.bigint.BigInt where

/-- [num_rational::Ratio]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/num-rational-0.4.2/src/lib.rs', lines 51:0-51:19
    Name pattern: [num_rational::Ratio]
    Visibility: public -/
@[rust_type "num_rational::Ratio"]
structure num_rational.Ratio (T : Type _) where

