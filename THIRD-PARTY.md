# Third-party material

Items copied or adapted into this repository, with their licences. Dependencies
declared in `Cargo.toml`, `lean/lakefile.lean` and `model/lean/lakefile.lean`
are not listed; their licences travel with the packages (Mathlib: Apache-2.0).

| item | from | licence | where |
|---|---|---|---|
| a carrier trait paired with a runtime axiom verifier that returns the first violated law by name | `sustia-llc/catgraph`, `catgraph-applied/src/rig.rs` (`Rig`, `verify_rig_axioms`) | MIT | `src/prob.rs` (`Prob`, `verify_prob_axioms`; shape only, no code copied) |
| a composition trait with `domain`, `codomain`, a fallible `compose` in diagrammatic order, and a `composable` check | `sustia-llc/catgraph`, `catgraph/src/category.rs` (`Composable`) | MIT | `src/markov.rs` (`Compose`, shape only, no code copied) |
| the conditional law of a Gaussian vector given one coordinate, the type `Gaussian` with its tests, and the experiment on sensors, with other names, imports and error variants | [`sustia-llc/tendrel`](https://github.com/sustia-llc/tendrel) at `v0.6.15`, `lean/Tendrel/Gaussian.lean`, `crates/gaussian` and `crates/sensors` | MIT | `lean/Peluang/Gaussian.lean`, `src/gaussian.rs`, `tests/gaussian/`, `tests/formalization_lean/gaussian_tests.rs` and `gaussian_fixtures.rs`, `crates/sensors` (its benches are new) |
| 16 Lean declarations of the statement hash (`exprHash`, `constHash`, `declHash` and their helpers), changed as the notice states | [`Jiyuan-Tan/CausalSmith`](https://github.com/Jiyuan-Tan/CausalSmith) at `a7085d88d2e4b30003db7097ca374f4718da0f01`, `StatementScan.lean` and `LibraryIndexCore.lean` (Causalean, Copyright 2026 Jiyuan Tan) | Apache-2.0 | the probe text of `scripts/check_fingerprints.py`, a copy of the plugin `lean-bridge`; the notice is at its head and the license text at its end |
| the Lean definitions that Aeneas generates from seven functions of `src/`, and the docstrings and attributes of the two templates that it generates for the external entries | [`AeneasVerif/aeneas`](https://github.com/AeneasVerif/aeneas) at `5a1b6eb7abc81e3ec82724c23a4b027d5b7c0a91` | Apache-2.0 | `model/lean/PeluangModelGen/Types.lean` and `Funs.lean` (generated, not edited); `TypesExternal.lean` and `FunsExternal.lean` (the bodies written by hand) |
