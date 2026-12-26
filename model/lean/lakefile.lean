import Lake
open Lake DSL

package «PeluangModel» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`weak.linter.style.header, false⟩]

require "leanprover-community" / "mathlib" @ git "v4.37.1"

require aeneas from git "https://github.com/AeneasVerif/aeneas" @ "5a1b6eb7abc81e3ec82724c23a4b027d5b7c0a91" / "backends/lean"

require «Peluang» from "../../lean"

@[default_target]
lean_lib «PeluangModelGen»

@[default_target]
lean_lib «PeluangModel»

lean_lib «PeluangModelLint»

@[default_target]
lean_lib «PeluangModelTest» where
  globs := #[.andSubmodules `PeluangModelTest]
