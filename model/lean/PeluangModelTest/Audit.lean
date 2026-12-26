/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
import PeluangModelLint
import PeluangModelTest
import PeluangModelTest.Lint
import PeluangModelTest.Plant.Axiom
import PeluangModelTest.Plant.ModuleTheorem
import PeluangModelTest.Plant.PlainTheorem

/-!
# Audit

Runs `#peluangModel_test_audit` over the `.lean` files of the
`PeluangModelTest` library and the imported `PeluangModelTest` modules;
an audit finding is an error of this file.
-/

#peluangModel_test_audit
