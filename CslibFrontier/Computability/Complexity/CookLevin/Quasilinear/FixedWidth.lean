/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Formula

/-!
# The fixed-width formula of a layout

`Layout.formulaFW` shifts every variable of `Layout.formula` by `2 ^ variableBits`. Every variable
of the formula is below `2 ^ variableBits` (`Layout.lt_of_mem_formula`), so after the shift every
variable has exactly `variableBits + 1` binary digits. The shift is injective, so the shifted
formula is satisfiable exactly when all constraints can be met
(`Layout.satisfiable_formulaFW_iff`).

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.formulaFW`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.satisfiable_formulaFW_iff`.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.Logic.PL

namespace Layout

variable (Λ : Layout) (D : MachineData) (x : List Bool)

/-- The formula of a layout with every variable shifted by `2 ^ variableBits`, so that every
variable has the same number of binary digits. -/
@[expose] def formulaFW : CNF ℕ :=
  (Λ.formula D x).relabel (· + 2 ^ Λ.variableBits D.pairs.length)

/-- **The fixed-width formula is satisfiable exactly when all constraints can be met.** -/
theorem satisfiable_formulaFW_iff (hD : D.Fits Λ) :
    (Λ.formulaFW D x).Satisfiable ↔ ∃ σ : ℕ → Bool, Λ.Sat D x σ :=
  (CNF.satisfiable_relabel (add_left_injective _) _).trans (Λ.satisfiable_formula_iff D x hD)

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
