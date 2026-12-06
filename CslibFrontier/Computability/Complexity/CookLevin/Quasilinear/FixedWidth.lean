/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Formula
public import CslibFrontier.Logics.Propositional.CNF.FixedWidth

/-!
# The fixed-width formula of a layout

`Layout.formulaFW` shifts every variable of `Layout.formula` by `2 ^ variableBits`. Every variable
of the formula is below `2 ^ variableBits` (`Layout.lt_of_mem_formula`), so after the shift every
variable has exactly `variableBits + 1` binary digits. The shift is injective, so the shifted
formula is satisfiable exactly when all constraints can be met
(`Layout.satisfiable_formulaFW_iff`). Every clause then encodes to exactly
`3 * (4 * variableBits + 9)` bits (`Layout.length_encClause_of_mem_formulaFW`), so the encoded
formula has exactly `2 ^ addressBits * (6 * (4 * variableBits + 9) + 1)` bits
(`Layout.length_encCNFOver_formulaFW`), and bit `q` of it lies in a clause found by division.

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.formulaFW`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.satisfiable_formulaFW_iff`.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.length_encClause_of_mem_formulaFW`,
  `Layout.length_encCNFOver_formulaFW`.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.Encoding Cslib.Logic.PL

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

/-- **Every clause of the fixed-width formula has the same encoded width**,
`3 * (4 * variableBits + 9)` bits. -/
theorem length_encClause_of_mem_formulaFW (hD : D.Fits Λ) {d : Clause ℕ}
    (hd : d ∈ Λ.formulaFW D x) :
    (encClause encNat d).length = 3 * (4 * Λ.variableBits D.pairs.length + 9) := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
  rw [length_encClause_relabel_add_two_pow c fun l hl => Λ.lt_of_mem_formula D x hD hc hl,
    Λ.length_of_mem_formula D x hc]

/-- **The encoded fixed-width formula has an exact length**: `2 ^ addressBits` clauses of
`2 * (3 * (4 * variableBits + 9)) + 1` bits each, delimiters included. -/
theorem length_encCNFOver_formulaFW (hD : D.Fits Λ) :
    (encCNFOver encNat (Λ.formulaFW D x)).length =
      2 ^ Λ.addressBits D.pairs.length *
        (2 * (3 * (4 * Λ.variableBits D.pairs.length + 9)) + 1) := by
  rw [formulaFW, length_encCNFOver_relabel_add_two_pow _
    (fun c hc => Λ.length_of_mem_formula D x hc)
    (fun c hc l hl => Λ.lt_of_mem_formula D x hD hc hl), length_formula]

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
