/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.Encoding
import Mathlib.Data.Nat.Size

/-!
# Fixed-width variable encodings

Shifting every variable below `2 ^ w` by `2 ^ w` makes its binary encoding exactly `w + 1` bits
long (`Nat.size_add_two_pow`). After this shift, each literal of a clause has the same encoded
length, so a clause of `L` literals encodes to exactly `L * (4 * w + 9)` bits
(`Cslib.Logic.PL.length_encClause_relabel_add_two_pow`), and a formula whose clauses all have `L`
literals encodes to a fixed number of bits per clause
(`Cslib.Logic.PL.length_encCNFOver_relabel_add_two_pow`). Satisfiability is unchanged, since
the shift is injective (`Cslib.Logic.PL.CNF.satisfiable_relabel`).

These are the fixed-width facts used to locate a bit of an encoded formula by arithmetic alone.

## Main statements

* `Nat.size_add_two_pow`.
* `Cslib.Logic.PL.length_encClause_relabel_add_two_pow`.
* `Cslib.Logic.PL.length_encCNFOver_relabel_add_two_pow`.
-/

public section

/-- A number in `[2 ^ w, 2 ^ (w + 1))` has binary length `w + 1`. -/
theorem Nat.size_add_two_pow {v w : ℕ} (h : v < 2 ^ w) : Nat.size (v + 2 ^ w) = w + 1 := by
  refine le_antisymm (Nat.size_le.mpr ?_) (Nat.lt_size.mpr (Nat.le_add_left _ _))
  rw [pow_succ]
  omega

namespace Cslib.Logic.PL

open Cslib.Encoding Turing.MultiTapeTM

/-- **Shifted clauses have fixed width.** If every variable of `c` is below `2 ^ w`, then after
shifting the variables by `2 ^ w` each literal encodes to `4 * w + 9` bits. -/
theorem length_encClause_relabel_add_two_pow {w : ℕ} (c : Clause ℕ)
    (hc : ∀ l ∈ c, l.1 < 2 ^ w) :
    (encClause encNat (c.relabel (· + 2 ^ w))).length = c.length * (4 * w + 9) := by
  induction c with
  | nil => simp [Clause.relabel]
  | cons l c ih =>
    have e : (encNat (l.1 + 2 ^ w)).length = w + 1 :=
      (Nat.size_eq_bits_len _).trans (Nat.size_add_two_pow (hc l (by simp)))
    have ih' := ih fun l' hl' => hc l' (by simp [hl'])
    simp only [Clause.relabel, List.map_cons, encClause] at ih' ⊢
    rw [encList_cons, List.length_append, length_delimit, length_encProd, ih']
    simp only [Prod.map_fst, e, Turing.MultiTapeTM.encBool_apply, List.length_cons, List.length_nil]
    ring

/-- **Shifted formulas have fixed width per clause.** If every clause of `φ` has `L` literals
and every variable is below `2 ^ w`, then after shifting the variables by `2 ^ w` each clause of
the encoded formula takes `2 * (L * (4 * w + 9)) + 1` bits. -/
theorem length_encCNFOver_relabel_add_two_pow {w L : ℕ} (φ : CNF ℕ)
    (hlen : ∀ c ∈ φ, c.length = L) (hv : ∀ c ∈ φ, ∀ l ∈ c, l.1 < 2 ^ w) :
    (encCNFOver encNat (φ.relabel (· + 2 ^ w))).length =
      φ.length * (2 * (L * (4 * w + 9)) + 1) := by
  induction φ with
  | nil => simp [CNF.relabel]
  | cons c φ ih =>
    have hc := length_encClause_relabel_add_two_pow c (hv c (by simp))
    have ih' := ih (fun c' hc' => hlen c' (by simp [hc'])) fun c' hc' => hv c' (by simp [hc'])
    simp only [CNF.relabel, List.map_cons, encCNFOver] at ih' hc ⊢
    rw [encList_cons, List.length_append, length_delimit, hc, ih', hlen c (by simp),
      List.length_cons]
    ring

end Cslib.Logic.PL
