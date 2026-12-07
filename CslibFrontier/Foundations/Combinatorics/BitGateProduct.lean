/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.BitGate
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# Products of single-target bit gates

A *gate product* for a list of target bits is a composite of single-target gates (`IsBitGate`)
on those bits, the first target acting first. Products with targets `t₁ … t_r … t₁` (a *V shape*)
are the shape of the Beneš looping decomposition of a permutation of words
([Benes1964]; [DeVosVanRentergem2008]).

## Main definitions

* `Cslib.IsGateProduct`: a function is a product of gates on a list of target bits.

## Main results

* `Cslib.IsGateProduct.append`: products compose along concatenated target lists.
* `Cslib.isBitGate_id`: the identity is a gate on every bit.
* `Cslib.isBitGate_of_forall_ne`: a permutation of words that keeps every bit but `i` is a gate on
  bit `i`.

## References

* [V. E. Beneš, *Optimal rearrangeable multistage connecting networks*][Benes1964]
* [A. De Vos and Y. Van Rentergem, *Young subgroups for reversible computers*]
  [DeVosVanRentergem2008]
-/

@[expose] public section

namespace Cslib

variable {n : ℕ}

/-- `G` is a product of single-target bit gates on the bits `ts`, the first bit of `ts` acting
first. -/
inductive IsGateProduct :
    List (Fin n) → ((Fin n → ZMod 2) → Fin n → ZMod 2) → Prop
  /-- The empty product is the identity. -/
  | nil : IsGateProduct [] id
  /-- A gate on `t`, followed by a product on `ts`. -/
  | cons {t : Fin n} {ts : List (Fin n)} {G F : (Fin n → ZMod 2) → Fin n → ZMod 2} :
      IsBitGate t G → IsGateProduct ts F → IsGateProduct (t :: ts) (F ∘ G)

/-- The identity is a gate on every bit: its control is `0`. -/
theorem isBitGate_id (i : Fin n) : IsBitGate i (id : (Fin n → ZMod 2) → Fin n → ZMod 2) :=
  ⟨fun _ => 0, fun _ => rfl, funext fun w => by simp [bitGate]⟩

/-- A single gate is a product on its one target. -/
theorem IsGateProduct.single {t : Fin n} {G : (Fin n → ZMod 2) → Fin n → ZMod 2}
    (hG : IsBitGate t G) : IsGateProduct [t] G := by
  have h := IsGateProduct.cons hG IsGateProduct.nil
  exact h

private theorem flipBit_ne_self (i : Fin n) (w : Fin n → ZMod 2) : flipBit i w ≠ w := fun h =>
  by simpa using congrFun h i

/-- A permutation of words that keeps every bit other than `i` is a gate on bit `i`. Flipping bit
`i` of a word flips bit `i` of its image, because the two images agree off `i` and differ. -/
theorem isBitGate_of_forall_ne (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n)
    (hπ : ∀ j, j ≠ i → ∀ w, π w j = w j) :
    IsBitGate i (π : (Fin n → ZMod 2) → Fin n → ZMod 2) := by
  refine ⟨fun w => w i + π w i, fun w => ?_, funext fun w => ?_⟩
  · have hne : π (flipBit i w) i ≠ π w i := fun h => by
      refine flipBit_ne_self i w (π.injective (funext fun j => ?_))
      by_cases hj : j = i
      · subst hj
        exact h
      · rw [hπ j hj (flipBit i w), hπ j hj w, flipBit_apply_of_ne hj]
    have h1 : π (flipBit i w) i = π w i + 1 :=
      sub_eq_iff_eq_add'.mp (ZMod.ne_zero_iff_eq_one.mp (sub_ne_zero.mpr hne))
    change flipBit i w i + π (flipBit i w) i = w i + π w i
    rw [flipBit_apply_self, h1]
    linear_combination CharTwo.add_self_eq_zero (1 : ZMod 2)
  · funext j
    by_cases hj : j = i
    · subst hj
      rw [bitGate_apply_self, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · rw [bitGate_apply_of_ne hj, hπ j hj]

/-- Gate products compose along concatenated target lists: `G` after `F`. -/
theorem IsGateProduct.append {ts us : List (Fin n)}
    {F G : (Fin n → ZMod 2) → Fin n → ZMod 2} (hF : IsGateProduct ts F)
    (hG : IsGateProduct us G) : IsGateProduct (ts ++ us) (G ∘ F) := by
  induction hF with
  | nil => simpa using hG
  | cons hH _ ih =>
    have h := IsGateProduct.cons hH ih
    exact h

end Cslib
