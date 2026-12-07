/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.BitGate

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
