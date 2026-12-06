/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.Hall.Basic

/-!
# Single-target bit gates and the looping step

A single-target gate on bit `i` of a binary word flips bit `i` exactly when a control function of
the word says so ([DeVosVanRentergem2008]). When the control ignores bit `i`, the gate is an
involution. Such gates are the switches of rearrangeable permutation networks: a `2 × 2` switch
either keeps or exchanges the two words that differ only in bit `i`.

The looping step of Beneš's rearrangeable networks ([Benes1964]; the looping algorithm of
[Waksman1968]) splits any permutation `π` of words as a gate on bit `i`, then a bijection that
keeps bit `i`, then a gate on bit `i` ([DeVosVanRentergem2008], via Birkhoff's theorem). Its
combinatorial core is a two-coloring of the words that differs on every input pair
`{w, flipBit i w}` and on every output pair pulled back along `π`. Here that coloring comes from a
perfect matching between input pairs and output pairs, given by Hall's marriage theorem
([Hall1935]; Mathlib's `Fintype.all_card_le_filter_rel_iff_exists_injective`).

This is the first step toward routing every permutation on the wrapped de Bruijn graph, which the
reduction from circuit satisfiability to de Bruijn coloring uses ([BenSassonSudan2008], §5.2,
Theorem 5.8; [PolishchukSpielman1994]). Iterating the split over all bits, scheduling the gates on
the wrapped de Bruijn graph, and routing every permutation remain open under #8457.

## Main definitions

* `Cslib.flipBit`: flip one bit of a word.
* `Cslib.bitGate`: the single-target gate on bit `i` with a given control.
* `Cslib.IsBitGate`: a map is a single-target gate on bit `i` whose control ignores bit `i`.

## Main results

* `Cslib.bitGate_bitGate`: a gate whose control ignores its target bit is an involution.
* `Cslib.exists_looping_coloring`: the looping two-coloring, from Hall's theorem.
* `Cslib.exists_bitGate_split`: every permutation of words is a gate on bit `i`, then a bijection
  that keeps bit `i` and every bit the permutation keeps, then a gate on bit `i`.

## References

* [V. E. Beneš, *Optimal rearrangeable multistage connecting networks*][Benes1964]
* [A. Waksman, *A permutation network*][Waksman1968]
* [A. De Vos and Y. Van Rentergem, *Young subgroups for reversible computers*]
  [DeVosVanRentergem2008]
* [P. Hall, *On representatives of subsets*][Hall1935]
* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008]
* [A. Polishchuk and D. A. Spielman, *Nearly-linear size holographic proofs*]
  [PolishchukSpielman1994]
-/

@[expose] public section

namespace Cslib

variable {n : ℕ}

/-- Flip bit `i` of a word. -/
def flipBit (i : Fin n) (w : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  Function.update w i (w i + 1)

/-- The single-target gate on bit `i` with control `h`: add `h w` to bit `i` of `w`. -/
def bitGate (i : Fin n) (h : (Fin n → ZMod 2) → ZMod 2) (w : Fin n → ZMod 2) :
    Fin n → ZMod 2 :=
  Function.update w i (w i + h w)

/-- `G` is the single-target gate on bit `i` of a control that ignores bit `i`. -/
def IsBitGate (i : Fin n) (G : (Fin n → ZMod 2) → Fin n → ZMod 2) : Prop :=
  ∃ h : (Fin n → ZMod 2) → ZMod 2, (∀ w, h (flipBit i w) = h w) ∧ G = bitGate i h

@[simp]
theorem flipBit_apply_self (i : Fin n) (w : Fin n → ZMod 2) : flipBit i w i = w i + 1 :=
  Function.update_self _ _ _

theorem flipBit_apply_of_ne {i j : Fin n} (h : j ≠ i) (w : Fin n → ZMod 2) :
    flipBit i w j = w j :=
  Function.update_of_ne h _ _

@[simp]
theorem bitGate_apply_self (i : Fin n) (h : (Fin n → ZMod 2) → ZMod 2) (w : Fin n → ZMod 2) :
    bitGate i h w i = w i + h w :=
  Function.update_self _ _ _

theorem bitGate_apply_of_ne {i j : Fin n} (hj : j ≠ i) (h : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin n → ZMod 2) : bitGate i h w j = w j :=
  Function.update_of_ne hj _ _

private theorem zmod2_eq_zero_or_eq_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- A gate whose control ignores its target bit is an involution. -/
theorem bitGate_bitGate {i : Fin n} {h : (Fin n → ZMod 2) → ZMod 2}
    (hh : ∀ w, h (flipBit i w) = h w) (w : Fin n → ZMod 2) :
    bitGate i h (bitGate i h w) = w := by
  have hb : h (bitGate i h w) = h w := by
    rcases zmod2_eq_zero_or_eq_one (h w) with h0 | h1
    · simp [bitGate, h0, Function.update_eq_self]
    · have : bitGate i h w = flipBit i w := by simp [bitGate, flipBit, h1]
      rw [this, hh]
  rw [bitGate, hb, bitGate, Function.update_idem, Function.update_self, add_assoc,
    CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]

private theorem zmod2_add_one_ne (x : ZMod 2) : x + 1 ≠ x := by
  revert x; decide

/-- **The looping coloring** ([Benes1964], [Waksman1968]). For every permutation `π` of words
and every bit `i`, some coloring differs on each input pair `{w, flipBit i w}` and on each output
pair `{π w, flipBit i (π w)}`, pulled back along `π`. The coloring comes from a perfect matching
between input pairs and output pairs, given by Hall's marriage theorem ([Hall1935]). -/
theorem exists_looping_coloring (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n) :
    ∃ c : (Fin n → ZMod 2) → ZMod 2,
      (∀ w, c (flipBit i w) ≠ c w) ∧ (∀ w, c (π.symm (flipBit i (π w))) ≠ c w) := by
  classical
  -- Pairs are named by their member with bit `i` equal to zero.
  let P := {w : Fin n → ZMod 2 // w i = 0}
  let z : (Fin n → ZMod 2) → P := fun w => ⟨Function.update w i 0, by simp⟩
  let r : P → P → Prop := fun p q => ∃ e : ZMod 2, z (π (Function.update p.val i e)) = q
  have hz_flip : ∀ w, z (flipBit i w) = z w := fun w => by
    simp [z, flipBit, Function.update_idem]
  have hupd_z : ∀ w, Function.update (z w).val i (w i) = w := fun w => by
    simp [z, Function.update_idem, Function.update_eq_self]
  have hz_upd : ∀ (p : P) e, z (Function.update p.val i e) = p := fun p e => by
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst hj; simp [z, p.property]
    · simp [z, hj]
  have hall :
      ∀ A : Finset P, A.card ≤ (Finset.univ.filter fun q => ∃ p ∈ A, r p q).card := by
    intro A
    set N := Finset.univ.filter fun q => ∃ p ∈ A, r p q
    let T : Finset (Fin n → ZMod 2) :=
      (N ×ˢ (Finset.univ : Finset (ZMod 2))).image fun qe => Function.update qe.fst.val i qe.snd
    have h1 : (A ×ˢ (Finset.univ : Finset (ZMod 2))).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun pe => π (Function.update pe.fst.val i pe.snd))
        ?_ ?_
      · intro pe hpe
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hpe
        simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
          Finset.mem_univ, and_true, Prod.exists]
        refine ⟨z (π (Function.update pe.fst.val i pe.snd)),
          π (Function.update pe.fst.val i pe.snd) i, ?_, hupd_z _⟩
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨pe.fst, hpe.left, pe.snd, rfl⟩
      · intro pe _ pe' _ h
        have h' := π.injective h
        have he : pe.snd = pe'.snd := by
          simpa using congrFun h' i
        have hp : pe.fst = pe'.fst := by
          have := congrArg z h'
          rwa [hz_upd, hz_upd] at this
        exact Prod.ext hp he
    have h2 : T.card ≤ (N ×ˢ (Finset.univ : Finset (ZMod 2))).card := Finset.card_image_le
    simp only [Finset.card_product] at h1 h2
    have := h1.trans h2
    exact Nat.le_of_mul_le_mul_right this (by simp)
  obtain ⟨f, hf, hfr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  have hfb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩
  choose e he using hfr
  -- The chosen member of each input pair gets color `0`, the other gets color `1`.
  let c : (Fin n → ZMod 2) → ZMod 2 := fun w => w i + e (z w)
  have hc0 : ∀ w, c w = 0 ↔ w i = e (z w) := fun w => CharTwo.add_eq_zero
  have hmatch : ∀ x, c x = 0 → f (z x) = z (π x) := by
    intro x hx
    rw [← he (z x), ← (hc0 x).mp hx, hupd_z]
  refine ⟨c, fun w => ?_, fun w => ?_⟩
  · change (flipBit i w) i + e (z (flipBit i w)) ≠ w i + e (z w)
    rw [hz_flip]
    simp only [flipBit, Function.update_self]
    generalize w i = a
    generalize e (z w) = b
    revert a b
    decide
  · -- In the output pair of `π w`, exactly the matched member has color `0`.
    set v := π.symm (flipBit i (π w)) with hv
    have hπv : π v = flipBit i (π w) := by rw [hv, Equiv.apply_symm_apply]
    have hzv : z (π v) = z (π w) := by rw [hπv, hz_flip]
    have hvw : v ≠ w := by
      intro h
      have h1 : flipBit i (π w) = π w := hπv.symm.trans (congrArg π h)
      have := congrFun h1 i
      simp only [flipBit, Function.update_self] at this
      exact zmod2_add_one_ne _ this
    have key : ∀ x y, z (π x) = z (π y) → c x = 0 → c y = 0 → x = y := by
      intro x y hxy hx hy
      have hzxy : z x = z y := hf ((hmatch x hx).trans (hxy.trans (hmatch y hy).symm))
      rw [← hupd_z x, ← hupd_z y, (hc0 x).mp hx, (hc0 y).mp hy, hzxy]
    -- The two members of an output pair are `π w` and `π v`.
    have hpair : ∀ x, z (π x) = z (π w) → x = w ∨ x = v := by
      intro x hx
      rcases zmod2_eq_zero_or_eq_one ((π x) i + (π w) i) with h | h
      · left
        apply π.injective
        have hxi : (π x) i = (π w) i := CharTwo.add_eq_zero.mp h
        calc π x = Function.update (z (π x)).val i ((π x) i) := (hupd_z _).symm
          _ = Function.update (z (π w)).val i ((π w) i) := by rw [hx, hxi]
          _ = π w := hupd_z _
      · right
        apply π.injective
        have hxi : (π x) i = (π w) i + 1 := by
          generalize (π x) i = a at h ⊢
          generalize (π w) i = b at h ⊢
          revert a b
          decide
        rw [hπv]
        calc π x = Function.update (z (π x)).val i ((π x) i) := (hupd_z _).symm
          _ = Function.update (Function.update (π w) i 0) i ((π w) i + 1) := by
            rw [hx, hxi]
          _ = flipBit i (π w) := by rw [Function.update_idem]; rfl
    rcases zmod2_eq_zero_or_eq_one (c w) with hw | hw
    · intro h
      exact hvw (key v w hzv (h.trans hw) hw)
    · -- The matched member of the pair is not `w`, so it is `v`.
      obtain ⟨p, hp⟩ := hfb.surjective (z (π w))
      have hm : z (π (Function.update p.val i (e p))) = z (π w) := (he p).trans hp
      have hmc : c (Function.update p.val i (e p)) = 0 := by
        rw [hc0, hz_upd, Function.update_self]
      rcases hpair _ hm with h | h
      · rw [h, hw] at hmc
        exact absurd hmc one_ne_zero
      · rw [← h, hmc, hw]
        exact zero_ne_one

private theorem zmod2_eq_add_one_of_ne {x y : ZMod 2} (h : x ≠ y) : x = y + 1 := by
  revert x y; decide

/-- **The looping split** ([Benes1964]; [DeVosVanRentergem2008]). Every permutation `π` of words
is a gate on bit `i`, then a bijection that keeps bit `i`, then a gate on bit `i`. The middle
bijection also keeps every bit that `π` keeps. -/
theorem exists_bitGate_split (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n) :
    ∃ A B C : (Fin n → ZMod 2) → Fin n → ZMod 2, IsBitGate i A ∧ IsBitGate i C ∧
      Function.Bijective B ∧ (∀ w, B w i = w i) ∧
      (∀ j, (∀ w, π w j = w j) → ∀ w, B w j = w j) ∧ ∀ w, π w = A (B (C w)) := by
  obtain ⟨c, hin, hout⟩ := exists_looping_coloring π i
  -- Controls of the two gates.
  let hC : (Fin n → ZMod 2) → ZMod 2 := fun w => w i + c w
  let hA : (Fin n → ZMod 2) → ZMod 2 := fun y => y i + c (π.symm y)
  have hflip_i : ∀ w, flipBit i w i = w i + 1 := fun w => by simp [flipBit]
  have hCinv : ∀ w, hC (flipBit i w) = hC w := fun w => by
    simp only [hC, hflip_i, zmod2_eq_add_one_of_ne (hin w)]
    generalize w i = a; generalize c w = b; revert a b; decide
  have hAinv : ∀ y, hA (flipBit i y) = hA y := fun y => by
    have h := hout (π.symm y)
    rw [Equiv.apply_symm_apply] at h
    simp only [hA, hflip_i, zmod2_eq_add_one_of_ne h]
    generalize y i = a; generalize c (π.symm y) = b; revert a b; decide
  let A := bitGate i hA
  let C := bitGate i hC
  let B : (Fin n → ZMod 2) → Fin n → ZMod 2 := fun w => A (π (C w))
  have hAA : ∀ y, A (A y) = y := bitGate_bitGate hAinv
  have hCC : ∀ w, C (C w) = w := bitGate_bitGate hCinv
  have hAi : ∀ y, A y i = c (π.symm y) := fun y => by
    simp only [A, bitGate, hA, Function.update_self, ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add]
  have hCi : ∀ w, C w i = c w := fun w => by
    simp only [C, bitGate, hC, Function.update_self, ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add]
  have hBi : ∀ w, B w i = w i := fun w => by
    simp only [B, hAi, Equiv.symm_apply_apply]
    conv_rhs => rw [← hCC w]
    rw [hCi]
  refine ⟨A, B, C, ⟨hA, hAinv, rfl⟩, ⟨hC, hCinv, rfl⟩, ?_, hBi, ?_, ?_⟩
  · refine ⟨fun w w' h => ?_, fun y => ⟨C (π.symm (A y)), by simp [B, hCC, hAA]⟩⟩
    have := congrArg A h
    simp only [B, hAA] at this
    simpa [hCC] using congrArg C (π.injective this)
  · intro j hj w
    by_cases hji : j = i
    · subst hji
      exact hBi w
    · simp only [B, A, C, bitGate_apply_of_ne hji, hj]
  · intro w
    simp [B, hAA, hCC]

end Cslib
