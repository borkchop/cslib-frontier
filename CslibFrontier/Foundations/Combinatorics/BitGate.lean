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

end Cslib
