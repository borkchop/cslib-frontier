/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Layout

/-!
# Input-head moves as a clamped increment

The input head moves by one cell, but stays within `[0, n + 1]` (`StepRecord.moveIn`). In binary
this is an increment or decrement of the position, suppressed at the two ends: the increment flag
is "move right and not at `n + 1`" and the decrement flag is "move left and not at `0`". This file
proves that the adder digits `addTarget` with these flags are the binary digits of the moved
position (`clampAdd_bitsVal`), and conversely (`testBit_moveIn`).

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.incFlag`, `decFlag`: the clamped move flags.

## Main statements

* `clampAdd_bitsVal`, `testBit_moveIn`.
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.Quasilinear

/-- The increment flag of an input-head move: right, unless at `n + 1`. -/
def incFlag (n z : ℕ) (m : SignType) : Bool := moveBit m 0 && !decide (z = n + 1)

/-- The decrement flag of an input-head move: left, unless at `0`. -/
def decFlag (z : ℕ) (m : SignType) : Bool := moveBit m 1 && !decide (z = 0)

theorem moveIn_neg {n z : ℕ} (hz : z ≤ n + 1) : StepRecord.moveIn n z .neg = z - 1 := by
  unfold StepRecord.moveIn
  have : ((SignType.neg : SignType) : ℤ) = -1 := rfl
  rw [this]
  omega

theorem moveIn_pos {n z : ℕ} (hz : z ≤ n + 1) :
    StepRecord.moveIn n z .pos = if z = n + 1 then n + 1 else z + 1 := by
  unfold StepRecord.moveIn
  have : ((SignType.pos : SignType) : ℤ) = 1 := rfl
  rw [this]
  split_ifs <;> omega

/-- **The clamped adder computes the input-head move.** -/
theorem clampAdd_bitsVal {f g : ℕ → Bool} {w n : ℕ} (m : SignType) (hzn : bitsVal f w ≤ n + 1)
    (hw : n + 2 ≤ 2 ^ w)
    (hg : ∀ i < w, g i = addTarget (incFlag n (bitsVal f w) m) (decFlag (bitsVal f w) m) f i) :
    bitsVal g w = StepRecord.moveIn n (bitsVal f w) m := by
  set z := bitsVal f w with hz
  cases m with
  | zero =>
    rw [bitsVal_congr (g := f) fun i hi => (hg i hi).trans
      (by simp [addTarget, incFlag, decFlag, moveBit]), ← hz]
    exact (StepRecord.moveIn_zero hzn).symm
  | neg =>
    rw [moveIn_neg hzn]
    by_cases h0 : z = 0
    · rw [bitsVal_congr (g := f) fun i hi => (hg i hi).trans
        (by simp [addTarget, incFlag, decFlag, moveBit, h0]), ← hz, h0]
    · have hd := bitsVal_decDigit_add_one f w
      have hne : ¬ ∀ j < w, f j = false := fun hall => by
        rw [bitsVal_congr hall, bitsVal_false] at hz
        omega
      rw [ite_eq_right hne, ← hz] at hd
      rw [bitsVal_congr (g := decDigit f) fun i hi => (hg i hi).trans
        (by simp [addTarget, incFlag, decFlag, moveBit, h0])]
      omega
  | pos =>
    rw [moveIn_pos hzn]
    by_cases hE : z = n + 1
    · rw [ite_eq_left hE, bitsVal_congr (g := f) fun i hi => (hg i hi).trans
        (by simp [addTarget, incFlag, decFlag, moveBit, hE]), ← hz, hE]
    · rw [ite_eq_right hE, bitsVal_congr (g := incDigit f) fun i hi => (hg i hi).trans
        (by simp [addTarget, incFlag, decFlag, moveBit, hE]), bitsVal_incDigit, ← hz,
        Nat.mod_eq_of_lt (by omega)]

/-- **The binary digits of the moved input head are the clamped adder's digits.** -/
theorem testBit_moveIn {w n z : ℕ} (m : SignType) (hzn : z ≤ n + 1) (hw : n + 2 ≤ 2 ^ w)
    {i : ℕ} (hi : i < w) :
    (StepRecord.moveIn n z m).testBit i =
      addTarget (incFlag n z m) (decFlag z m) (fun i => z.testBit i) i := by
  have hz : bitsVal (fun i => z.testBit i) w = z := bitsVal_testBit _ _ (by omega)
  have h := clampAdd_bitsVal (g := fun i => addTarget (incFlag n z m) (decFlag z m)
    (fun i => z.testBit i) i) m (hz ▸ hzn) hw (fun i _ => by rw [hz])
  rw [hz] at h
  rw [← h]
  exact Nat.testBit_ofBits_lt (fun j : Fin w =>
    addTarget (incFlag n z m) (decFlag z m) (fun i => z.testBit i) j) i hi

end Cslib.Complexity.CookLevin.Quasilinear
