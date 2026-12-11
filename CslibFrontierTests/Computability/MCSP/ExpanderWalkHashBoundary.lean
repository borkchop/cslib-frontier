/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.MCSP.SharpMagnification.ExpanderWalkHash
import Mathlib.Analysis.Complex.ExponentialBounds

-- The witnesses use the hash API without re-exporting it, so the imports stay private.
set_option linter.privateModule false

/-!
# Boundary of the CLY22 log-squared collision factor

Regression for issue #12127. The one-sided allowance exceeds `1` wherever the base collision
factor `3 * exp(-ℓ / 20480)` exceeds `1`, with `ℓ = clyLogSqOutputLength n`: on
`4 ≤ n < 2 ^ 3980` and again on `2 ^ 4096 ≤ n < 2 ^ 4157`. A one-gate constant-`true`
circuit meets that allowance for every `S ≥ 1` on both bands.

`2 ^ 4157` is where the base factor drops and stays below `1`. The magnification premises
stay vacuous on longer bands. For every `S ≥ 2` the image allowance exceeds `1` on
`2 ^ 4157 ≤ n < 2 ^ 5309`, and for every `S ≥ 3` on `2 ^ 4157 ≤ n < 2 ^ 5879`. For every
`|S| ≥ 3` the obstruction product exceeds `1` on `2 ^ 4157 ≤ n < 2 ^ 6743`. Those
products drop below `1` at the cutoffs: `2` times the factor at `n = 2 ^ 5309`, `3` times
at `n = 2 ^ 5879`, and `6` times at `n = 2 ^ 6743`. At `n = 2 ^ 8192`, where `ℓ = 80659`,
both `17` and `12` times the factor are strictly below `1`.

These checks do not prove a circuit lower bound.
-/

namespace CslibFrontierTests.Computability.MCSP.ExpanderWalkHashBoundary

open Cslib Cslib.Circuits Cslib.BitString
open Cslib.MCSP.SharpMagnification
open Real

section

-- Comparing `2 ^ 8192` evaluates that power, past the default `exponentiation.threshold` of 256.
-- The option ends with this section.
set_option exponentiation.threshold 9000

private theorem log_eq_pow (k : ℕ) : Nat.log 2 (2 ^ k) = k :=
  Nat.log_pow (by decide : 1 < 2) k

private theorem clyLogSqOutputLength_two_pow_8192 : clyLogSqOutputLength (2 ^ 8192) = 80659 := by
  have hL : Nat.log 2 (2 ^ 8192) = 8192 := log_eq_pow 8192
  have hLL : Nat.log 2 8192 = 13 := log_eq_pow 13
  rw [clyLogSqOutputLength, hL, hLL]
  decide

example : clyLogSqOutputLength (2 ^ 128) = 36 := by
  have hL : Nat.log 2 (2 ^ 128) = 128 := log_eq_pow 128
  have hLL : Nat.log 2 128 = 7 := log_eq_pow 7
  rw [clyLogSqOutputLength, hL, hLL]
  decide

private def constTrueCircuit (n : ℕ) : Circuit (fullSignature 2 Bool) n 1 :=
  Circuit.oneGate (FullOp.con true) Fin.elim0

private def constTrueProb (n s : ℕ) (hs : 1 ≤ s) : ProbabilisticB2Circuit n s where
  seed := Unit
  circuit := fun _ => constTrueCircuit n
  size_le := fun _ =>
    (Circuit.size_oneGate (σ := fullSignature 2 Bool) (n := n)
      (op := FullOp.con true) Fin.elim0).trans_le hs

/-- On both bands where the collision factor exceeds `1`, `hHard` is false for every `S ≥ 1`. -/
private theorem exists_constTrue_oneSided_of_clyVacuousLength {n sizeD S : ℕ} (hn : 4 ≤ n)
    (hS : 1 ≤ S) (hband : n < 2 ^ 3980 ∨ 2 ^ 4096 ≤ n ∧ n < 2 ^ 4157)
    (f : BitString n → Bool) :
    ∃ P : ProbabilisticB2Circuit n
        (2 * n + n / (32 * Nat.log 2 (Nat.log 2 n)) + 1 + sizeD),
      ComputesWithOneSidedError P f
        ((S : ℝ) * (3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480))) := by
  have hsize : 1 ≤ 2 * n + n / (32 * Nat.log 2 (Nat.log 2 n)) + 1 + sizeD :=
    Nat.le_add_right_of_le (Nat.le_add_left 1 _)
  have hfac : 1 < 3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) :=
    (one_lt_clyCollisionFactor_iff hn).mpr hband
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hε : 1 ≤ (S : ℝ) * (3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by
    calc
      (1 : ℝ) ≤ 3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) := le_of_lt hfac
      _ = 1 * (3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by ring
      _ ≤ (S : ℝ) * (3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480)) :=
        mul_le_mul_of_nonneg_right hS1 (mul_nonneg (by norm_num) (exp_nonneg _))
  refine ⟨constTrueProb n _ hsize, ?_⟩
  rw [computesWithOneSidedError_iff]
  refine ⟨fun x _ _ => ?_, fun x _ => (errorProb_le_one _ f x).trans hε⟩
  dsimp [constTrueProb, constTrueCircuit]
  rw [Circuit.eval_oneGate (σ := fullSignature 2 Bool) (I := fullInterpretation)
    (op := FullOp.con true) Fin.elim0 x 0]
  rfl

example (S sizeD : ℕ) (hS : 1 ≤ S) (f : BitString (2 ^ 128) → Bool) :
    ∃ P : ProbabilisticB2Circuit (2 ^ 128)
        (2 * 2 ^ 128 + 2 ^ 128 / (32 * Nat.log 2 (Nat.log 2 (2 ^ 128))) + 1 + sizeD),
      ComputesWithOneSidedError P f
        ((S : ℝ) * (3 * exp (-(clyLogSqOutputLength (2 ^ 128) : ℝ) / 20480))) :=
  exists_constTrue_oneSided_of_clyVacuousLength (by decide : 4 ≤ 2 ^ 128) hS
    (Or.inl (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 128 < 3980))) f

example (S sizeD : ℕ) (hS : 1 ≤ S) (f : BitString (2 ^ 4096) → Bool) :
    ∃ P : ProbabilisticB2Circuit (2 ^ 4096)
        (2 * 2 ^ 4096 + 2 ^ 4096 / (32 * Nat.log 2 (Nat.log 2 (2 ^ 4096))) + 1 + sizeD),
      ComputesWithOneSidedError P f
        ((S : ℝ) * (3 * exp (-(clyLogSqOutputLength (2 ^ 4096) : ℝ) / 20480))) :=
  exists_constTrue_oneSided_of_clyVacuousLength (by decide : 4 ≤ 2 ^ 4096) hS
    (Or.inr ⟨le_rfl, Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 4096 < 4157)⟩) f

example (x : BitString (2 ^ 4157)) :
    ¬ errorProb (constTrueProb (2 ^ 4157) 1 (by decide)) (fun _ => false) x ≤
        3 * exp (-(clyLogSqOutputLength (2 ^ 4157) : ℝ) / 20480) := by
  rw [(errorProb_eq_one_iff _ _ x).mpr fun _ => by
    dsimp [constTrueProb, constTrueCircuit]
    rw [Circuit.eval_oneGate (σ := fullSignature 2 Bool) (I := fullInterpretation)
      (op := FullOp.con true) Fin.elim0 x 0]
    change ¬ (true = false)
    decide]
  exact not_le_of_gt (clyCollisionFactor_lt_one (Nat.le_refl _))

private theorem clyLogSq_eq_div12 {n : ℕ}
    (hge : 2 ^ 12 ≤ Nat.log 2 n) (hlt : Nat.log 2 n < 2 ^ 13) :
    clyLogSqOutputLength n = (Nat.log 2 n) ^ 2 / (64 * 12) := by
  rw [clyLogSqOutputLength, Nat.log_eq_of_pow_le_of_lt_pow hge hlt]

private theorem clyLogSq_le_of_lt_pow {n a K : ℕ} (hlo : 2 ^ 4157 ≤ n) (hhi : n < 2 ^ a)
    (haLo : 0 < a) (haHi : a ≤ 2 ^ 13) (hdiv : (a - 1) ^ 2 / (64 * 12) ≤ K) :
    clyLogSqOutputLength n ≤ K := by
  have hge : 2 ^ 12 ≤ Nat.log 2 n :=
    (by decide : 2 ^ 12 ≤ 4157).trans (Nat.le_log_of_pow_le (by decide) hlo)
  have hlog : Nat.log 2 n ≤ a - 1 := by
    have hlt : Nat.log 2 n < a := Nat.log_lt_of_lt_pow' haLo.ne' hhi
    omega
  have hlt : Nat.log 2 n < 2 ^ 13 := by omega
  rw [clyLogSq_eq_div12 hge hlt]
  exact (Nat.div_le_div_right (Nat.pow_le_pow_left hlog 2)).trans hdiv

private theorem mul_exp_neg_lt_one_of_log {c ℓ : ℕ} (hc : 0 < c)
    (hlog : log (c : ℝ) < (ℓ : ℝ) / 20480) : (c : ℝ) * exp (-(ℓ : ℝ) / 20480) < 1 := by
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  exact (log_lt_iff_lt_exp (by exact_mod_cast hc)).mp hlog

private theorem clyLogSqOutputLength_two_pow_log12 (k : ℕ) (hlo : 2 ^ 12 ≤ k) (hhi : k < 2 ^ 13) :
    clyLogSqOutputLength (2 ^ k) = k ^ 2 / (64 * 12) := by
  rw [clyLogSqOutputLength, log_eq_pow k, Nat.log_eq_of_pow_le_of_lt_pow hlo hhi]

private theorem one_lt_mul_exp_neg_of_le {c K ℓ : ℕ} (hc : 0 < c) (hℓ : ℓ ≤ K)
    (hlog : (K : ℝ) / 20480 < log c) : 1 < (c : ℝ) * exp (-(ℓ : ℝ) / 20480) := by
  have hdiv : (ℓ : ℝ) / 20480 ≤ (K : ℝ) / 20480 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hℓ) (by norm_num)
  rw [neg_div, exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _), one_mul]
  exact (lt_log_iff_exp_lt (by exact_mod_cast hc)).mp (hdiv.trans_lt hlog)

example {n : ℕ} (hlo : 2 ^ 4157 ≤ n) (hhi : n < 2 ^ 5309) :
    1 < 2 * (3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by
  have hℓ : clyLogSqOutputLength n ≤ 36686 :=
    clyLogSq_le_of_lt_pow hlo hhi (by decide) (by decide)
      (by decide : (5309 - 1) ^ 2 / (64 * 12) ≤ 36686)
  have hlog : (36686 : ℝ) / 20480 < log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
    exact (by norm_num : (36686 : ℝ) / 20480 < 0.6931471803 + 1.0986122885).trans
      (add_lt_add log_two_gt_d9 log_three_gt_d9)
  have h6 : 1 < 6 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) :=
    one_lt_mul_exp_neg_of_le (by decide) hℓ hlog
  calc
    1 < 6 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) := h6
    _ = 2 * (3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by ring

example {n : ℕ} (hlo : 2 ^ 4157 ≤ n) (hhi : n < 2 ^ 5879) :
    1 < 3 * (3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by
  have hℓ : clyLogSqOutputLength n ≤ 44988 :=
    clyLogSq_le_of_lt_pow hlo hhi (by decide) (by decide)
      (by decide : (5879 - 1) ^ 2 / (64 * 12) ≤ 44988)
  have hlog : (44988 : ℝ) / 20480 < log 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
    exact (by norm_num : (44988 : ℝ) / 20480 < 2 * 1.0986122885).trans
      (mul_lt_mul_of_pos_left log_three_gt_d9 (by norm_num))
  have h9 : 1 < 9 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) :=
    one_lt_mul_exp_neg_of_le (by decide) hℓ hlog
  calc
    1 < 9 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) := h9
    _ = 3 * (3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by ring

example {n : ℕ} (hlo : 2 ^ 4157 ≤ n) (hhi : n < 2 ^ 6743) :
    1 < 6 * (3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by
  have hℓ : clyLogSqOutputLength n ≤ 59185 :=
    clyLogSq_le_of_lt_pow hlo hhi (by decide) (by decide)
      (by decide : (6743 - 1) ^ 2 / (64 * 12) ≤ 59185)
  have hlog : (59185 : ℝ) / 20480 < log 18 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    exact (by norm_num : (59185 : ℝ) / 20480 < 0.6931471803 + 2 * 1.0986122885).trans
      (add_lt_add log_two_gt_d9 (mul_lt_mul_of_pos_left log_three_gt_d9 (by norm_num)))
  have h18 : 1 < 18 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) :=
    one_lt_mul_exp_neg_of_le (by decide) hℓ hlog
  calc
    1 < 18 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) := h18
    _ = 6 * (3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by ring

example :
    2 * (3 * exp (-(clyLogSqOutputLength (2 ^ 5309) : ℝ) / 20480)) < 1 := by
  rw [clyLogSqOutputLength_two_pow_log12 5309 (by decide) (by decide)]
  have hℓ : 5309 ^ 2 / (64 * 12) = 36699 := by decide
  rw [hℓ]
  have hlog : log (6 : ℝ) < (36699 : ℝ) / 20480 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
    refine lt_trans ?_ (by norm_num : 0.6931471808 + 1.0986122888 < (36699 : ℝ) / 20480)
    exact add_lt_add log_two_lt_d9 log_three_lt_d9
  calc
    2 * (3 * exp (-(36699 : ℝ) / 20480)) = 6 * exp (-(36699 : ℝ) / 20480) := by ring
    _ < 1 := mul_exp_neg_lt_one_of_log (by decide) hlog

example :
    3 * (3 * exp (-(clyLogSqOutputLength (2 ^ 5879) : ℝ) / 20480)) < 1 := by
  rw [clyLogSqOutputLength_two_pow_log12 5879 (by decide) (by decide)]
  have hℓ : 5879 ^ 2 / (64 * 12) = 45003 := by decide
  rw [hℓ]
  have hlog : log (9 : ℝ) < (45003 : ℝ) / 20480 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
    refine lt_trans ?_ (by norm_num : 2 * 1.0986122888 < (45003 : ℝ) / 20480)
    exact mul_lt_mul_of_pos_left log_three_lt_d9 (by norm_num)
  calc
    3 * (3 * exp (-(45003 : ℝ) / 20480)) = 9 * exp (-(45003 : ℝ) / 20480) := by ring
    _ < 1 := mul_exp_neg_lt_one_of_log (by decide) hlog

example :
    6 * (3 * exp (-(clyLogSqOutputLength (2 ^ 6743) : ℝ) / 20480)) < 1 := by
  rw [clyLogSqOutputLength_two_pow_log12 6743 (by decide) (by decide)]
  have hℓ : 6743 ^ 2 / (64 * 12) = 59203 := by decide
  rw [hℓ]
  have hlog : log (18 : ℝ) < (59203 : ℝ) / 20480 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    refine lt_trans ?_ (by norm_num : 0.6931471808 + 2 * 1.0986122888 < (59203 : ℝ) / 20480)
    exact add_lt_add log_two_lt_d9 (mul_lt_mul_of_pos_left log_three_lt_d9 (by norm_num))
  calc
    6 * (3 * exp (-(59203 : ℝ) / 20480)) = 18 * exp (-(59203 : ℝ) / 20480) := by ring
    _ < 1 := mul_exp_neg_lt_one_of_log (by decide) hlog

example :
    17 * (3 * exp (-(clyLogSqOutputLength (2 ^ 8192) : ℝ) / 20480)) < 1 ∧
      12 * (3 * exp (-(clyLogSqOutputLength (2 ^ 8192) : ℝ) / 20480)) < 1 := by
  rw [clyLogSqOutputLength_two_pow_8192]
  have h17 : log (17 : ℝ) ≤ 4 * log 2 + 1 / 16 := by
    have hsplit : (17 : ℝ) = 2 ^ (4 : ℕ) * (17 / 16) := by norm_num
    rw [hsplit, log_mul (by norm_num) (by norm_num), log_pow]
    refine add_le_add_right ?_ _
    exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h51 : log (51 : ℝ) < (80659 : ℝ) / 20480 := by
    have hsplit : (51 : ℝ) = 3 * 17 := by norm_num
    rw [hsplit, log_mul (by norm_num) (by norm_num)]
    refine lt_of_le_of_lt (add_le_add_right h17 _) ?_
    refine lt_trans ?_ (by norm_num : 1.0986122888 + (4 * 0.6931471808 + 1 / 16) <
      (80659 : ℝ) / 20480)
    exact add_lt_add log_three_lt_d9
      (add_lt_add_left (mul_lt_mul_of_pos_left log_two_lt_d9 (by norm_num)) _)
  have hlt : 51 * exp (-(80659 : ℝ) / 20480) < 1 := by
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    exact (log_lt_iff_lt_exp (by norm_num)).mp h51
  have h17lt : 17 * (3 * exp (-(80659 : ℝ) / 20480)) < 1 := by
    calc
      17 * (3 * exp (-(80659 : ℝ) / 20480)) = 51 * exp (-(80659 : ℝ) / 20480) := by ring
      _ < 1 := hlt
  exact ⟨h17lt, (mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 17)
    (mul_nonneg (by norm_num) (exp_nonneg _))).trans_lt h17lt⟩

end

end CslibFrontierTests.Computability.MCSP.ExpanderWalkHashBoundary
