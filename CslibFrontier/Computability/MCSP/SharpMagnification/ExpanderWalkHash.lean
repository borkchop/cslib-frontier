/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification.HighGirthDetector
import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Expander-Walk Linear Hash and Full CLY22 `2n + O(n / log log n)` Magnification

This module completes the unconditional construction of CLY22's linear
`2n + O(n / log log n)`-size `exp(-Ω(log² n / log log n))`-almost-universal `B₂` hash family
(Chen, Li, and Yang, CCC 2022, ECCC TR22-086, Constructions 4–5 and Theorems 1.1 & 3.9), and
instantiates the sharp hardness magnification bridges in `SharpMagnification.lean` without any
abstract hash hypothesis:

1. **Expander-walk linear hash `Hexpw` (`exists_expanderWalkHashB2`, CLY22 Lemma 3.5):**
   Combining an AGHP `1/10`-biased powering space
   (`Cslib.BitString.exists_isSmallBias_uniformOfFintype_map`) with a walk on the lazy `16`-regular
   shear-translation expander `(Cslib.RotationMap.shearTranslation (2 ^ w)).lazy` yields an
   `AlmostUniversalHashB2 n ℓ (n * ℓ + 1) ((1 - 1 / 20480) ^ ℓ)` family.
2. **Composed sharp hash (`exists_sharpAlmostUniversalHashB2`,
   `exists_sharpAlmostUniversalHashB2_logSq`):**
   Composing `exists_moderateHashB2` (`HighGirthDetector.lean`) with `exists_expanderWalkHashB2`
   via `AlmostUniversalHashB2.comp` yields, for all `n ≥ 2 ^ 128` and
   `1 ≤ ℓ ≤ clyLogSqOutputLength n` (`L = Nat.log 2 n`, `LL = Nat.log 2 L`), an
   `AlmostUniversalHashB2 n ℓ` family of `B₂` circuit size
   `2 * n + 2 * (n / L ^ 2) * ℓ + 1` and collision probability at most
   `3 * Real.exp (-ℓ / 20480)`. At `ℓ = clyLogSqOutputLength n` the size is at most
   `2 * n + n / (32 * LL) + 1`. That bound is strictly less than `1` for every `n ≥ 2 ^ 4157`
   (`clyCollisionFactor_lt_one`). It is strictly greater than `1` for `2 ^ 128 ≤ n < 2 ^ 3980`
   and again for `2 ^ 4096 ≤ n < 2 ^ 4157` (`one_lt_clyCollisionFactor_iff`), with an intermediate
   interval `2 ^ 3980 ≤ n < 2 ^ 4096` on which it is already strictly less than `1`.
3. **Unconditional sharp magnification (`exists_hard_hashedImage_of_hard_probabilisticB2_sharp`,
   `exists_hard_hashedObstruction_of_isB2Obstruction_sharp`,
   `gapMCSP_sharp_magnification_of_subquadratic`):**
   Direct instantiations of `SharpMagnification.lean`'s contrapositive magnification theorems at the
   unconditional `2n + O(n / log log n)` circuit-size threshold. The collision bound
   `3 * Real.exp (-ℓ / 20480)` drops strictly below `1` once `20480 * 2 ≤ ℓ` (for instance, for all
   `n ≥ 2 ^ 8192`). Non-trivial instantiation on a sparse language such as `GapMCSP[s₁, s₂]`
   requires sparsity `S` satisfying `S * (3 * Real.exp (-ℓ / 20480)) < 1`;
   `gapMCSP_sharp_error_lt_one_of_subquadratic` and `gapMCSP_sharp_magnification_of_subquadratic`
   verify this strictly-below-`1` error regime unconditionally for all `m ≥ 2 ^ 17` and
   sub-quadratic cutoffs `s₂ m ≤ m ^ 2 / (2 ^ 24 * (Nat.log 2 m) ^ 2)` (e.g., linear `s₂ m = m`
   for `m ≥ 2 ^ 32`, or `s₂ m = 3` at `m = 2 ^ 17`).

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086).
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.RotationMap Cslib.Probability
open Cslib.MCSP.Restrictions Finset
open scoped NNReal

-- Comparing `2 ^ 3980`, `2 ^ 4096`, and `2 ^ 4157` evaluates those powers, past the default
-- `exponentiation.threshold` of 256.
set_option exponentiation.threshold 4160

section CollisionFactor

open Real

/-!
`3 * exp(-ℓ / 20480) > 1` if and only if `ℓ ≤ 22499`, since `20480 * log 3` lies strictly
between `22499` and `22500`. The two comparisons are degree-4 Taylor bounds against Mathlib's
decimal bounds on `exp 1`.
-/

/-- Output length `ℓ = L ^ 2 / (64 * LL)` of the CLY22 log-squared `B₂` hash, where
`L = Nat.log 2 n` and `LL = Nat.log 2 L`. -/
abbrev clyLogSqOutputLength (n : ℕ) : ℕ :=
  (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))

private theorem exp_22499_div_lt_three : exp ((22499 : ℝ) / 20480) < 3 := by
  have hsplit : (22499 : ℝ) / 20480 = 1 + 2019 / 20480 := by norm_num
  rw [hsplit, exp_add]
  set y : ℝ := 2019 / 20480 with hydef
  have hy0 : 0 ≤ y := by norm_num [hydef]
  have hy1 : y ≤ 1 := by norm_num [hydef]
  have hub : exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * (4 + 1) / (24 * 4) := by
    have hub0 := exp_bound' hy0 hy1 (n := 4) (by decide)
    repeat rw [sum_range_succ] at hub0
    simpa [Nat.factorial] using hub0
  have hpoly : (0 : ℝ) < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * (4 + 1) / (24 * 4) := by
    positivity
  calc
    exp 1 * exp y ≤ exp 1 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * (4 + 1) / (24 * 4)) :=
      mul_le_mul_of_nonneg_left hub (exp_nonneg _)
    _ < 2.7182818286 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * (4 + 1) / (24 * 4)) :=
      mul_lt_mul_of_pos_right exp_one_lt_d9 hpoly
    _ < 3 := by norm_num [hydef]

private theorem three_lt_exp_22500_div : 3 < exp ((22500 : ℝ) / 20480) := by
  have hsplit : (22500 : ℝ) / 20480 = 1 + 101 / 1024 := by norm_num
  rw [hsplit, exp_add]
  set y : ℝ := 101 / 1024 with hydef
  have hy0 : 0 ≤ y := by norm_num [hydef]
  have hsum : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ exp y := by
    have hsum0 := sum_le_exp_of_nonneg hy0 4
    repeat rw [sum_range_succ] at hsum0
    simpa [Nat.factorial] using hsum0
  have hpos : (0 : ℝ) < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by positivity
  calc
    (3 : ℝ) < 2.7182818283 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by norm_num [hydef]
    _ < exp 1 * exp y := mul_lt_mul exp_one_gt_d9 hsum hpos (exp_nonneg _)

private theorem one_lt_three_mul_exp_neg_of_le {ℓ : ℕ} (hℓ : ℓ ≤ 22499) :
    1 < 3 * exp (-(ℓ : ℝ) / 20480) := by
  have hform : ∀ m : ℕ, (-(m : ℝ) / 20480) = -((m : ℝ) / 20480) := fun _ => by ring
  rw [hform]
  have hbase : 1 < 3 * exp (-((22499 : ℝ) / 20480)) := by
    rw [exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)]
    simpa using exp_22499_div_lt_three
  have hmono : exp (-((22499 : ℝ) / 20480)) ≤ exp (-((ℓ : ℝ) / 20480)) := by
    rw [exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hℓ) (by norm_num)
  exact hbase.trans_le (mul_le_mul_of_nonneg_left hmono (by norm_num))

private theorem three_mul_exp_neg_lt_one_of_ge {ℓ : ℕ} (hℓ : 22500 ≤ ℓ) :
    3 * exp (-(ℓ : ℝ) / 20480) < 1 := by
  have hform : ∀ m : ℕ, (-(m : ℝ) / 20480) = -((m : ℝ) / 20480) := fun _ => by ring
  rw [hform]
  have hbase : 3 * exp (-((22500 : ℝ) / 20480)) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    exact three_lt_exp_22500_div
  have hmono : exp (-((ℓ : ℝ) / 20480)) ≤ exp (-((22500 : ℝ) / 20480)) := by
    rw [exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hℓ) (by norm_num)
  exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans_lt hbase

private theorem div_le_of_lt_mul {a b k : ℕ} (hb : 0 < b) (h : a < b * (k + 1)) : a / b ≤ k := by
  by_contra hgt
  have hge : k + 1 ≤ a / b := Nat.succ_le_of_lt (not_le.mp hgt)
  have hmul : (k + 1) * b ≤ a := (Nat.le_div_iff_mul_le hb).mp hge
  have : b * (k + 1) ≤ a := by simpa [Nat.mul_comm] using hmul
  omega

private theorem le_div_of_mul_le {k b a : ℕ} (hb : 0 < b) (h : k * b ≤ a) : k ≤ a / b :=
  (Nat.le_div_iff_mul_le hb).mpr h

private theorem log_eq_of_two_pow_le {L a : ℕ} (hlo : 2 ^ a ≤ L) (hhi : L < 2 ^ (a + 1)) :
    Nat.log 2 L = a := by
  have hpos : 0 < L := (Nat.two_pow_pos a).trans_le hlo
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow Nat.one_lt_two hpos.ne').mpr hhi)
  · exact (Nat.le_log_iff_pow_le Nat.one_lt_two hpos.ne').mpr hlo

private theorem mul_1440000_le_pow (k : ℕ) (hk : 13 ≤ k) : 1440000 * k ≤ 2 ^ (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h4 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      calc
        2 ^ (2 * (k + 1)) = 2 ^ (2 * k + 2) := by ring
        _ = 2 ^ (2 * k) * 2 ^ 2 := by rw [pow_add]
        _ = 4 * 2 ^ (2 * k) := by simp [Nat.mul_comm]
    have h26 : 2 ^ 26 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hmul : 1440000 ≤ 3 * 2 ^ (2 * k) :=
      (by decide : 1440000 ≤ 3 * 2 ^ 26).trans (Nat.mul_le_mul_left 3 h26)
    calc
      1440000 * (k + 1) = 1440000 * k + 1440000 := by ring
      _ ≤ 2 ^ (2 * k) + 3 * 2 ^ (2 * k) := Nat.add_le_add ih hmul
      _ = 4 * 2 ^ (2 * k) := by ring
      _ = 2 ^ (2 * (k + 1)) := h4.symm

private theorem sq_div_log_le_22499 {L : ℕ} (hL : 128 ≤ L)
    (hband : L ≤ 3979 ∨ 4096 ≤ L ∧ L ≤ 4156) :
    L ^ 2 / (64 * Nat.log 2 L) ≤ 22499 := by
  have hposL : 0 < L := by omega
  have h7 : (2 : ℕ) ^ 7 = 128 := by decide
  have h11 : (2 : ℕ) ^ 11 = 2048 := by decide
  have h12 : (2 : ℕ) ^ 12 = 4096 := by decide
  have h13 : (2 : ℕ) ^ 13 = 8192 := by decide
  have hlog7 : 7 ≤ Nat.log 2 L :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two hposL.ne').mpr (by rwa [h7])
  rcases hband with hle | ⟨hlo, hhi⟩
  · by_cases h2048 : L < 2048
    · have hden : 448 ≤ 64 * Nat.log 2 L := by omega
      have hsq : L ^ 2 < 448 * 22500 := by
        have hsqle : L ^ 2 ≤ 2047 ^ 2 := Nat.pow_le_pow_left (by omega : L ≤ 2047) 2
        exact hsqle.trans_lt (by decide : 2047 ^ 2 < 448 * 22500)
      have hlt : L ^ 2 < (64 * Nat.log 2 L) * 22500 := by
        calc
          L ^ 2 < 448 * 22500 := hsq
          _ ≤ (64 * Nat.log 2 L) * 22500 := Nat.mul_le_mul_right 22500 hden
      exact div_le_of_lt_mul (by omega) hlt
    · have hlog : Nat.log 2 L = 11 := log_eq_of_two_pow_le (by rw [h11]; omega) (by
        rw [h12]; omega)
      rw [hlog]
      have hsq : L ^ 2 < 704 * 22500 := by
        have hsqle : L ^ 2 ≤ 3979 ^ 2 := Nat.pow_le_pow_left hle 2
        exact hsqle.trans_lt (by decide : 3979 ^ 2 < 704 * 22500)
      exact div_le_of_lt_mul (by decide) hsq
  · have hlog : Nat.log 2 L = 12 := log_eq_of_two_pow_le (by rw [h12]; omega) (by
      rw [h13]; omega)
    rw [hlog]
    have hsq : L ^ 2 < 768 * 22500 := by
      have hsqle : L ^ 2 ≤ 4156 ^ 2 := Nat.pow_le_pow_left hhi 2
      exact hsqle.trans_lt (by decide : 4156 ^ 2 < 768 * 22500)
    exact div_le_of_lt_mul (by decide) hsq

private theorem le_22500_sq_div_log {L : ℕ} (hband : 3980 ≤ L ∧ L ≤ 4095 ∨ 4157 ≤ L) :
    22500 ≤ L ^ 2 / (64 * Nat.log 2 L) := by
  have h11 : (2 : ℕ) ^ 11 = 2048 := by decide
  have h12 : (2 : ℕ) ^ 12 = 4096 := by decide
  have h13 : (2 : ℕ) ^ 13 = 8192 := by decide
  rcases hband with ⟨hlo, hhi⟩ | hlo
  · have hlog : Nat.log 2 L = 11 := log_eq_of_two_pow_le
      (by rw [h11]; omega) (by rw [h12]; omega)
    rw [hlog]
    refine le_div_of_mul_le (by decide) ?_
    exact (by decide : 22500 * 704 ≤ 3980 ^ 2).trans (Nat.pow_le_pow_left hlo 2)
  · by_cases h8192 : L < 8192
    · have hlog : Nat.log 2 L = 12 := log_eq_of_two_pow_le
        (by rw [h12]; omega) (by rw [h13]; exact h8192)
      rw [hlog]
      refine le_div_of_mul_le (by decide) ?_
      exact (by decide : 22500 * 768 ≤ 4157 ^ 2).trans (Nat.pow_le_pow_left hlo 2)
    · have hpos : 0 < L := by omega
      let k := Nat.log 2 L
      have hk : 13 ≤ k := (Nat.le_log_iff_pow_le Nat.one_lt_two hpos.ne').mpr (by
        rw [h13]; omega)
      have hpow : 2 ^ k ≤ L :=
        (Nat.le_log_iff_pow_le Nat.one_lt_two hpos.ne').mp (show k ≤ Nat.log 2 L from le_rfl)
      have hsq : 2 ^ (2 * k) ≤ L ^ 2 := by
        calc
          2 ^ (2 * k) = 2 ^ (k * 2) := by ring
          _ = (2 ^ k) ^ 2 := Nat.pow_mul 2 k 2
          _ ≤ L ^ 2 := Nat.pow_le_pow_left hpow 2
      have hden : 22500 * (64 * k) ≤ L ^ 2 := by
        calc
          22500 * (64 * k) = 1440000 * k := by ring
          _ ≤ 2 ^ (2 * k) := mul_1440000_le_pow k hk
          _ ≤ L ^ 2 := hsq
      exact le_div_of_mul_le (by omega) hden

private theorem log_band_of_vacuous {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (hband : n < 2 ^ 3980 ∨ 2 ^ 4096 ≤ n ∧ n < 2 ^ 4157) :
    128 ≤ Nat.log 2 n ∧ (Nat.log 2 n ≤ 3979 ∨ 4096 ≤ Nat.log 2 n ∧ Nat.log 2 n ≤ 4156) := by
  have hne : n ≠ 0 := (Nat.two_pow_pos 128).trans_le hn |>.ne'
  have h128 : 128 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le Nat.one_lt_two hne).mpr hn
  refine ⟨h128, ?_⟩
  rcases hband with hlt | ⟨hlo, hhi⟩
  · left
    have hlog : Nat.log 2 n < 3980 := (Nat.log_lt_iff_lt_pow Nat.one_lt_two hne).mpr hlt
    rw [show (3980 : ℕ) = Nat.succ 3979 by decide] at hlog
    exact Nat.le_of_lt_succ hlog
  · right
    refine ⟨(Nat.le_log_iff_pow_le Nat.one_lt_two hne).mpr hlo, ?_⟩
    have hlog : Nat.log 2 n < 4157 := (Nat.log_lt_iff_lt_pow Nat.one_lt_two hne).mpr hhi
    rw [show (4157 : ℕ) = Nat.succ 4156 by decide] at hlog
    exact Nat.le_of_lt_succ hlog

private theorem log_band_of_nonvacuous {n : ℕ}
    (hband : 2 ^ 3980 ≤ n ∧ n < 2 ^ 4096 ∨ 2 ^ 4157 ≤ n) :
    3980 ≤ Nat.log 2 n ∧ Nat.log 2 n ≤ 4095 ∨ 4157 ≤ Nat.log 2 n := by
  have hne : n ≠ 0 := by
    rcases hband with ⟨hlo, _⟩ | hlo
    · exact ((Nat.two_pow_pos 3980).trans_le hlo).ne'
    · exact ((Nat.two_pow_pos 4157).trans_le hlo).ne'
  rcases hband with ⟨hlo, hhi⟩ | hlo
  · left
    refine ⟨(Nat.le_log_iff_pow_le Nat.one_lt_two hne).mpr hlo, ?_⟩
    have hlog : Nat.log 2 n < 4096 := (Nat.log_lt_iff_lt_pow Nat.one_lt_two hne).mpr hhi
    rw [show (4096 : ℕ) = Nat.succ 4095 by decide] at hlog
    exact Nat.le_of_lt_succ hlog
  · right
    exact (Nat.le_log_iff_pow_le Nat.one_lt_two hne).mpr hlo

/-- For `n ≥ 2 ^ 128`, the log-squared collision bound `3 * exp(-ℓ / 20480)` is strictly
greater than `1` exactly on `n < 2 ^ 3980` and on `2 ^ 4096 ≤ n < 2 ^ 4157`.

`ℓ = clyLogSqOutputLength n` drops when `Nat.log 2 (Nat.log 2 n)` jumps at a power of two, so
the bound is not monotone in `n`. On both bands it exceeds `1`, and a one-sided allowance of
`S` times the bound is then at least `1` for every `S ≥ 1`. -/
theorem one_lt_clyCollisionFactor_iff {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    1 < 3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) ↔
      n < 2 ^ 3980 ∨ 2 ^ 4096 ≤ n ∧ n < 2 ^ 4157 := by
  constructor
  · intro hgt
    by_cases h3980 : n < 2 ^ 3980
    · exact Or.inl h3980
    · have h3980le : 2 ^ 3980 ≤ n := Nat.le_of_not_lt h3980
      by_cases h4096 : n < 2 ^ 4096
      · have hℓ : 22500 ≤ clyLogSqOutputLength n :=
          le_22500_sq_div_log (log_band_of_nonvacuous (Or.inl ⟨h3980le, h4096⟩))
        exact (not_lt_of_ge (three_mul_exp_neg_lt_one_of_ge hℓ).le hgt).elim
      · have h4096le : 2 ^ 4096 ≤ n := Nat.le_of_not_lt h4096
        by_cases h4157 : n < 2 ^ 4157
        · exact Or.inr ⟨h4096le, h4157⟩
        · have hℓ : 22500 ≤ clyLogSqOutputLength n :=
            le_22500_sq_div_log (log_band_of_nonvacuous (Or.inr (Nat.le_of_not_lt h4157)))
          exact (not_lt_of_ge (three_mul_exp_neg_lt_one_of_ge hℓ).le hgt).elim
  · intro hband
    have hL := log_band_of_vacuous hn hband
    exact one_lt_three_mul_exp_neg_of_le (sq_div_log_le_22499 hL.1 hL.2)

/-- For `n ≥ 2 ^ 128`, the same bound is strictly less than `1` exactly on
`2 ^ 3980 ≤ n < 2 ^ 4096` and on `2 ^ 4157 ≤ n`. -/
theorem clyCollisionFactor_lt_one_iff {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) < 1 ↔
      2 ^ 3980 ≤ n ∧ n < 2 ^ 4096 ∨ 2 ^ 4157 ≤ n := by
  constructor
  · intro hlt
    by_cases h3980 : n < 2 ^ 3980
    · have hgt := one_lt_three_mul_exp_neg_of_le
        (sq_div_log_le_22499 (log_band_of_vacuous hn (Or.inl h3980)).1
          (log_band_of_vacuous hn (Or.inl h3980)).2)
      exact (not_lt_of_ge hgt.le hlt).elim
    · have h3980le : 2 ^ 3980 ≤ n := Nat.le_of_not_lt h3980
      by_cases h4096 : n < 2 ^ 4096
      · exact Or.inl ⟨h3980le, h4096⟩
      · have h4096le : 2 ^ 4096 ≤ n := Nat.le_of_not_lt h4096
        by_cases h4157 : n < 2 ^ 4157
        · have hgt := one_lt_three_mul_exp_neg_of_le
            (sq_div_log_le_22499 (log_band_of_vacuous hn (Or.inr ⟨h4096le, h4157⟩)).1
              (log_band_of_vacuous hn (Or.inr ⟨h4096le, h4157⟩)).2)
          exact (not_lt_of_ge hgt.le hlt).elim
        · exact Or.inr (Nat.le_of_not_lt h4157)
  · intro hband
    exact three_mul_exp_neg_lt_one_of_ge (le_22500_sq_div_log (log_band_of_nonvacuous hband))

/-- For every `n ≥ 2 ^ 4157` the log-squared collision bound is strictly less than `1`.
`clyCollisionFactor_lt_one_iff` also places it below `1` on `2 ^ 3980 ≤ n < 2 ^ 4096` and above
`1` on `2 ^ 128 ≤ n < 2 ^ 3980` and on `2 ^ 4096 ≤ n < 2 ^ 4157`, so `2 ^ 4157` is the least
length from which the bound stays below `1`. -/
theorem clyCollisionFactor_lt_one {n : ℕ} (hn : 2 ^ 4157 ≤ n) :
    3 * exp (-(clyLogSqOutputLength n : ℝ) / 20480) < 1 := by
  have hn128 : 2 ^ 128 ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : (128 : ℕ) ≤ 4157)).trans hn
  exact (clyCollisionFactor_lt_one_iff hn128).mpr (Or.inr hn)

end CollisionFactor

section ExpanderWalkHash

open Classical in
private theorem dens_mask_parityOn_le_of_smallBias {n w : ℕ}
    (g : BitString (2 * w) → BitString n)
    (hg : IsSmallBias ((n - 1 : ℕ) / 2 ^ w : ℝ) ((PMF.uniformOfFintype _).map g))
    (hw : 10 * n ≤ 2 ^ w) (e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString (2 * w))
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    (Finset.dens (Finset.univ.filter fun v : ZMod (2 ^ w) × ZMod (2 ^ w) =>
      parityOn S (g (e v)) = false) : ℝ) ≤ 3 / 5 := by
  let B := Finset.univ.filter fun v : ZMod (2 ^ w) × ZMod (2 ^ w) =>
    parityOn S (g (e v)) = false
  have hbias := (abs_le.mp (hg S hS)).2
  rw [bias_uniformOfFintype_map, Fintype.expect_equiv e.symm
    (fun s => chi ℝ S (g s)) (fun v => chi ℝ S (g (e v))) (fun s => by simp)] at hbias
  have hchi_eq : ∀ v : ZMod (2 ^ w) × ZMod (2 ^ w),
      chi ℝ S (g (e v)) = 2 * (if v ∈ B then (1 : ℝ) else 0) - 1 := by
    intro v
    rw [chi_eq_signVal_parityOn]
    cases hpar : parityOn S (g (e v)) <;> simp [B, hpar]
    norm_num
  have hexp : Finset.univ.expect (fun v : ZMod (2 ^ w) × ZMod (2 ^ w) =>
      chi ℝ S (g (e v))) = 2 * (Finset.dens B : ℝ) - 1 := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod (2 ^ w) × ZMod (2 ^ w)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    simp_rw [hchi_eq]
    rw [Finset.expect, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
    rw [NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
    simp only [div_eq_inv_mul]
    rw [mul_sub, inv_mul_cancel₀ hcard_pos.ne']
    ring
  have h10 : ((n - 1 : ℕ) / 2 ^ w : ℝ) ≤ 1 / 10 := by
    have hpow : (0 : ℝ) < 2 ^ w := by positivity
    rw [div_le_iff₀ hpow]
    have hle : ((n - 1 : ℕ) : ℝ) * 10 ≤ (2 ^ w : ℝ) := by
      have : (n - 1) * 10 ≤ 2 ^ w := by omega
      exact_mod_cast this
    linarith
  change (Finset.dens B : ℝ) ≤ 3 / 5
  rw [hexp] at hbias
  linarith

open Classical in
private theorem expanderWalk_coll_iff {n w ℓ : ℕ} [NeZero (2 ^ w)] (hℓ : 1 ≤ ℓ)
    (g : BitString (2 * w) → BitString n)
    (e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString (2 * w))
    (circOfSeed : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))) → Circuit (fullSignature 2 Bool) n ℓ)
    (hcirc : ∀ p, (circOfSeed p).Computes fullInterpretation
      (fun x j => parityOn (Finset.univ.filter fun i =>
        g (e ((shearTranslation (2 ^ w)).lazy.walkAt p j.val)) i = true) x))
    {x y : BitString n} (p : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)))) :
    ((circOfSeed p).eval fullInterpretation x = (circOfSeed p).eval fullInterpretation y) ↔
    (∀ i ≤ ℓ - 1, (shearTranslation (2 ^ w)).lazy.walkAt p i ∈
      Finset.univ.filter fun v =>
        parityOn (Finset.univ.filter fun k => (x + y) k = true) (g (e v)) = false) := by
  let S : Finset (Fin n) := Finset.univ.filter fun k => (x + y) k = true
  let G := (shearTranslation (2 ^ w)).lazy
  rw [hcirc p x, hcirc p y, funext_iff]
  dsimp only
  constructor
  · intro h i hi
    have hpar_z : parityOn {k | g (e (G.walkAt p i)) k = true} (x + y) = false := by
      rw [parityOn_add, h ⟨i, by omega⟩, Bool.xor_self]
    have hswap : parityOn S (g (e (G.walkAt p i))) =
        parityOn {k | g (e (G.walkAt p i)) k = true} (x + y) := by
      rw [← dotProduct_eq_parityOn, dotProduct_comm, dotProduct_eq_parityOn]
    exact mem_filter.mpr ⟨mem_univ _, hswap.trans hpar_z⟩
  · intro h j
    have hv := mem_filter.mp (h j.val (by omega))
    have hswap : parityOn {k | g (e (G.walkAt p j.val)) k = true} (x + y) =
        parityOn S (g (e (G.walkAt p j.val))) := by
      rw [← dotProduct_eq_parityOn, dotProduct_comm, dotProduct_eq_parityOn]
    have hpar_z := hswap.trans hv.2
    rw [parityOn_add] at hpar_z
    cases h1 : parityOn {k | g (e (G.walkAt p j.val)) k = true} x <;>
      cases h2 : parityOn {k | g (e (G.walkAt p j.val)) k = true} y <;> simp_all

open Classical in
private theorem expanderWalk_coll_div_le {n w ℓ : ℕ} [NeZero (2 ^ w)] (hℓ : 1 ≤ ℓ)
    (hw : 10 * n ≤ 2 ^ w) (g : BitString (2 * w) → BitString n)
    (hg : IsSmallBias ((n - 1 : ℕ) / 2 ^ w : ℝ) ((PMF.uniformOfFintype _).map g))
    (e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString (2 * w))
    (rows : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))) → Fin ℓ → Finset (Fin n))
    (hrows : rows = fun p j => Finset.univ.filter fun i =>
      g (e ((shearTranslation (2 ^ w)).lazy.walkAt p j.val)) i = true)
    (circOfSeed : (ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool))) → Circuit (fullSignature 2 Bool) n ℓ)
    (hcirc : ∀ p, (circOfSeed p).Computes fullInterpretation (fun x j => parityOn (rows p j) x))
    {x y : BitString n} (hxy : x ≠ y) :
    ((Finset.univ.filter fun p =>
        (circOfSeed p).eval fullInterpretation x =
          (circOfSeed p).eval fullInterpretation y).card : ℝ) /
      (Fintype.card ((ZMod (2 ^ w) × ZMod (2 ^ w)) ×
        (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)))) : ℝ) ≤
      (1 - (1 : ℝ) / 20480) ^ ℓ := by
  subst hrows
  let G := (shearTranslation (2 ^ w)).lazy
  let B : Finset (ZMod (2 ^ w) × ZMod (2 ^ w)) :=
    Finset.univ.filter fun v =>
      parityOn (Finset.univ.filter fun i => (x + y) i = true) (g (e v)) = false
  have hB : (Finset.dens B : ℝ) ≤ 3 / 5 :=
    dens_mask_parityOn_le_of_smallBias g hg hw e (xorSupport_nonempty hxy)
  have hwalk := G.dens_filter_forall_walkAt_mem_le_pow (B := fun _ => B) (μ := 3 / 5)
    (fun _ => hB) (by norm_num) (ℓ - 1)
  have hspec := spectralExpansion_lazy_shearTranslation_le (2 ^ w)
  have hstep : (3 : ℝ) / 5 + G.spectralExpansion * (1 - 3 / 5) ≤ 1 - 1 / 20480 := by linarith
  have hpow_le : ((3 : ℝ) / 5 + G.spectralExpansion * (1 - 3 / 5)) ^ ((ℓ - 1) + 1) ≤
      (1 - (1 : ℝ) / 20480) ^ ℓ := by
    rw [show (ℓ - 1) + 1 = ℓ by omega]
    exact pow_le_pow_left₀ (by have := G.spectralExpansion_nonneg; positivity) hstep ℓ
  have hfilt : (Finset.univ.filter fun p =>
        (circOfSeed p).eval fullInterpretation x =
          (circOfSeed p).eval fullInterpretation y) =
      Finset.univ.filter fun p => ∀ i ≤ ℓ - 1, G.walkAt p i ∈ B := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    exact expanderWalk_coll_iff hℓ g e circOfSeed hcirc p
  rw [show ((Finset.univ.filter fun p => _).card : ℝ) / _ =
      (Finset.dens (Finset.univ.filter fun p => ∀ i ≤ ℓ - 1, G.walkAt p i ∈ B) : ℝ) by
    rw [hfilt, Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]]
  exact hwalk.trans hpow_le

open Classical in
/-- CLY22 Construction 4 & Lemma 3.5: expander-walk linear almost-universal hash family of `B₂`
circuit size at most `n * ℓ + 1` and collision probability at most `(1 - 1 / 20480) ^ ℓ`. -/
theorem exists_expanderWalkHashB2 (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Nonempty (AlmostUniversalHashB2 n ℓ (n * ℓ + 1)
      ⟨(1 - (1 : ℝ) / 20480) ^ ℓ, pow_nonneg (by norm_num) ℓ⟩) := by
  let w : ℕ := Nat.log 2 (10 * n) + 1
  have hw_ne : w ≠ 0 := Nat.succ_ne_zero _
  have hw_lt : 10 * n < 2 ^ w := Nat.lt_pow_succ_log_self (by omega) (10 * n)
  have _inst : NeZero (2 ^ w) := ⟨pow_ne_zero w (by decide)⟩
  obtain ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map n hw_ne
  let e : ZMod (2 ^ w) × ZMod (2 ^ w) ≃ BitString (2 * w) :=
    Fintype.equivOfCardEq (by
      simp [Fintype.card_prod, ZMod.card, Fintype.card_bool, two_mul, pow_add])
  let G := (shearTranslation (2 ^ w)).lazy
  let Seed := (ZMod (2 ^ w) × ZMod (2 ^ w)) × (Fin (ℓ - 1) → ((Fin 4 × Bool) ⊕ (Fin 4 × Bool)))
  let rows : Seed → Fin ℓ → Finset (Fin n) := fun p j =>
    Finset.univ.filter fun i => g (e (G.walkAt p j.val)) i = true
  let circOfSeed : Seed → Circuit (fullSignature 2 Bool) n ℓ := fun p =>
    Classical.choose (exists_b2Circuit_multiParity_le_mul_add_one (rows p))
  have hcirc_spec : ∀ p,
      (circOfSeed p).Computes fullInterpretation (fun x j => parityOn (rows p j) x) ∧
        (circOfSeed p).size ≤ n * ℓ + 1 :=
    fun p => Classical.choose_spec (exists_b2Circuit_multiParity_le_mul_add_one (rows p))
  refine ⟨{
    seed := Seed
    circuit := circOfSeed
    size_le := fun p => (hcirc_spec p).2
    universal := IsUniversalHash.of_card_div_le fun x y hxy =>
      expanderWalk_coll_div_le hℓ hw_lt.le g hg e rows rfl
        circOfSeed (fun p => (hcirc_spec p).1) hxy }⟩

end ExpanderWalkHash

section ComposedSharpHash

/-- Non-asymptotic composition of `exists_moderateHashB2` and `exists_expanderWalkHashB2`
(CLY22 Theorem 3.9). -/
theorem exists_sharpAlmostUniversalHashB2_of_params {n m b d g r ℓ : ℕ}
    (hn : 1 ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n)
    (hg : 3 ≤ g) (hEdm : n ≤ d * m / 2)
    (hball : (2 * d + 1) ^ (g - 2) ≤ m / 2) (hℓ : 1 ≤ ℓ) :
    Nonempty (AlmostUniversalHashB2 n ℓ (2 * n + ((m + b) * ℓ + 1))
      ⟨1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
        Real.exp (-(b * r : ℝ) / (2 * n)) + (1 - (1 : ℝ) / 20480) ^ ℓ,
        add_nonneg (add_nonneg (by positivity) (by positivity)) (pow_nonneg (by norm_num) ℓ)⟩) := by
  obtain ⟨H₁⟩ := exists_moderateHashB2 hn hb hbn hg hEdm hball (r := r)
  obtain ⟨H₂⟩ := exists_expanderWalkHashB2 (m + b) ℓ hℓ
  exact ⟨(H₂.comp H₁).weaken le_rfl (le_of_eq (NNReal.eq rfl))⟩

private theorem seven_mul_add_fifteen_le_two_pow :
    ∀ k : ℕ, 7 ≤ k → 7 * k + 15 ≤ 2 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases hk7 : k + 1 = 7
    · rw [hk7]; norm_num
    · have ih := seven_mul_add_fifteen_le_two_pow k (by omega)
      have hlt : k < 2 ^ k := Nat.lt_pow_self (a := 2) (by decide)
      have h2k : 7 ≤ 2 ^ k := by omega
      rw [pow_succ']
      omega

private theorem log_params_le {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    128 ≤ L ∧ 7 ≤ LL ∧ 7 * LL + 15 ≤ L ∧ 2 ^ L ≤ n ∧ L < 2 ^ (LL + 1) := by
  intro L LL
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have h2LL : 2 ^ LL ≤ L := by nat_log
  exact ⟨hL, hLL, (seven_mul_add_fifteen_le_two_pow LL hLL).trans h2LL, by nat_log, by nat_log⟩

private theorem four_mul_log_pow_four_le {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    4 * (Nat.log 2 n) ^ 4 ≤ n := by
  obtain ⟨_, _, hlin, h2L, hLlt⟩ := log_params_le hn
  nat_log

private theorem sharp_r_le_half {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))) :
    2 * ℓ * (Nat.log 2 n) ^ 2 ≤ n / 2 := by
  set L := Nat.log 2 n
  set LL := Nat.log 2 L
  change ℓ ≤ L ^ 2 / (64 * LL) at hℓ_ub
  obtain ⟨hL, hLL, _, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL
  have hℓ_mul : ℓ * (64 * LL) ≤ L ^ 2 := by
    calc
      ℓ * (64 * LL) ≤ (L ^ 2 / (64 * LL)) * (64 * LL) := Nat.mul_le_mul_right _ hℓ_ub
      _ ≤ L ^ 2 := Nat.div_mul_le_self _ _
  have hℓ_le : ℓ ≤ L ^ 2 := by
    have h64 : 1 ≤ 64 * LL := by omega
    calc
      ℓ = ℓ * 1 := (mul_one _).symm
      _ ≤ ℓ * (64 * LL) := Nat.mul_le_mul_left _ h64
      _ ≤ L ^ 2 := hℓ_mul
  have h4r : 2 * (2 * ℓ * L ^ 2) ≤ n := by
    have hL4 := four_mul_log_pow_four_le hn
    calc
      2 * (2 * ℓ * L ^ 2) = 4 * ℓ * L ^ 2 := by ring
      _ ≤ 4 * L ^ 2 * L ^ 2 := by gcongr
      _ = 4 * L ^ 4 := by ring
      _ ≤ n := hL4
  omega

private theorem sharp_ball_bound {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    (2 * (2 * L ^ 2 + 2) + 1) ^ (L / (8 * LL) + 3 - 2) ≤ (n / L ^ 2) / 2 := by
  intro L LL
  obtain ⟨hL, hLL, hlin, h2L, hLlt⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 7 * LL + 15 ≤ L at hlin
  change 2 ^ L ≤ n at h2L; change L < 2 ^ (LL + 1) at hLlt
  have hbase : 2 * (2 * L ^ 2 + 2) + 1 ≤ 2 ^ (2 * LL + 5) := by
    have h8 : 2 * (2 * L ^ 2 + 2) + 1 ≤ 8 * L ^ 2 := by nlinarith
    nat_log
  have hexp : (2 * LL + 5) * (L / (8 * LL) + 1) + (2 * LL + 3) ≤ L := by
    have h1 : 2 * LL + 5 ≤ 3 * LL := by omega
    have hmul : (2 * LL + 5) * (L / (8 * LL)) ≤ (3 * LL) * (L / (8 * LL)) :=
      Nat.mul_le_mul_right _ h1
    have hdiv : 8 * ((3 * LL) * (L / (8 * LL))) ≤ 3 * L := by
      calc
        8 * ((3 * LL) * (L / (8 * LL))) = 3 * (8 * LL * (L / (8 * LL))) := by ring
        _ ≤ 3 * L := Nat.mul_le_mul_left 3 (Nat.mul_div_le L (8 * LL))
    have h38 : (2 * LL + 5) * (L / (8 * LL)) ≤ 3 * L / 8 :=
      hmul.trans ((Nat.le_div_iff_mul_le (by decide)).mpr (by linarith))
    have hmul_add : (2 * LL + 5) * (L / (8 * LL) + 1) =
        (2 * LL + 5) * (L / (8 * LL)) + (2 * LL + 5) := by ring
    have hdiv38 : 8 * (3 * L / 8) ≤ 3 * L := Nat.mul_div_le (3 * L) 8
    omega
  have hm_pow : 2 ^ (L - (2 * LL + 3)) ≤ (n / L ^ 2) / 2 := by
    have hL2_pos : 0 < L ^ 2 * 2 := by nlinarith
    rw [Nat.div_div_eq_div_mul]
    nat_log
  have hpow_g : (2 * (2 * L ^ 2 + 2) + 1) ^ (L / (8 * LL) + 3 - 2) ≤
      2 ^ (L - (2 * LL + 3)) := by
    rw [show L / (8 * LL) + 3 - 2 = L / (8 * LL) + 1 from rfl]
    nat_log
  exact hpow_g.trans hm_pow

private theorem sharp_alpha_ell_bounds {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let α := (L / (8 * LL) + 3 - 1) / 2
    1 ≤ α ∧ α ≤ L ∧ ℓ ≤ (L / 2) * α := by
  intro L LL α
  obtain ⟨hL, hLL, _, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change ℓ ≤ L ^ 2 / (64 * LL) at hℓ_ub
  set q := L / (8 * LL)
  have hα_def : α = (q + 2) / 2 := rfl
  have hα_pos : 1 ≤ α := by
    rw [hα_def, Nat.le_div_iff_mul_le (by decide)]
    exact Nat.le_add_left 2 q
  have hα_le_L : α ≤ L := by
    have hq : q ≤ L := Nat.div_le_self L (8 * LL)
    rw [hα_def]; omega
  have hα_div : L ≤ 16 * LL * α := by
    have hdiv := Nat.lt_div_mul_add (a := L) (b := 8 * LL) (by omega)
    change L < q * (8 * LL) + 8 * LL at hdiv
    have hα_ge : q + 1 ≤ 2 * α := by rw [hα_def]; omega
    nlinarith
  have hℓ_exp : ℓ ≤ (L / 2) * α := by
    have hℓ_mul : ℓ * (64 * LL) ≤ L ^ 2 :=
      (Nat.mul_le_mul_right _ hℓ_ub).trans (Nat.div_mul_le_self _ _)
    have hLhalf : L - 1 ≤ 2 * (L / 2) := by omega
    have hL1 : L - 1 + 1 = L := by omega
    have hhalf : ℓ * (32 * LL) ≤ L ^ 2 / 2 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith [hℓ_mul])
    have hdiv2 : L ^ 2 / 2 ≤ (L - 1) * L := Nat.div_le_of_le_mul (by nlinarith)
    have hLhalf2 : (L - 1) * L ≤ 2 * (L / 2) * (16 * LL * α) := Nat.mul_le_mul hLhalf hα_div
    have h32 : ℓ * (32 * LL) ≤ (L / 2) * α * (32 * LL) := by linarith [hhalf, hdiv2, hLhalf2]
    exact Nat.le_of_mul_le_mul_right h32 (by omega)
  exact ⟨hα_pos, hα_le_L, hℓ_exp⟩

private theorem real_exp_div_le_two_pow (ℓ : ℕ) : Real.exp ((ℓ : ℝ) / 20480) ≤ (2 : ℝ) ^ ℓ := by
  have hexp1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc
    Real.exp ((ℓ : ℝ) / 20480) ≤ Real.exp ((ℓ : ℝ) / 2) := by
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ ℓ := by positivity
      linarith
    _ = (Real.exp (1 / 2 : ℝ)) ^ ℓ := by rw [← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 ℓ

private theorem sharp_error_term1_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let g := L / (8 * LL) + 3
    let r := 2 * ℓ * L ^ 2
    1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL g r
  obtain ⟨hL, hLL, hlin, h2L, hLlt⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 7 * LL + 15 ≤ L at hlin
  change 2 ^ L ≤ n at h2L; change L < 2 ^ (LL + 1) at hLlt
  let α := (g - 1) / 2
  obtain ⟨hα_pos, hα_le_L, hℓ_exp⟩ := sharp_alpha_ell_bounds hn hℓ_ub
  have hrn : r ≤ n / 2 := sharp_r_le_half hn hℓ_ub
  have hnr : 2 ^ (L - 1) ≤ n - r + α := by
    have h2L1 : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ']; congr 1; omega
    omega
  have ha_div : (2 : ℝ) ^ (L / 2) ≤ ((n - r + α : ℕ) : ℝ) / α := by
    have hpow_nat : 2 ^ (L / 2) * α ≤ n - r + α := by nat_log
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < α)]
    exact_mod_cast hpow_nat
  have hpow_choose : (2 : ℝ) ^ ℓ ≤ ((n - r + α).choose α : ℝ) := by
    calc
      (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ((L / 2) * α) := pow_le_pow_right₀ (by norm_num) hℓ_exp
      _ = ((2 : ℝ) ^ (L / 2)) ^ α := by rw [pow_mul]
      _ ≤ (((n - r + α : ℕ) : ℝ) / α) ^ α := pow_le_pow_left₀ (by positivity) ha_div α
      _ ≤ ((n - r + α).choose α : ℝ) := Cslib.div_pow_le_choose (Nat.le_add_left _ _)
  rw [show (-(ℓ : ℝ) / 20480) = -((ℓ : ℝ) / 20480) by ring, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) ((real_exp_div_le_two_pow ℓ).trans hpow_choose)

private theorem sharp_error_terms_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ_ub : ℓ ≤ (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let m := n / L ^ 2
    let g := L / (8 * LL) + 3
    let r := 2 * ℓ * L ^ 2
    1 / (((n - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) +
      Real.exp (-(m * r : ℝ) / (2 * n)) + (1 - (1 : ℝ) / 20480) ^ ℓ ≤
      3 * Real.exp (-(ℓ : ℝ) / 20480) := by
  intro L LL m g r
  obtain ⟨hL, hLL, _, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL
  have hL4 := four_mul_log_pow_four_le hn
  have hm_ge : L ^ 2 ≤ m := by
    rw [show m = n / L ^ 2 from rfl, Nat.le_div_iff_mul_le (by nlinarith)]
    have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have ht3 : (1 - (1 : ℝ) / 20480) ^ ℓ ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
    have h1 : (1 - (1 : ℝ) / 20480) ^ ℓ ≤ (Real.exp (-(1 : ℝ) / 20480)) ^ ℓ :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 : ℝ) / 20480)]) ℓ
    rwa [← Real.exp_natCast_mul, show (ℓ : ℝ) * (-1 / 20480) = -(ℓ : ℝ) / 20480 by ring] at h1
  have ht2 : Real.exp (-(m * r : ℝ) / (2 * n)) ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
    apply Real.exp_le_exp.mpr
    have hm_lower : n ≤ 2 * (m * L ^ 2) := by
      have hdiv_mod := Nat.div_add_mod n (L ^ 2)
      have hrem : n % L ^ 2 < L ^ 2 := Nat.mod_lt n (by nlinarith)
      change L ^ 2 * m + n % L ^ 2 = n at hdiv_mod
      nlinarith
    have hmr_n : ℓ * n ≤ 2 * (m * r) := by
      calc
        ℓ * n ≤ ℓ * (2 * (m * L ^ 2)) := Nat.mul_le_mul_left ℓ hm_lower
        _ = m * r := by dsimp only [r]; ring
        _ ≤ 2 * (m * r) := by omega
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    cast_nlinarith [hmr_n, show (0 : ℝ) < n by positivity]
  have ht1 := sharp_error_term1_le hn hℓ_ub
  linarith

open Classical in
/-- **CLY22 Theorem 3.9 (explicit `2n + o(n)` almost-universal `B₂` hash family):**
for every `n ≥ 2 ^ 128` and output length `1 ≤ ℓ ≤ L ^ 2 / (64 * LL)` (where `L = Nat.log 2 n`
and `LL = Nat.log 2 L`), there exists an unconditional `AlmostUniversalHashB2` family of `B₂`
circuit size `2 * n + 2 * (n / L ^ 2) * ℓ + 1` and collision probability
`3 * Real.exp (-ℓ / 20480)`. -/
theorem exists_sharpAlmostUniversalHashB2 {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ (Nat.log 2 n) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n))) :
    Nonempty (AlmostUniversalHashB2 n ℓ (2 * n + 2 * (n / (Nat.log 2 n) ^ 2) * ℓ + 1)
      ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) := by
  let L := Nat.log 2 n
  let LL := Nat.log 2 L
  obtain ⟨hL, hLL, hlin, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 7 * LL + 15 ≤ L at hlin
  let m := n / L ^ 2
  let b := n / L ^ 2
  let d := 2 * L ^ 2 + 2
  let g := L / (8 * LL) + 3
  let r := 2 * ℓ * L ^ 2
  have hL4 := four_mul_log_pow_four_le hn
  have hm_ge : L ^ 2 ≤ m := by
    rw [show m = n / L ^ 2 from rfl, Nat.le_div_iff_mul_le (by nlinarith)]
    have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hbn : b ≤ n := Nat.div_le_self n (L ^ 2)
  have hEdm : n ≤ d * m / 2 := by
    have hrem : n % L ^ 2 < L ^ 2 := Nat.mod_lt n (by nlinarith)
    have hdiv := Nat.div_add_mod n (L ^ 2)
    change L ^ 2 * m + n % L ^ 2 = n at hdiv
    have hdm : d * m = 2 * L ^ 2 * m + 2 * m := by dsimp only [d]; ring
    have h2n : 2 * n ≤ d * m := by nlinarith
    omega
  have hg3 : 3 ≤ g := Nat.le_add_left 3 (L / (8 * LL))
  obtain ⟨H⟩ := exists_sharpAlmostUniversalHashB2_of_params
    (by omega) (by nlinarith) hbn hg3 hEdm (sharp_ball_bound hn) hℓ (r := r)
  have hsize_eq : 2 * n + ((m + b) * ℓ + 1) = 2 * n + 2 * (n / L ^ 2) * ℓ + 1 := by
    dsimp only [m, b]; ring
  exact ⟨H.weaken hsize_eq.le (NNReal.coe_le_coe.mp (sharp_error_terms_le hn hℓ_ub))⟩

/-- **CLY22 Theorem 1.1 instantiation at `ℓ = L ^ 2 / (64 * LL)`:**
unconditional linear `AlmostUniversalHashB2` family of `B₂` circuit size at most
`2 * n + n / (32 * LL) + 1` and super-polynomially small collision probability
`3 * Real.exp (-ℓ / 20480)`. Note that at the minimum input length `n = 2 ^ 128` (`ℓ = 36`) the
bound is `> 1`; it drops strictly below `1` once `20480 * 2 ≤ ℓ` (in particular for all
`n ≥ 2 ^ 8192`, where `3 * Real.exp (-ℓ / 20480) < 3 / 8 < 1`). -/
theorem exists_sharpAlmostUniversalHashB2_logSq {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (64 * LL)
    Nonempty (AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
      ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) := by
  intro L LL ℓ
  obtain ⟨hL, hLL, hlin, _, _⟩ := log_params_le hn
  change 128 ≤ L at hL; change 7 ≤ LL at hLL; change 7 * LL + 15 ≤ L at hlin
  have hℓ_pos : 1 ≤ ℓ := by
    dsimp only [ℓ]
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  obtain ⟨H⟩ := exists_sharpAlmostUniversalHashB2 hn128 hℓ_pos le_rfl
  have hsize : 2 * n + 2 * (n / L ^ 2) * ℓ + 1 ≤ 2 * n + n / (32 * LL) + 1 := by
    have hq1 : (n / L ^ 2) * L ^ 2 ≤ n := Nat.div_mul_le_self n (L ^ 2)
    have hq2 : ℓ * (64 * LL) ≤ L ^ 2 := Nat.div_mul_le_self (L ^ 2) (64 * LL)
    have hprod : 2 * (n / L ^ 2) * ℓ * (32 * LL) ≤ n := by
      calc
        2 * (n / L ^ 2) * ℓ * (32 * LL) = (n / L ^ 2) * (ℓ * (64 * LL)) := by ring
        _ ≤ (n / L ^ 2) * L ^ 2 := Nat.mul_le_mul_left _ hq2
        _ ≤ n := hq1
    have hdiv : 2 * (n / L ^ 2) * ℓ ≤ n / (32 * LL) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 32 * LL)).mpr hprod
    exact Nat.add_le_add (Nat.add_le_add_left hdiv _) le_rfl
  exact ⟨H.weaken hsize le_rfl⟩

end ComposedSharpHash

section UnconditionalMagnification

/-- **Unconditional CLY22 Theorem 4.1 contrapositive core at `2n + n / (32 * log log n) + 1`:**
if a `S`-sparse function `f : BitString n → Bool` (`n ≥ 2 ^ 128`) has no `ProbabilisticB2Circuit`
of size `2 * n + n / (32 * LL) + 1 + sizeD` with one-sided error `≤ S * (3 * exp (-ℓ / 20480))`,
then some `ℓ`-bit hashed image of `f` requires De Morgan circuits of size strictly greater than
`sizeD`. Callers applying this theorem must ensure the error bound `S * (3 * exp (-ℓ / 20480))` is
strictly less than `1` (otherwise a constant-`true` circuit makes `hHard` vacuous); see
`sharpHash_two_pow_mul_error_lt_one` and `gapMCSP_sharp_magnification_of_subquadratic`. -/
theorem exists_hard_hashedImage_of_hard_probabilisticB2_sharp {n sizeD S : ℕ} (hn : 2 ^ 128 ≤ n)
    {f : BitString n → Bool} (hSparse : (acceptingTables f).card ≤ S)
    (hHard :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      let ℓ : ℕ := L ^ 2 / (64 * LL)
      ∀ P : ProbabilisticB2Circuit n (2 * n + n / (32 * LL) + 1 + sizeD),
        ¬ ComputesWithOneSidedError P f ((S : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)))) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (64 * LL)
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
      sizeD < complexity Boolean.interpretation (single (hashedImage f H v)) := by
  intro L LL ℓ
  obtain ⟨H⟩ := exists_sharpAlmostUniversalHashB2_logSq hn
  obtain ⟨v, hv⟩ := exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H hSparse hHard
  exact ⟨H, v, hv⟩

/-- **Unconditional CLY22 Theorem 4.5 explicit-obstruction bootstrapping:**
any `IsB2Obstruction (2 * n + n / (32 * LL) + 1 + sizeD) S target` (`n ≥ 2 ^ 128`) with
`|S| * (|S| - 1) * (3 * exp (-ℓ / 20480)) < 1` forces an `ℓ`-bit hashed obstruction target of
`B₂` and De Morgan circuit complexity strictly greater than `sizeD`. -/
theorem exists_hard_hashedObstruction_of_isB2Obstruction_sharp {n sizeD : ℕ} (hn : 2 ^ 128 ≤ n)
    {S : Finset (BitString n)} {target : BitString n → Bool}
    (hObs :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      IsB2Obstruction (2 * n + n / (32 * LL) + 1 + sizeD) S target)
    (hEps :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      let ℓ : ℕ := L ^ 2 / (64 * LL)
      ((S.card * (S.card - 1) : ℕ) : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (64 * LL)
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
      sizeD < complexity (fullInterpretation (k := 2))
        (single (hashedObstructionTarget S target H v)) ∧
      sizeD < complexity Boolean.interpretation
        (single (hashedObstructionTarget S target H v)) := by
  intro L LL ℓ
  obtain ⟨H⟩ := exists_sharpAlmostUniversalHashB2_logSq hn
  obtain ⟨v, hB2, hDM⟩ := exists_seed_hashedObstruction_hard H hObs hEps
  exact ⟨H, v, hB2, hDM⟩

/-- Sufficient arithmetic condition for the CLY22 sharp-hash union bound
`2 ^ B * (3 * Real.exp (-ℓ / 20480))` to be strictly less than `1`: whenever
`20480 * (B + 2) ≤ ℓ`, `2 ^ B * 3 < 2 ^ (B + 2) ≤ exp (B + 2) ≤ exp (ℓ / 20480)`. -/
theorem sharpHash_two_pow_mul_error_lt_one {B ℓ : ℕ} (h : 20480 * (B + 2) ≤ ℓ) :
    ((2 ^ B : ℕ) : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ (B + 2) ≤ Real.exp ((B + 2 : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (B + 2)
        ≤ (Real.exp 1) ^ (B + 2) := pow_le_pow_left₀ (by norm_num) h2e (B + 2)
      _ = Real.exp ((B + 2 : ℕ) : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  have h3lt : ((2 ^ B : ℕ) : ℝ) * 3 < (2 : ℝ) ^ (B + 2) := by
    push_cast
    rw [pow_add]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    linarith
  have hexp_le : Real.exp ((B + 2 : ℕ) : ℝ) ≤ Real.exp ((ℓ : ℝ) / 20480) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 20480)]
    have hmul : (B + 2) * 20480 ≤ ℓ := by linarith
    exact_mod_cast hmul
  have hlt : ((2 ^ B : ℕ) : ℝ) * 3 < Real.exp ((ℓ : ℝ) / 20480) :=
    h3lt.trans_le (hpow.trans hexp_le)
  have hrew : ((2 ^ B : ℕ) : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)) =
      (((2 ^ B : ℕ) : ℝ) * 3) / Real.exp ((ℓ : ℝ) / 20480) := by
    rw [neg_div, Real.exp_neg]
    ring
  rw [hrew, div_lt_one (Real.exp_pos _)]
  exact hlt

private theorem pow23_mul_sq_le_two_pow_sub_one :
    ∀ k : ℕ, 17 ≤ k → 2 ^ 23 * k ^ 2 ≤ 2 ^ (2 * k - 1)
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases hk17 : k + 1 = 17
    · rw [hk17]
      norm_num
    · have ih := pow23_mul_sq_le_two_pow_sub_one k (by omega)
      have hpow : 2 ^ (2 * (k + 1) - 1) = 4 * 2 ^ (2 * k - 1) := by
        rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]
        ring
      rw [hpow]
      nlinarith

/-- In the sub-quadratic regime `2 ^ 17 ≤ m` and `s₂ m ≤ m ^ 2 / (2 ^ 24 * (Nat.log 2 m) ^ 2)`,
the `GapMCSP` one-sided error threshold
`2 ^ computableFunctionsLogBound m (s₂ m) * (3 * Real.exp (-ℓ / 20480))` at
`ℓ = m ^ 2 / (64 * Nat.log 2 m)` is strictly less than `1`. -/
theorem gapMCSP_sharp_error_lt_one_of_subquadratic {s₂ : ℕ → ℕ} {m : ℕ}
    (hm : 2 ^ 17 ≤ m) (hs : s₂ m ≤ m ^ 2 / (2 ^ 24 * (Nat.log 2 m) ^ 2)) :
    let LL : ℕ := Nat.log 2 m
    let ℓ : ℕ := m ^ 2 / (64 * LL)
    ((2 ^ computableFunctionsLogBound m (s₂ m) : ℕ) : ℝ) *
      (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1 := by
  intro LL ℓ
  apply sharpHash_two_pow_mul_error_lt_one
  have hLL : 17 ≤ LL := by nat_log
  have h2LL : 2 ^ LL ≤ m := by nat_log
  have hmlt : m < 2 ^ (LL + 1) := by nat_log
  have hs_mul : s₂ m * (2 ^ 24 * LL ^ 2) ≤ m ^ 2 :=
    (Nat.mul_le_mul_right _ hs).trans (Nat.div_mul_le_self _ _)
  have hs_le_div : 4 * s₂ m ≤ m ^ 2 := by nlinarith [show 4 ≤ 2 ^ 24 * LL ^ 2 by nlinarith]
  have hsum_le : m + s₂ m + 1 ≤ m ^ 2 := by nlinarith
  have hmsq_le : m ^ 2 ≤ 2 ^ (2 * LL + 2) := by
    calc m ^ 2
        ≤ (2 ^ (LL + 1)) ^ 2 := Nat.pow_le_pow_left hmlt.le 2
      _ = 2 ^ (2 * LL + 2) := by rw [← pow_mul]; congr 1; ring
  have hclog : Nat.clog 2 (m + s₂ m + 1) ≤ 2 * LL + 2 := by
    calc Nat.clog 2 (m + s₂ m + 1)
        ≤ Nat.clog 2 (2 ^ (2 * LL + 2)) := Nat.clog_mono_right 2 (hsum_le.trans hmsq_le)
      _ = 2 * LL + 2 := Nat.clog_pow 2 (2 * LL + 2) (by decide)
  have hB_le : computableFunctionsLogBound m (s₂ m) ≤ (s₂ m + 1) * (5 * LL) := by
    rw [computableFunctionsLogBound]
    exact Nat.mul_le_mul_left _ (by omega)
  have hpow2LL : 2 ^ (2 * LL) ≤ m ^ 2 := by
    calc 2 ^ (2 * LL) = (2 ^ LL) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ m ^ 2 := Nat.pow_le_pow_left h2LL 2
  have h23 := pow23_mul_sq_le_two_pow_sub_one LL hLL
  have hhalf : 2 * 2 ^ (2 * LL - 1) = 2 ^ (2 * LL) := by
    rw [← pow_succ']
    congr 1
    omega
  have hterm2 : 64 * LL * 20480 * (5 * LL + 2) ≤ 2 ^ 23 * LL ^ 2 := by nlinarith
  have hprod : 20480 * (computableFunctionsLogBound m (s₂ m) + 2) * (64 * LL) ≤ m ^ 2 := by
    have h1 : 20480 * (computableFunctionsLogBound m (s₂ m) + 2) * (64 * LL) ≤
        64 * 20480 * 5 * LL ^ 2 * s₂ m + 64 * LL * 20480 * (5 * LL + 2) := by
      have hmul := Nat.mul_le_mul_left 20480 (Nat.add_le_add_right hB_le 2)
      have hmul2 := Nat.mul_le_mul_right (64 * LL) hmul
      linarith
    have h2 : 2 * (64 * 20480 * 5 * LL ^ 2 * s₂ m) ≤ m ^ 2 := by
      have : 2 * (64 * 20480 * 5) ≤ 2 ^ 24 := by norm_num
      nlinarith
    linarith
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 64 * LL)).mpr hprod

/-- **Unconditional CLY22 Theorem 4.1 for sub-quadratic `GapMCSP`:**
for `m ≥ 2 ^ 17` and any sub-quadratic upper size cutoff
`s₂ m ≤ m ^ 2 / (2 ^ 24 * (Nat.log 2 m) ^ 2)`, the one-sided error threshold
`ε_err := 2 ^ computableFunctionsLogBound m (s₂ m) * (3 * Real.exp (-ℓ / 20480))` is strictly less
than `1` (so `hHard` is non-vacuous), and if no `ProbabilisticB2Circuit` of size
`2 * 2 ^ m + 2 ^ m / (32 * LL) + 1 + sizeD` computes a `GapMCSP.noSet s₂`-rejecting function `F`
within one-sided error `ε_err`, then some `ℓ`-bit hashed slice `hashedImage F H v` requires
De Morgan circuits of size strictly greater than `sizeD`. -/
theorem gapMCSP_sharp_magnification_of_subquadratic {s₂ : ℕ → ℕ} {m sizeD : ℕ}
    (hm : 2 ^ 17 ≤ m) (hs : s₂ m ≤ m ^ 2 / (2 ^ 24 * (Nat.log 2 m) ^ 2))
    {F : BitString (2 ^ m) → Bool}
    (hNo : ∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.noSet s₂ → F T = false)
    (hHard :
      let LL : ℕ := Nat.log 2 m
      let ℓ : ℕ := m ^ 2 / (64 * LL)
      ∀ P : ProbabilisticB2Circuit (2 ^ m) (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1 + sizeD),
        ¬ ComputesWithOneSidedError P F
          (((2 ^ computableFunctionsLogBound m (s₂ m) : ℕ) : ℝ) *
            (3 * Real.exp (-(ℓ : ℝ) / 20480)))) :
    let LL : ℕ := Nat.log 2 m
    let ℓ : ℕ := m ^ 2 / (64 * LL)
    ((2 ^ computableFunctionsLogBound m (s₂ m) : ℕ) : ℝ) *
        (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1 ∧
      ∃ (H : AlmostUniversalHashB2 (2 ^ m) ℓ (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1)
          ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
        sizeD < complexity Boolean.interpretation (single (hashedImage F H v)) := by
  have hm128 : 128 ≤ m := le_trans (by norm_num) hm
  have hn : 2 ^ 128 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm128
  have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by decide : 1 < 2) m
  refine ⟨gapMCSP_sharp_error_lt_one_of_subquadratic hm hs, ?_⟩
  have helper : ∀ (L : ℕ), L = Nat.log 2 (2 ^ m) →
      (let LL : ℕ := Nat.log 2 L
       let ℓ : ℕ := L ^ 2 / (64 * LL)
       ∀ P : ProbabilisticB2Circuit (2 ^ m) (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1 + sizeD),
         ¬ ComputesWithOneSidedError P F
           (((2 ^ computableFunctionsLogBound m (s₂ m) : ℕ) : ℝ) *
             (3 * Real.exp (-(ℓ : ℝ) / 20480)))) →
      (let LL : ℕ := Nat.log 2 L
       let ℓ : ℕ := L ^ 2 / (64 * LL)
       ∃ (H : AlmostUniversalHashB2 (2 ^ m) ℓ (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1)
           ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
         sizeD < complexity Boolean.interpretation (single (hashedImage F H v))) := by
    intro L hL hHardL
    subst hL
    exact exists_hard_hashedImage_of_hard_probabilisticB2_sharp hn
      (card_accepting_le_of_rejects_noSet hNo) hHardL
  exact helper m hlog.symm hHard

end UnconditionalMagnification

end Cslib.MCSP.SharpMagnification
