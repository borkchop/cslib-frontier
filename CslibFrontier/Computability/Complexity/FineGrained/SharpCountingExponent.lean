/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.CountingScale
import CslibFrontier.Computability.Complexity.FineGrained.SparseBranchAsymptotics
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The arbitrary-density exponent of Appendix D.3

`sharpCountingExponent n` is `n * log (log (n + 16)) / √(log (n + 16))`. `Real.log` is the
natural logarithm, and the argument is shifted by sixteen, the same convention as
`interpolationScale`. The arbitrary-density bound of [OpenAI2026ETH], Appendix D.3 (p. 57),
writes `n log log n / √log n`. The shift keeps the value defined at every natural number.
For `n ≥ 20` the two differ by a constant factor, which the `O_k` of that bound absorbs.

`div_mul_clog_le_sharpCountingExponent` is the arithmetic content of the sentence in the proof
of Lemma D.2 (p. 56) that `s / √log s = O(n ν / √λ)` is `O(n log log n / √log n)`, for
`s = n ν`, `λ = ⌈log₂ n⌉` and `ν = ⌈log₂ λ⌉`. This module does not construct a counter,
and it
does not claim the combined fixed-density and arbitrary-density algorithm of Theorem 1.1.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.sharpCountingExponent`

## Main results

* `Cslib.Complexity.SubexponentialSAT.sharpCountingExponent_le_mul_log_log_div_sqrt`
* `Cslib.Complexity.SubexponentialSAT.sharpCountingExponent_le_interpolationScale`
* `Cslib.Complexity.SubexponentialSAT.one_le_sharpCountingExponent`
* `Cslib.Complexity.SubexponentialSAT.div_mul_clog_le_sharpCountingExponent`
* `Cslib.Complexity.SubexponentialSAT.exists_clogPow_le_sharpCountingExponent`

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.3 (p. 57) and
  Lemma D.2 (p. 56).
-/

public section

namespace Cslib.Complexity.SubexponentialSAT

/-- The arbitrary-density exponent of Appendix D.3, with the natural logarithm and the same shift
by sixteen as `interpolationScale`. -/
@[expose]
noncomputable def sharpCountingExponent (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (Real.log ((n : ℝ) + 16)) / Real.sqrt (Real.log ((n : ℝ) + 16))

@[simp]
theorem sharpCountingExponent_zero : sharpCountingExponent 0 = 0 := by
  simp [sharpCountingExponent]

theorem sharpCountingExponent_nonneg (n : ℕ) : 0 ≤ sharpCountingExponent n := by
  unfold sharpCountingExponent
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_log_add_sixteen_pos n).le)
    (Real.sqrt_nonneg _)

/-- For `n ≥ 20`, the shifted exponent is at most twice the unshifted paper expression
`n log log n / √log n`. -/
theorem sharpCountingExponent_le_mul_log_log_div_sqrt {n : ℕ} (hn : 20 ≤ n) :
    sharpCountingExponent n ≤
      2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 2 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hx).mpr <| by
    calc
      Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      _ < 3 * 3 := by gcongr <;> exact Real.exp_one_lt_three
      _ = 9 := by norm_num
      _ < (n : ℝ) := by exact_mod_cast (show (9 : ℕ) < n by omega)
  have hn20 : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hshift : (n : ℝ) + 16 ≤ 2 * (n : ℝ) := by linarith
  have hlog2n : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ n)
  have hlogshift : Real.log ((n : ℝ) + 16) ≤ 2 * Real.log (n : ℝ) := by
    calc
      Real.log ((n : ℝ) + 16) ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log (by positivity) hshift
      _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul (by norm_num) (ne_of_gt hx)
      _ ≤ Real.log (n : ℝ) + Real.log (n : ℝ) := by linarith [hlog2n]
      _ = 2 * Real.log (n : ℝ) := by ring
  have hloglog : Real.log 2 ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by norm_num) hlog.le
  have hll : Real.log (Real.log ((n : ℝ) + 16)) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    calc
      Real.log (Real.log ((n : ℝ) + 16)) ≤ Real.log (2 * Real.log (n : ℝ)) :=
        Real.log_le_log (log_add_sixteen_pos n) hlogshift
      _ = Real.log 2 + Real.log (Real.log (n : ℝ)) :=
        Real.log_mul (by norm_num) (ne_of_gt hlogpos)
      _ ≤ Real.log (Real.log (n : ℝ)) + Real.log (Real.log (n : ℝ)) := by linarith [hloglog]
      _ = 2 * Real.log (Real.log (n : ℝ)) := by ring
  have hsq : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log ((n : ℝ) + 16)) :=
    Real.sqrt_le_sqrt (Real.log_le_log hx (by linarith))
  unfold sharpCountingExponent
  have hden : 0 < Real.sqrt (Real.log ((n : ℝ) + 16)) :=
    Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  have hden' : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogpos
  have hratio :
      Real.log (Real.log ((n : ℝ) + 16)) / Real.sqrt (Real.log ((n : ℝ) + 16)) ≤
        2 * Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by
    rw [div_le_div_iff₀ hden hden']
    calc
      Real.log (Real.log ((n : ℝ) + 16)) * Real.sqrt (Real.log (n : ℝ)) ≤
          2 * Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hll (Real.sqrt_nonneg _)
      _ ≤ 2 * Real.log (Real.log (n : ℝ)) * Real.sqrt (Real.log ((n : ℝ) + 16)) :=
        mul_le_mul_of_nonneg_left hsq
          (by nlinarith [hloglog, Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  calc
    (n : ℝ) * Real.log (Real.log ((n : ℝ) + 16)) / Real.sqrt (Real.log ((n : ℝ) + 16)) =
        (n : ℝ) * (Real.log (Real.log ((n : ℝ) + 16)) /
          Real.sqrt (Real.log ((n : ℝ) + 16))) := by ring
    _ ≤ (n : ℝ) * (2 * Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
    _ = 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) := by ring

/-- The arbitrary-density exponent is at most the Section 6.4 interpolation scale. -/
theorem sharpCountingExponent_le_interpolationScale (n : ℕ) :
    sharpCountingExponent n ≤ interpolationScale n := by
  unfold sharpCountingExponent interpolationScale
  have hll : 1 ≤ Real.log (Real.log ((n : ℝ) + 16)) := (one_lt_log_log_add_sixteen n).le
  have hsqrt : 0 < Real.sqrt (Real.log ((n : ℝ) + 16)) :=
    Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  rw [div_le_div_iff_of_pos_right hsqrt, pow_two]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (log_log_add_sixteen_pos n).le hll) (Nat.cast_nonneg _)

/-- For `n ≥ 20`, the exponent is at least `1`. -/
theorem one_le_sharpCountingExponent {n : ℕ} (hn : 20 ≤ n) : 1 ≤ sharpCountingExponent n := by
  unfold sharpCountingExponent
  set L : ℝ := Real.log ((n : ℝ) + 16)
  have hL1 : 1 < L := one_lt_log_add_sixteen n
  have hll : 1 ≤ Real.log L := (one_lt_log_log_add_sixteen n).le
  have hL0 : 0 < L := lt_trans zero_lt_one hL1
  have hden : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hsqrt : Real.sqrt L ≤ L := (Real.sqrt_le_left hL0.le).mpr (by nlinarith [hL1])
  have h2n : n + 16 ≤ 2 ^ n := by
    refine Nat.le_induction (by norm_num : 20 + 16 ≤ 2 ^ 20) (fun k _ ih => ?_) n hn
    calc
      k + 1 + 16 = (k + 16) + 1 := by omega
      _ ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring
  have hexp : ((2 ^ n : ℕ) : ℝ) ≤ Real.exp n := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by norm_cast
      _ ≤ (Real.exp 1) ^ n := by gcongr
      _ = Real.exp n := by rw [← Real.exp_natCast_mul]; simp
  have hcast : (n : ℝ) + 16 ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2n
  have hLn : L ≤ n := (Real.log_le_iff_le_exp (by positivity)).mpr (hcast.trans hexp)
  rw [le_div_iff₀ hden]
  calc
    (1 : ℝ) * Real.sqrt L ≤ L := by simpa using hsqrt
    _ ≤ (n : ℝ) := hLn
    _ ≤ (n : ℝ) * Real.log L := le_mul_of_one_le_right (Nat.cast_nonneg n) hll

/-! ### Comparing the Lemma D.2 size with the exponent -/

private theorem half_le_sq_sqrt {m : ℕ} (hm : 2 ≤ Nat.sqrt m) :
    (m : ℝ) / 2 ≤ (Nat.sqrt m : ℝ) ^ 2 := by
  have hmul : Nat.sqrt m * 2 ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul_left _ hm
  have hsq : 2 * Nat.sqrt m ≤ (Nat.sqrt m) ^ 2 := by simpa [Nat.mul_comm, Nat.pow_two] using hmul
  have hmle : m ≤ (Nat.sqrt m) ^ 2 + 2 * Nat.sqrt m := by
    have hlt : m + 1 ≤ (Nat.sqrt m + 1) ^ 2 := Nat.succ_le_of_lt (Nat.lt_succ_sqrt' m)
    have hexp : (Nat.sqrt m + 1) ^ 2 = (Nat.sqrt m) ^ 2 + 2 * Nat.sqrt m + 1 := by ring
    omega
  have htwo : m ≤ (Nat.sqrt m) ^ 2 * 2 := by
    simpa [Nat.mul_comm] using (by omega : m ≤ 2 * (Nat.sqrt m) ^ 2)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast htwo

private theorem div_mul_clog_le_of_lt_sixteen {n : ℕ} (hn : 20 ≤ n) (hn16 : n < 16384) :
    ((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n)) ≤
      16 * sharpCountingExponent n := by
  have hnu : Nat.clog 2 (Nat.clog 2 n) ≤ 4 := by
    have hlam : Nat.clog 2 n ≤ 14 := Nat.clog_le_of_le_pow (by omega : n ≤ 2 ^ 14)
    exact Nat.clog_le_of_le_pow (by omega : Nat.clog 2 n ≤ 2 ^ 4)
  have hs : 2 ≤ Nat.sqrt (Nat.log 2 n) := by
    have hlog : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n)
    exact Nat.le_sqrt.mpr (by omega)
  set s := Nat.sqrt (Nat.log 2 n)
  have hnum : n * Nat.clog 2 (Nat.clog 2 n) ≤ 2 * n * s := by
    have hc : Nat.clog 2 (Nat.clog 2 n) ≤ 2 * s := by nlinarith
    calc
      n * Nat.clog 2 (Nat.clog 2 n) ≤ n * (2 * s) := Nat.mul_le_mul_left _ hc
      _ = 2 * n * s := by ring
  have hleft : ((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / (s : ℝ) ≤ 2 * (n : ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < s by omega))]
    exact_mod_cast hnum
  have hx20 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set X : ℝ := Real.log ((n : ℝ) + 16)
  have hX : X ≤ 16 := by
    have hbound : (n : ℝ) + 16 ≤ (2 ^ 15 : ℕ) := by
      exact_mod_cast (by omega : n + 16 ≤ 2 ^ 15)
    have hlog := Real.log_le_log (by positivity) hbound
    have hpow : Real.log ((2 ^ 15 : ℕ) : ℝ) = 15 * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num
    have h15 : 15 * Real.log 2 ≤ 16 := by linarith [Real.log_two_lt_d9]
    linarith
  have hsqrt : Real.sqrt X ≤ 4 := by
    have h16 : X ≤ (4 : ℝ) ^ 2 := by nlinarith [hX]
    simpa using (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 4)).mpr h16
  have hll : 1 ≤ Real.log X := (one_lt_log_log_add_sixteen n).le
  have hden : 0 < Real.sqrt X := Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  have hpaper : 2 * (n : ℝ) ≤ 16 * ((n : ℝ) * Real.log X / Real.sqrt X) := by
    have hmul : 2 * (n : ℝ) * Real.sqrt X ≤ 16 * (n : ℝ) * Real.log X := by
      calc
        2 * (n : ℝ) * Real.sqrt X ≤ 2 * (n : ℝ) * 4 :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
        _ = 8 * (n : ℝ) := by ring
        _ ≤ 16 * (n : ℝ) * Real.log X := by nlinarith [hll]
    rw [show 16 * ((n : ℝ) * Real.log X / Real.sqrt X) =
        (16 * (n : ℝ) * Real.log X) / Real.sqrt X by ring]
    exact (le_div_iff₀ hden).mpr (by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul)
  exact hleft.trans <| by simpa [sharpCountingExponent, X] using hpaper

private theorem div_mul_clog_le_of_sixteen_le {n : ℕ} (hn : 16384 ≤ n) :
    ((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n)) ≤
      16 * sharpCountingExponent n := by
  obtain ⟨_, _, hXlam, hnu⟩ := ReplacementParams.log_add_sixteen_bounds hn
  set lam := Nat.clog 2 n
  set nu := Nat.clog 2 lam
  set X : ℝ := Real.log ((n : ℝ) + 16)
  set L : ℝ := Real.log X
  set s := Nat.sqrt (Nat.log 2 n)
  have hs2 : 2 ≤ s := by
    have hlog : 14 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 14 ≤ n)
    exact Nat.le_sqrt.mpr (by omega)
  have hhalf := half_le_sq_sqrt hs2
  have hlogle : Nat.log 2 n ≤ lam := Nat.log_le_clog 2 n
  have hlam : lam ≤ Nat.log 2 n + 1 := by
    exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (b := 2) one_lt_two n).le
  have hX : X ≤ 8 * (Nat.log 2 n : ℝ) := by
    have hlog14 : (14 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast (show 14 ≤ Nat.log 2 n by
      exact Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 14 ≤ n))
    have hsum : (lam : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hlam
    have h8 : (Nat.log 2 n : ℝ) + 1 ≤ 8 * (Nat.log 2 n : ℝ) := by linarith
    exact hXlam.trans (hsum.trans h8)
  have hXs : X ≤ 16 * (s : ℝ) ^ 2 := by
    calc
      X ≤ 8 * (Nat.log 2 n : ℝ) := hX
      _ = 16 * ((Nat.log 2 n : ℝ) / 2) := by ring
      _ ≤ 16 * (s : ℝ) ^ 2 := by gcongr
  have hsqrt : Real.sqrt X ≤ 4 * (s : ℝ) := by
    calc
      Real.sqrt X ≤ Real.sqrt (16 * (s : ℝ) ^ 2) := Real.sqrt_le_sqrt hXs
      _ = 4 * (s : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
            show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
            Real.sqrt_sq (by positivity)]
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hden : 0 < Real.sqrt X := Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  have hL0 : 0 ≤ L := (log_log_add_sixteen_pos n).le
  have hnum : ((n * nu : ℕ) : ℝ) ≤ (n : ℝ) * (4 * L) := by
    calc
      ((n * nu : ℕ) : ℝ) = (n : ℝ) * (nu : ℝ) := by simp [Nat.cast_mul]
      _ ≤ (n : ℝ) * (4 * L) := mul_le_mul_of_nonneg_left hnu (Nat.cast_nonneg _)
  calc
    ((n * nu : ℕ) : ℝ) / (s : ℝ) ≤ ((n : ℝ) * (4 * L)) / (s : ℝ) :=
      div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    _ = (n : ℝ) * (4 * L) * (1 / (s : ℝ)) := by ring
    _ ≤ (n : ℝ) * (4 * L) * (4 / Real.sqrt X) := by
        refine mul_le_mul_of_nonneg_left ?_ (by nlinarith [hL0])
        rw [div_le_div_iff₀ hspos hden]
        linarith [hsqrt]
    _ = 16 * ((n : ℝ) * L / Real.sqrt X) := by ring
    _ = 16 * sharpCountingExponent n := by simp [sharpCountingExponent, X, L]

/-- **Lemma D.2's size is `O` of the arbitrary-density exponent.** For `n ≥ 20`,
`n ⌈log₂ ⌈log₂ n⌉⌉ / √⌊log₂ n⌋ ≤ 16 * sharpCountingExponent n`. -/
theorem div_mul_clog_le_sharpCountingExponent {n : ℕ} (hn : 20 ≤ n) :
    ((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n)) ≤
      16 * sharpCountingExponent n := by
  rcases lt_or_ge n 16384 with hlt | hge
  · exact div_mul_clog_le_of_lt_sixteen hn hlt
  · exact div_mul_clog_le_of_sixteen_le hge

/-- A fixed power of `⌈log₂ (n + 2)⌉` is `O(sharpCountingExponent n + 1)`. -/
theorem exists_clogPow_le_sharpCountingExponent (D : ℕ) :
    ∃ C : ℝ, ∀ n, (Nat.clog 2 (n + 2) : ℝ) ^ D ≤
      C * (sharpCountingExponent n + 1) := by
  let M := 4 * (D + 1) ^ 2
  let Cnat := (M + 3) ^ D
  refine ⟨max (64 : ℝ) (Cnat : ℝ), fun n => ?_⟩
  have hone : (1 : ℝ) ≤ sharpCountingExponent n + 1 :=
    le_add_of_nonneg_left (sharpCountingExponent_nonneg n)
  have hCnat : (Cnat : ℝ) ≤ max (64 : ℝ) (Cnat : ℝ) := le_max_right _ _
  have h64 : (64 : ℝ) ≤ max (64 : ℝ) (Cnat : ℝ) := le_max_left _ _
  have hM4 : 4 ≤ M := by
    dsimp [M]
    exact Nat.mul_le_mul_left 4 (Nat.one_le_pow 2 (D + 1) (by omega))
  by_cases hbig : 2 ^ M ≤ n ∧ 20 ≤ n
  · obtain ⟨hpowN, h20⟩ := hbig
    set lam := Nat.clog 2 n
    have hlam : M ≤ lam := by
      by_contra hlt
      have hnle : n ≤ 2 ^ (M - 1) := (Nat.clog_le_iff_le_pow one_lt_two).mp
        (Nat.le_pred_of_lt (Nat.lt_of_not_ge hlt))
      exact absurd hpowN (not_le.mpr (Nat.lt_of_le_of_lt hnle
        (Nat.pow_lt_pow_right one_lt_two (Nat.sub_lt (by omega : 0 < M) (by decide)))))
    have hpred : 2 ^ (lam - 1) < n := by
      refine not_le.mp ?_
      intro hle
      have hclog : Nat.clog 2 n ≤ lam - 1 := Nat.clog_le_of_le_pow hle
      have hpos : 0 < lam := Nat.lt_of_lt_of_le (by decide : 0 < 4) (hM4.trans hlam)
      exact Nat.lt_irrefl lam (Nat.lt_of_le_of_lt hclog (Nat.sub_lt hpos (by decide)))
    have hclog : Nat.clog 2 (n + 2) ≤ lam + 1 := by
      have hle : n + 2 ≤ 2 ^ (lam + 1) := by
        have hnle : n ≤ 2 ^ lam := Nat.le_pow_clog one_lt_two n
        have h2 : 2 ≤ 2 ^ lam := by
          simpa [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
            (le_trans (by decide : 1 ≤ 4) (hM4.trans hlam))
        calc
          n + 2 ≤ 2 ^ lam + 2 ^ lam := Nat.add_le_add hnle h2
          _ = 2 ^ (lam + 1) := by rw [← two_mul, ← pow_succ']
      exact Nat.clog_le_of_le_pow hle
    have hpow : (lam + 1) ^ (D + 1) ≤ 2 ^ (lam + 1) :=
      Nat.pow_le_two_pow (by omega : 1 ≤ D + 1) (by omega : 4 * (D + 1) ^ 2 ≤ lam + 1)
    have hs : 0 < Nat.sqrt (Nat.log 2 n) := by
      have hlog : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n)
      exact Nat.sqrt_pos.mpr (by omega)
    have hsle : Nat.sqrt (Nat.log 2 n) ≤ lam + 1 := by
      exact (Nat.sqrt_le_self _).trans ((Nat.log_le_clog 2 n).trans (Nat.le_succ _))
    have hmul : (lam + 1) ^ D * Nat.sqrt (Nat.log 2 n) ≤ 4 * n * Nat.clog 2 lam := by
      calc
        (lam + 1) ^ D * Nat.sqrt (Nat.log 2 n) ≤ (lam + 1) ^ (D + 1) := by
          rw [pow_succ]
          exact Nat.mul_le_mul_left _ hsle
        _ ≤ 2 ^ (lam + 1) := hpow
        _ = 4 * 2 ^ (lam - 1) := by
            have h1 : 1 ≤ lam := le_trans (by decide : 1 ≤ 4) (hM4.trans hlam)
            rw [show lam + 1 = (lam - 1) + 2 by
              calc
                lam + 1 = (lam - 1) + 1 + 1 := by rw [Nat.sub_add_cancel h1]
                _ = (lam - 1) + 2 := by ring,
              pow_add, pow_two, Nat.mul_comm]
            norm_num
        _ ≤ 4 * n := Nat.mul_le_mul_left _ hpred.le
        _ ≤ 4 * n * Nat.clog 2 lam :=
            Nat.le_mul_of_pos_right _ (Nat.succ_le_of_lt (Nat.clog_pos one_lt_two
              (le_trans (by decide : 2 ≤ 4) (hM4.trans hlam))))
    have hdiv : ((lam + 1 : ℕ) : ℝ) ^ D ≤
        4 * (((n * Nat.clog 2 lam : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n))) := by
      have hspos : (0 : ℝ) < Nat.sqrt (Nat.log 2 n) := by exact_mod_cast hs
      rw [show 4 * (((n * Nat.clog 2 lam : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n))) =
          (4 * ((n * Nat.clog 2 lam : ℕ) : ℝ)) / ↑(Nat.sqrt (Nat.log 2 n)) by ring,
        le_div_iff₀ hspos]
      exact_mod_cast (by simpa [Nat.mul_assoc] using hmul)
    have hsize := div_mul_clog_le_sharpCountingExponent h20
    calc
      ((Nat.clog 2 (n + 2) : ℕ) : ℝ) ^ D ≤ ((lam + 1 : ℕ) : ℝ) ^ D := by
          exact_mod_cast Nat.pow_le_pow_left hclog D
      _ ≤ 4 * (((n * Nat.clog 2 lam : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n))) := hdiv
      _ ≤ 4 * (16 * sharpCountingExponent n) :=
          mul_le_mul_of_nonneg_left hsize (by norm_num)
      _ ≤ 64 * (sharpCountingExponent n + 1) := by nlinarith [sharpCountingExponent_nonneg n]
      _ ≤ max (64 : ℝ) (Cnat : ℝ) * (sharpCountingExponent n + 1) :=
          mul_le_mul_of_nonneg_right h64 (by linarith [hone])
  · have hclog : Nat.clog 2 (n + 2) ≤ M + 3 := by
      have hle : n + 2 ≤ 2 ^ (M + 2) := by
        rcases lt_or_ge n (2 ^ M) with hlt | hge
        · calc
            n + 2 ≤ 2 ^ M + 1 := by omega
            _ ≤ 2 ^ M + 2 ^ M := Nat.add_le_add_left Nat.one_le_two_pow _
            _ = 2 ^ (M + 1) := by rw [← two_mul, ← pow_succ']
            _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        · have h20 : n < 20 := lt_of_not_ge fun h => hbig ⟨hge, h⟩
          calc
            n + 2 ≤ 21 := by omega
            _ ≤ 2 ^ 6 := by decide
            _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by decide) (by omega : 6 ≤ M + 2)
      exact (Nat.clog_le_of_le_pow hle).trans (by omega)
    have hpow : (Nat.clog 2 (n + 2)) ^ D ≤ Cnat := by
      dsimp [Cnat]
      exact Nat.pow_le_pow_left (by omega : Nat.clog 2 (n + 2) ≤ M + 3) _
    calc
      ((Nat.clog 2 (n + 2) : ℕ) : ℝ) ^ D ≤ (Cnat : ℝ) := by exact_mod_cast hpow
      _ ≤ max (64 : ℝ) (Cnat : ℝ) := hCnat
      _ ≤ max (64 : ℝ) (Cnat : ℝ) * (sharpCountingExponent n + 1) :=
          le_mul_of_one_le_right (le_max_of_le_left (by norm_num : (0 : ℝ) ≤ 64)) hone

end Cslib.Complexity.SubexponentialSAT
