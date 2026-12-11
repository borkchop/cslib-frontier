/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.SharpCountingExponent
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The bounded-density exponent of Theorem 1.1

`boundedDensityExponent n` is `n / √(log (n + 16))`. `Real.log` is the natural logarithm, and
the argument is shifted by sixteen, the same convention as `sharpCountingExponent`. Theorem 1.1
of [OpenAI2026ETH] (`main_full_version.tex`, lines 73–84, at `7ef5c0cc5c`) writes
`n / √log n` for inputs with `m ≤ D n` clauses. The last paragraph of
`quantitative-reduction.tex` (lines 363–369) obtains that shape because the clause network then
has `s = O_D(n)` wires. For `n ≥ 20` the shifted exponent and `n / √log n` differ by at most a
factor of two, which `O_{k,D}` absorbs.

The defining equation is `boundedDensityExponent_mul_sqrt_eq`: multiplying by
`√(log (n + 16))` returns `n`. `sharpCountingExponent_eq_boundedDensityExponent_mul` says the
arbitrary-density exponent is this quantity times one further logarithm.

To our knowledge the comparison is a formalization of the exponent arithmetic in OpenAI's
argument. Fabio Dias and Yvens Lima, arXiv:2611.00517, extract constants from the same
bounded-density exponent; those constants are not claimed here.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.boundedDensityExponent`

## Main results

* `Cslib.Complexity.SubexponentialSAT.boundedDensityExponent_mul_sqrt_eq`
* `Cslib.Complexity.SubexponentialSAT.sharpCountingExponent_eq_boundedDensityExponent_mul`
* `Cslib.Complexity.SubexponentialSAT.div_sqrt_log_le_of_le`
* `Cslib.Complexity.SubexponentialSAT.occurrences_div_le_boundedDensityExponent`
* `Cslib.Complexity.SubexponentialSAT.occurrences_div_le_sharpCountingExponent`
* `Cslib.Complexity.SubexponentialSAT.log_log_add_sixteen_le_of_le_two_pow`

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem 1.1 and the last
  paragraph of Appendix D.3 (`quantitative-reduction.tex`, lines 363–369, at `7ef5c0cc5c`).
-/

public section

namespace Cslib.Complexity.SubexponentialSAT

/-- The bounded-density exponent of Theorem 1.1, with the natural logarithm and the same shift
by sixteen as `sharpCountingExponent`. -/
noncomputable def boundedDensityExponent (n : ℕ) : ℝ :=
  (n : ℝ) / Real.sqrt (Real.log ((n : ℝ) + 16))

/-- **Defining equation.** Multiplying the bounded-density exponent by `√(log (n + 16))`
returns `n`. -/
theorem boundedDensityExponent_mul_sqrt_eq (n : ℕ) :
    boundedDensityExponent n * Real.sqrt (Real.log ((n : ℝ) + 16)) = (n : ℝ) := by
  unfold boundedDensityExponent
  have hsqrt : 0 < Real.sqrt (Real.log ((n : ℝ) + 16)) :=
    Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  field_simp

/-- The arbitrary-density exponent is the bounded-density exponent times one further logarithm. -/
theorem sharpCountingExponent_eq_boundedDensityExponent_mul (n : ℕ) :
    sharpCountingExponent n =
      boundedDensityExponent n * Real.log (Real.log ((n : ℝ) + 16)) := by
  unfold sharpCountingExponent boundedDensityExponent
  have hsqrt : Real.sqrt (Real.log ((n : ℝ) + 16)) ≠ 0 :=
    (Real.sqrt_pos.mpr (log_add_sixteen_pos n)).ne'
  field_simp

theorem boundedDensityExponent_nonneg (n : ℕ) : 0 ≤ boundedDensityExponent n := by
  unfold boundedDensityExponent
  exact div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

@[simp]
theorem boundedDensityExponent_zero : boundedDensityExponent 0 = 0 := by
  simp [boundedDensityExponent]

/-- For `n ≥ 20`, `log (n + 16) ≤ n`. -/
theorem log_add_sixteen_le_self {n : ℕ} (hn : 20 ≤ n) :
    Real.log ((n : ℝ) + 16) ≤ n := by
  have h2n : n + 16 ≤ 2 ^ n := by
    refine Nat.le_induction (by decide : 20 + 16 ≤ 2 ^ 20) (fun k hk ih => ?_) n hn
    calc k + 1 + 16 = k + 16 + 1 := by omega
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih Nat.one_le_two_pow
      _ = 2 ^ (k + 1) := by rw [← Nat.two_mul, mul_comm, ← Nat.pow_succ]
  have hexp : ((2 ^ n : ℕ) : ℝ) ≤ Real.exp n := by
    calc ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by norm_cast
      _ ≤ (Real.exp 1) ^ n := by
          gcongr
          exact (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1)
      _ = Real.exp n := by rw [← Real.exp_natCast_mul]; simp
  have hcast : (n : ℝ) + 16 ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2n
  exact (Real.log_le_iff_le_exp (by positivity)).mpr (hcast.trans hexp)

/-- For `n ≥ 20`, the bounded-density exponent is at least `1`. -/
theorem one_le_boundedDensityExponent {n : ℕ} (hn : 20 ≤ n) :
    1 ≤ boundedDensityExponent n := by
  have hL : 1 < Real.log ((n : ℝ) + 16) := one_lt_log_add_sixteen n
  have hden : 0 < Real.sqrt (Real.log ((n : ℝ) + 16)) :=
    Real.sqrt_pos.mpr (log_add_sixteen_pos n)
  have hsqrt : Real.sqrt (Real.log ((n : ℝ) + 16)) ≤ Real.log ((n : ℝ) + 16) :=
    (Real.sqrt_le_left (log_add_sixteen_pos n).le).mpr (by nlinarith [hL])
  rw [boundedDensityExponent, le_div_iff₀ hden]
  calc (1 : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 16))
      ≤ Real.log ((n : ℝ) + 16) := by simpa using hsqrt
    _ ≤ (n : ℝ) := log_add_sixteen_le_self hn

/-- For `n ≥ 20`, `n / √log n` is at most twice the shifted bounded-density exponent, and the
shifted exponent is at most `n / √log n`. -/
theorem div_sqrt_log_le_two_mul_boundedDensityExponent {n : ℕ} (hn : 20 ≤ n) :
    boundedDensityExponent n ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ∧
      (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤ 2 * boundedDensityExponent n := by
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog16 : 0 < Real.log ((n : ℝ) + 16) := log_add_sixteen_pos n
  have hle : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 16) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log ((n : ℝ) + 16)) :=
    Real.sqrt_le_sqrt hle
  have hden : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogn
  have hden16 : 0 < Real.sqrt (Real.log ((n : ℝ) + 16)) := Real.sqrt_pos.mpr hlog16
  have hleft : boundedDensityExponent n ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
    rw [boundedDensityExponent]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) hden hsqrt_le
  have htwo : (n : ℝ) + 16 ≤ 2 * n := by
    exact_mod_cast (show n + 16 ≤ 2 * n by omega)
  have hsum : Real.log ((n : ℝ) + 16) ≤ Real.log (n : ℝ) + Real.log 2 := by
    calc Real.log ((n : ℝ) + 16) ≤ Real.log (2 * (n : ℝ)) :=
          Real.log_le_log (by positivity) htwo
      _ = Real.log (n : ℝ) + Real.log 2 := by
          rw [Real.log_mul (by norm_num) (by positivity), add_comm]
  have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show 2 ≤ n by omega))
  have hL : Real.log ((n : ℝ) + 16) ≤ 2 * Real.log (n : ℝ) := by linarith
  have hsqrt : Real.sqrt (Real.log ((n : ℝ) + 16)) ≤
      Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity) (Real.log (n : ℝ)), Real.sqrt_le_sqrt_iff (by positivity)]
    simpa [mul_comm] using hL
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hright : (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤ 2 * boundedDensityExponent n := by
    rw [boundedDensityExponent, show 2 * ((n : ℝ) / Real.sqrt (Real.log ((n : ℝ) + 16))) =
        (2 * (n : ℝ)) / Real.sqrt (Real.log ((n : ℝ) + 16)) by ring]
    rw [div_le_div_iff₀ hden hden16]
    calc (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 16))
        ≤ (n : ℝ) * (Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * (2 * Real.sqrt (Real.log (n : ℝ))) := by gcongr
      _ = 2 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by ring
  exact ⟨hleft, hright⟩

/-- On `2 ≤ m ≤ M`, `m / √⌊log₂ m⌋` is at most eight times the same quotient at `M`.
`Nat.sqrt` jumps, so the quotient is not monotone and the factor eight is the comparison. -/
theorem div_sqrt_log_le_of_le {m M : ℕ} (hm2 : 2 ≤ m) (hmM : m ≤ M) :
    (m : ℝ) / ↑(Nat.sqrt (Nat.log 2 m)) ≤
      (8 * (M : ℝ)) / ↑(Nat.sqrt (Nat.log 2 M)) := by
  have hM0 : M ≠ 0 := by omega
  set s := Nat.sqrt (Nat.log 2 m)
  set q := Nat.sqrt (Nat.log 2 M)
  have hlogm : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le one_lt_two hm2
  have hlogM : 1 ≤ Nat.log 2 M := Nat.le_log_of_pow_le one_lt_two (hm2.trans hmM)
  have hs1 : 1 ≤ s := by
    rw [Nat.le_sqrt]
    simpa using hlogm
  have hq1 : 1 ≤ q := by
    rw [Nat.le_sqrt]
    simpa using hlogM
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  by_cases hcase : q ≤ 4 * (s + 1)
  · have hqs : (q : ℝ) ≤ 8 * s := by
      have h4s : 4 ≤ 4 * s := Nat.mul_le_mul_left 4 hs1
      exact_mod_cast (show q ≤ 8 * s by omega)
    calc (m : ℝ) / s ≤ (M : ℝ) / s := by gcongr
      _ ≤ (8 * (M : ℝ)) / q := by
        rw [div_le_div_iff₀ hspos hqpos]
        nlinarith
  · have hqgt : 4 * (s + 1) < q := by omega
    set t := s + 1
    have hloglt : Nat.log 2 m < t ^ 2 := by
      simpa [t, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (Nat.log 2 m)
    have hm_pow : m < 2 ^ (t ^ 2) := by
      have hlt := Nat.lt_pow_succ_log_self one_lt_two m
      exact lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by decide) (by omega : Nat.log 2 m + 1 ≤ t ^ 2))
    have hMpow : 2 ^ (q ^ 2) ≤ M := by
      exact (Nat.pow_le_pow_right (by decide) (Nat.sqrt_le' (Nat.log 2 M))).trans
        (Nat.pow_log_le_self 2 hM0)
    have h4 : 4 * t ≤ q - 1 := by omega
    have hq4 : 4 * t ≤ q := by omega
    have ht2 : t ^ 2 ≤ (4 * t) * (4 * t) := by
      calc t ^ 2 ≤ 16 * t ^ 2 := by omega
        _ = (4 * t) * (4 * t) := by ring
    have hprod : t ^ 2 ≤ q * (q - 1) := by
      calc t ^ 2 ≤ (4 * t) * (4 * t) := ht2
        _ ≤ (q - 1) * q := Nat.mul_le_mul h4 hq4
        _ = q * (q - 1) := Nat.mul_comm _ _
    have hring : q * (q - 1) + q = q ^ 2 := by
      have hqpos' : 0 < q := by omega
      calc q * (q - 1) + q = q * (q - 1) + q * 1 := by rw [Nat.mul_one]
        _ = q * ((q - 1) + 1) := by rw [← Nat.mul_add]
        _ = q * q := by rw [Nat.sub_add_cancel hqpos']
        _ = q ^ 2 := by rw [Nat.pow_two]
    have hexp : t ^ 2 + q ≤ q ^ 2 := by
      have := Nat.add_le_add_right hprod q
      omega
    have hpow : q * 2 ^ (t ^ 2) ≤ 8 * 2 ^ (q ^ 2) := by
      calc q * 2 ^ (t ^ 2)
          ≤ 2 ^ q * 2 ^ (t ^ 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (q + t ^ 2) := by rw [← Nat.pow_add]
        _ ≤ 2 ^ (q ^ 2) := Nat.pow_le_pow_right (by decide) (by omega : q + t ^ 2 ≤ q ^ 2)
        _ ≤ 8 * 2 ^ (q ^ 2) := Nat.le_mul_of_pos_left (2 ^ (q ^ 2)) (by decide : 0 < 8)
    have hmR : (m : ℝ) ≤ (s : ℝ) * (2 : ℝ) ^ (t ^ 2) := by
      have hmle : (m : ℝ) ≤ (2 : ℝ) ^ (t ^ 2) := by exact_mod_cast hm_pow.le
      calc (m : ℝ) ≤ (2 : ℝ) ^ (t ^ 2) := hmle
        _ ≤ (s : ℝ) * (2 : ℝ) ^ (t ^ 2) := by
          rw [le_mul_iff_one_le_left (by positivity)]
          exact_mod_cast hs1
    rw [div_le_div_iff₀ hspos hqpos]
    calc (m : ℝ) * q
        ≤ ((s : ℝ) * (2 : ℝ) ^ (t ^ 2)) * q := by gcongr
      _ = (s : ℝ) * (q * (2 : ℝ) ^ (t ^ 2)) := by ring
      _ ≤ (s : ℝ) * (8 * (2 : ℝ) ^ (q ^ 2)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hpow) (Nat.cast_nonneg _)
      _ ≤ (s : ℝ) * (8 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hMpow) (by norm_num))
            (Nat.cast_nonneg _)
      _ = 8 * (M : ℝ) * s := by ring

/-- For `n ≥ 20`, `(n + 2) / √⌊log₂ (n + 2)⌋` is at most eight times the bounded-density
exponent. -/
theorem add_two_div_sqrt_log_le_boundedDensityExponent {n : ℕ} (hn : 20 ≤ n) :
    ((n + 2 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (n + 2))) ≤
      8 * boundedDensityExponent n := by
  set s := Nat.sqrt (Nat.log 2 (n + 2))
  have hs2 : 2 ≤ s := by
    rw [Nat.le_sqrt]
    have h4 : 4 ≤ Nat.log 2 (n + 2) :=
      Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n + 2)
    omega
  set L := Real.log ((n : ℝ) + 16)
  have hLpos : 0 < L := log_add_sixteen_pos n
  have hlog2_lt : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by positivity) (by linarith [Real.exp_one_gt_d9])
  have hlog : L ≤ (Nat.log 2 (n + 2) : ℝ) + 2 := by
    have htwo : (n : ℝ) + 16 ≤ 2 * ((n : ℝ) + 2) := by
      exact_mod_cast (show n + 16 ≤ 2 * (n + 2) by omega)
    have h1 : L ≤ Real.log (2 * ((n : ℝ) + 2)) := Real.log_le_log (by positivity) htwo
    have hsplit : Real.log (2 * ((n : ℝ) + 2)) =
        Real.log 2 + Real.log ((n : ℝ) + 2) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
    have hlt : (n : ℝ) + 2 ≤ (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (n + 2)).le
    have h2 : Real.log ((n : ℝ) + 2) ≤
        ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log ((n : ℝ) + 2)
          ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (n + 2) + 1)) :=
            Real.log_le_log (by positivity) hlt
        _ = ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) * Real.log 2 := by
            rw [Real.log_pow]
    calc L ≤ Real.log 2 + Real.log ((n : ℝ) + 2) := by rwa [hsplit] at h1
      _ ≤ Real.log 2 + ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) * Real.log 2 := by gcongr
      _ = ((Nat.log 2 (n + 2) : ℝ) + 2) * Real.log 2 := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
      _ ≤ (Nat.log 2 (n + 2) : ℝ) + 2 := by nlinarith [hlog2_lt]
  have hfloor : Nat.log 2 (n + 2) ≤ s ^ 2 + 2 * s := by
    have hlt : Nat.log 2 (n + 2) < (s + 1) ^ 2 := by
      simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (Nat.log 2 (n + 2))
    have hsq : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
    omega
  have hLsq : L ≤ (2 * (s : ℝ)) ^ 2 := by
    have hcast : L ≤ (s : ℝ) ^ 2 + 2 * s + 2 := by
      have : (Nat.log 2 (n + 2) : ℝ) + 2 ≤ (s : ℝ) ^ 2 + 2 * (s : ℝ) + 2 := by
        exact_mod_cast (show Nat.log 2 (n + 2) + 2 ≤ s ^ 2 + 2 * s + 2 by omega)
      linarith
    have hquad : (s : ℝ) ^ 2 + 2 * s + 2 ≤ 4 * (s : ℝ) ^ 2 := by
      have hs : (2 : ℝ) ≤ s := by exact_mod_cast hs2
      nlinarith
    have : (2 * (s : ℝ)) ^ 2 = 4 * (s : ℝ) ^ 2 := by ring
    linarith
  have hsqrt : Real.sqrt L ≤ 2 * s :=
    (Real.sqrt_le_iff).2 ⟨by positivity, by simpa [mul_pow] using hLsq⟩
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hsqrtpos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hmul : ((n + 2 : ℕ) : ℝ) * Real.sqrt L ≤ 8 * (n : ℝ) * s := by
    have hfour : ((n + 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
      exact_mod_cast (show n + 2 ≤ 4 * n by omega)
    calc ((n + 2 : ℕ) : ℝ) * Real.sqrt L
        ≤ ((n + 2 : ℕ) : ℝ) * (2 * s) :=
          mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg _)
      _ ≤ (4 * (n : ℝ)) * (2 * s) := by gcongr
      _ = 8 * (n : ℝ) * s := by ring
  calc ((n + 2 : ℕ) : ℝ) / s
      ≤ 8 * (n : ℝ) / Real.sqrt L := by
        rw [div_le_div_iff₀ hspos hsqrtpos]
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    _ = 8 * boundedDensityExponent n := by
        simp only [boundedDensityExponent, L]
        exact mul_div_assoc (8 : ℝ) (n : ℝ) _

/-- A linear number of literal occurrences has quotient `O_B(boundedDensityExponent n)`. -/
theorem occurrences_div_le_boundedDensityExponent {B n N : ℕ} (hn : 20 ≤ n)
    (hN : N ≤ B * n) :
    ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) ≤
      ((128 * (B + 1) : ℕ) : ℝ) * boundedDensityExponent n := by
  have hm2 : 2 ≤ N + 2 := by omega
  have hM : N + 2 ≤ (B + 1) * n + 2 :=
    (Nat.add_le_add_right hN 2).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.le_succ B)) 2)
  have hdiv := div_sqrt_log_le_of_le hm2 hM
  have hdouble : (B + 1) * n + 2 ≤ 2 * ((B + 1) * n) := by
    have ha : 2 ≤ (B + 1) * n :=
      (show 2 ≤ n by omega).trans (Nat.le_mul_of_pos_left n (by omega : 0 < B + 1))
    exact (Nat.add_le_add_left ha ((B + 1) * n)).trans_eq (Nat.two_mul _).symm
  have hlogmono : Nat.sqrt (Nat.log 2 (n + 2)) ≤
      Nat.sqrt (Nat.log 2 ((B + 1) * n + 2)) :=
    Nat.sqrt_le_sqrt (Nat.log_mono_right
      (Nat.add_le_add_right (Nat.le_mul_of_pos_left n (by omega : 0 < B + 1)) 2))
  have hqpos : (0 : ℝ) < Nat.sqrt (Nat.log 2 ((B + 1) * n + 2)) :=
    Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (Nat.log_pos one_lt_two (by omega : 2 ≤ (B + 1) * n + 2)))
  have hspos : (0 : ℝ) < Nat.sqrt (Nat.log 2 (n + 2)) :=
    Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (Nat.log_pos one_lt_two (by omega)))
  have hbase := add_two_div_sqrt_log_le_boundedDensityExponent hn
  have hnum : (((B + 1) * n + 2 : ℕ) : ℝ) ≤
      2 * ((B + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
    have hcast : (((B + 1) * n + 2 : ℕ) : ℝ) ≤ 2 * (((B + 1) * n : ℕ) : ℝ) := by
      exact_mod_cast hdouble
    calc (((B + 1) * n + 2 : ℕ) : ℝ)
        ≤ 2 * (((B + 1) * n : ℕ) : ℝ) := hcast
      _ = 2 * ((B + 1 : ℕ) : ℝ) * (n : ℝ) := by simp [Nat.cast_mul]; ring
      _ ≤ 2 * ((B + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
          gcongr
          omega
  have hMquot : (((B + 1) * n + 2 : ℕ) : ℝ) /
      ↑(Nat.sqrt (Nat.log 2 ((B + 1) * n + 2))) ≤
      (2 * ((B + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) /
        ↑(Nat.sqrt (Nat.log 2 (n + 2))) := by
    rw [div_le_div_iff₀ hqpos hspos]
    calc (((B + 1) * n + 2 : ℕ) : ℝ) * ↑(Nat.sqrt (Nat.log 2 (n + 2)))
        ≤ (2 * ((B + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) *
            ↑(Nat.sqrt (Nat.log 2 (n + 2))) := by gcongr
      _ ≤ (2 * ((B + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) *
            ↑(Nat.sqrt (Nat.log 2 ((B + 1) * n + 2))) := by
          gcongr
  have hsqrtN : 0 < Nat.sqrt (Nat.log 2 (N + 2)) := by
    have h1 : 1 ≤ Nat.sqrt (Nat.log 2 (N + 2)) := by
      rw [Nat.le_sqrt]
      simpa using Nat.le_log_of_pow_le one_lt_two (by omega : 2 ≤ N + 2)
    omega
  have hNle : ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) ≤
      ((N + 2 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) := by
    rw [div_le_div_iff_of_pos_right (by exact_mod_cast hsqrtN : (0 : ℝ) < _)]
    exact_mod_cast (show N + 1 ≤ N + 2 by omega)
  have hscale : (2 * ((B + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) /
      ↑(Nat.sqrt (Nat.log 2 (n + 2))) ≤
      2 * ((B + 1 : ℕ) : ℝ) * (8 * boundedDensityExponent n) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hbase (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  calc ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2)))
      ≤ (8 * (((B + 1) * n + 2 : ℕ) : ℝ)) /
          ↑(Nat.sqrt (Nat.log 2 ((B + 1) * n + 2))) := hNle.trans hdiv
    _ = 8 * ((((B + 1) * n + 2 : ℕ) : ℝ) /
          ↑(Nat.sqrt (Nat.log 2 ((B + 1) * n + 2)))) := by ring
    _ ≤ 8 * ((2 * ((B + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) /
          ↑(Nat.sqrt (Nat.log 2 (n + 2)))) :=
        mul_le_mul_of_nonneg_left hMquot (by norm_num)
    _ ≤ 8 * (2 * ((B + 1 : ℕ) : ℝ) * (8 * boundedDensityExponent n)) :=
        mul_le_mul_of_nonneg_left hscale (by norm_num)
    _ = ((128 * (B + 1) : ℕ) : ℝ) * boundedDensityExponent n := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        ring

/-- Below the clause-network threshold `n · ⌈log₂ ⌈log₂ n⌉⌉`, a linear number of literal
occurrences has quotient `O_B(sharpCountingExponent n)`. -/
theorem occurrences_div_le_sharpCountingExponent {B n N : ℕ} (hn : 20 ≤ n)
    (hN : N ≤ B * n * Nat.clog 2 (Nat.clog 2 n)) :
    ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) ≤
      ((128 * (B + 1) : ℕ) : ℝ) * sharpCountingExponent n := by
  set ν := Nat.clog 2 (Nat.clog 2 n)
  have hν : 1 ≤ ν := by
    have hlog : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 2 ≤ n)
    have hclog : 2 ≤ Nat.clog 2 n := hlog.trans (Nat.log_le_clog 2 n)
    exact Nat.succ_le_of_lt (Nat.clog_pos one_lt_two (by omega : 1 < Nat.clog 2 n))
  set M := (B + 1) * n * ν
  have hgrow : 2 ≤ n * ν :=
    (show 2 ≤ n by omega).trans ((Nat.mul_one n).symm.trans_le (Nat.mul_le_mul_left n hν))
  have hNM : N + 2 ≤ M := by
    have hstep : B * n * ν + n * ν = (B + 1) * n * ν := by ring
    calc N + 2 ≤ B * n * ν + 2 := Nat.add_le_add_right hN 2
      _ ≤ B * n * ν + n * ν := Nat.add_le_add_left hgrow _
      _ = M := hstep
  have hdiv := div_sqrt_log_le_of_le (by omega : 2 ≤ N + 2) hNM
  have hMn : n ≤ M := by
    have h1 : n ≤ (B + 1) * n := Nat.le_mul_of_pos_left n (by omega : 0 < B + 1)
    have h2 : (B + 1) * n ≤ M := Nat.le_mul_of_pos_right ((B + 1) * n) (by omega : 0 < ν)
    exact h1.trans h2
  have hlogmono : Nat.sqrt (Nat.log 2 n) ≤ Nat.sqrt (Nat.log 2 M) :=
    Nat.sqrt_le_sqrt (Nat.log_mono_right hMn)
  have hqpos : (0 : ℝ) < Nat.sqrt (Nat.log 2 M) :=
    Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (Nat.log_pos one_lt_two (by omega : 2 ≤ M)))
  have hspos : (0 : ℝ) < Nat.sqrt (Nat.log 2 n) :=
    Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (Nat.log_pos one_lt_two (by omega : 2 ≤ n)))
  have hMeq : (M : ℝ) = ((B + 1 : ℕ) : ℝ) * ((n * ν : ℕ) : ℝ) := by
    simp [M, Nat.cast_mul, mul_assoc]
  have hquot : (M : ℝ) / ↑(Nat.sqrt (Nat.log 2 M)) ≤
      ((B + 1 : ℕ) : ℝ) * (((n * ν : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n))) := by
    have hsplit : ((B + 1 : ℕ) : ℝ) * (((n * ν : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n))) =
        (((B + 1 : ℕ) : ℝ) * ((n * ν : ℕ) : ℝ)) / ↑(Nat.sqrt (Nat.log 2 n)) := by
      ring
    rw [hsplit, hMeq, div_le_div_iff₀ hqpos hspos]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlogmono)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hsharp := div_mul_clog_le_sharpCountingExponent hn
  have hNle : ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) ≤
      ((N + 2 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) := by
    have hsqrtN : 0 < Nat.sqrt (Nat.log 2 (N + 2)) :=
      Nat.sqrt_pos.mpr (Nat.log_pos one_lt_two (by omega : 2 ≤ N + 2))
    rw [div_le_div_iff_of_pos_right (by exact_mod_cast hsqrtN : (0 : ℝ) < _)]
    exact_mod_cast (show N + 1 ≤ N + 2 by omega)
  calc ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2)))
      ≤ (8 * (M : ℝ)) / ↑(Nat.sqrt (Nat.log 2 M)) := hNle.trans hdiv
    _ = 8 * ((M : ℝ) / ↑(Nat.sqrt (Nat.log 2 M))) := by ring
    _ ≤ 8 * (((B + 1 : ℕ) : ℝ) * (((n * ν : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 n)))) :=
        mul_le_mul_of_nonneg_left hquot (by norm_num)
    _ ≤ 8 * (((B + 1 : ℕ) : ℝ) * (16 * sharpCountingExponent n)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simpa [ν] using hsharp
    _ = ((128 * (B + 1) : ℕ) : ℝ) * sharpCountingExponent n := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        ring

/-- Below `2 ^ (2 ^ D)` variables, one further logarithm is at most `D + 4`. -/
theorem log_log_add_sixteen_le_of_le_two_pow {D n : ℕ} (hn : n ≤ 2 ^ (2 ^ D)) :
    Real.log (Real.log ((n : ℝ) + 16)) ≤ (D : ℝ) + 4 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 16 := by positivity
  have hlogpos : 0 < Real.log ((n : ℝ) + 16) := log_add_sixteen_pos n
  have hbound : (n : ℝ) + 16 ≤ (2 : ℝ) ^ (2 ^ D + 4) := by
    have hsum : n + 16 ≤ 2 ^ (2 ^ D) + 16 := Nat.add_le_add_right hn _
    have hmul : 2 ^ (2 ^ D) + 16 ≤ 16 * 2 ^ (2 ^ D) := by
      have h16 : 16 ≤ 15 * 2 ^ (2 ^ D) := by
        have h2 : 2 ≤ 2 ^ (2 ^ D) := by
          have hpow : 1 ≤ 2 ^ D := Nat.one_le_pow D 2 (by decide)
          exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hpow)
        calc 16 ≤ 15 * 2 := by decide
          _ ≤ 15 * 2 ^ (2 ^ D) := Nat.mul_le_mul_left _ h2
      omega
    have hpow : 16 * 2 ^ (2 ^ D) = 2 ^ (2 ^ D + 4) := by
      calc 16 * 2 ^ (2 ^ D) = 2 ^ 4 * 2 ^ (2 ^ D) := by rw [show (16 : ℕ) = 2 ^ 4 by decide]
        _ = 2 ^ (2 ^ D) * 2 ^ 4 := Nat.mul_comm _ _
        _ = 2 ^ (2 ^ D + 4) := (Nat.pow_add 2 (2 ^ D) 4).symm
    exact_mod_cast hsum.trans (hmul.trans_eq hpow)
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact (Real.log_lt_log (by positivity) (by linarith [Real.exp_one_gt_d9])).le
  have hL : Real.log ((n : ℝ) + 16) ≤ (2 ^ D + 4 : ℝ) := by
    calc Real.log ((n : ℝ) + 16)
        ≤ Real.log ((2 : ℝ) ^ (2 ^ D + 4)) := Real.log_le_log hpos hbound
      _ = ((2 ^ D + 4 : ℕ) : ℝ) * Real.log 2 := by
          rw [Real.log_pow]
      _ ≤ ((2 ^ D + 4 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = (2 ^ D + 4 : ℝ) := by simp
  have hfive : (2 : ℝ) ^ D + 4 ≤ 5 * (2 : ℝ) ^ D := by
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    linarith
  have hlog5 : Real.log 5 ≤ 2 := by
    have h5 : (5 : ℝ) ≤ Real.exp 2 := by
      have h27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsq : (27 / 10 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by gcongr
      have : (5 : ℝ) ≤ (27 / 10) ^ 2 := by norm_num
      have hexp : (Real.exp 1) ^ 2 = Real.exp 2 := by
        rw [← Real.exp_natCast_mul]
        simp
      linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h5
  have houter : Real.log ((2 : ℝ) ^ D + 4) ≤ (D : ℝ) + 2 := by
    calc Real.log ((2 : ℝ) ^ D + 4)
        ≤ Real.log (5 * (2 : ℝ) ^ D) := Real.log_le_log (by positivity) hfive
      _ = Real.log 5 + Real.log ((2 : ℝ) ^ D) := by
          rw [Real.log_mul (by norm_num) (by positivity)]
      _ = Real.log 5 + (D : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ 2 + (D : ℝ) * 1 := by
          refine add_le_add hlog5 (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _))
      _ = (D : ℝ) + 2 := by ring
  calc Real.log (Real.log ((n : ℝ) + 16))
      ≤ Real.log ((2 : ℝ) ^ D + 4) := Real.log_le_log hlogpos hL
    _ ≤ (D : ℝ) + 2 := houter
    _ ≤ (D : ℝ) + 4 := by linarith

/-- If `⌈log₂ ⌈log₂ n⌉⌉ < D`, then `n ≤ 2 ^ (2 ^ (D - 1))`. -/
theorem le_two_pow_of_clog_clog_lt {D n : ℕ} (hD : 0 < D)
    (hν : Nat.clog 2 (Nat.clog 2 n) < D) :
    n ≤ 2 ^ (2 ^ (D - 1)) := by
  have hclog : Nat.clog 2 n ≤ 2 ^ (D - 1) := by
    have hle : Nat.clog 2 (Nat.clog 2 n) ≤ D - 1 := by omega
    exact (Nat.le_pow_clog one_lt_two (Nat.clog 2 n)).trans
      (Nat.pow_le_pow_right (by decide) hle)
  exact (Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right (by decide) hclog)

/-- Below `2 ^ (2 ^ D)` variables, the arbitrary-density exponent is at most `D + 4` times the
bounded-density exponent. -/
theorem sharpCountingExponent_le_mul_boundedDensityExponent {D n : ℕ}
    (hn : n ≤ 2 ^ (2 ^ D)) :
    sharpCountingExponent n ≤ ((D : ℝ) + 4) * boundedDensityExponent n := by
  rw [sharpCountingExponent_eq_boundedDensityExponent_mul, mul_comm ((D : ℝ) + 4)]
  exact mul_le_mul_of_nonneg_left (log_log_add_sixteen_le_of_le_two_pow hn)
    (boundedDensityExponent_nonneg n)

end Cslib.Complexity.SubexponentialSAT
