/-
Copyright (c) 2026 Samuel Schlesinger, borkchop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, borkchop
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

end Cslib.Complexity.SubexponentialSAT
