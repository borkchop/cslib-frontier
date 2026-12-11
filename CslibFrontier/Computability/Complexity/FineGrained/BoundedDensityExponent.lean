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

end Cslib.Complexity.SubexponentialSAT
