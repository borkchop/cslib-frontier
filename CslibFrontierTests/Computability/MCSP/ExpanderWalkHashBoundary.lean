/-
Copyright (c) 2026 Samuel Schlesinger, Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dan Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.MCSP.SharpMagnification.ExpanderWalkHash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- `log_pow` at `2 ^ 8192`, `Nat.pow_lt_pow_right` at `128 < 3980`, and the term `2 ^ 4157`
-- evaluate those powers, past the default `exponentiation.threshold` of 256.
set_option exponentiation.threshold 9000

-- The witnesses use the hash API without re-exporting it, so the imports stay private.
set_option linter.privateModule false

/-!
# Boundary of the CLY22 log-squared collision factor

Regression for issue #12127. The one-sided allowance in the deleted
`mcspSquare_sharp_magnification` headline exceeded `1`. The same allowance is still above `1`
wherever `3 * exp(-ℓ / 20480) > 1`, with `ℓ = clyLogSqOutputLength n`: on
`2 ^ 128 ≤ n < 2 ^ 3980` and again on `2 ^ 4096 ≤ n < 2 ^ 4157`. A one-gate constant-`true`
circuit meets that allowance for every `S ≥ 1` on both bands.

`2 ^ 4157` is the least length from which the factor stays strictly below `1`. At
`n = 2 ^ 4157` itself the sharp image statement is still vacuous for every `S`. For `S = 0`
the constant-`false` circuit has error `0`. For `S = 1` a `≤ 1`-sparse function has an exact
`B₂` circuit of size at most `n - 1` with error `0`. For every `S ≥ 2` the allowance exceeds
`1` and is met by the constant-`true` circuit. The statement becomes non-vacuous only for
larger `n`. `|S| = 2` is not an obstruction of this circuit size: any target on two points has
a `B₂` circuit of size at most `1`.

These checks do not prove a circuit lower bound. `one_lt_clyCollisionFactor_iff` records the
bands on which the factor exceeds `1`.
-/

namespace CslibFrontierTests.Computability.MCSP.ExpanderWalkHashBoundary

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Cslib.MCSP.SharpMagnification

private theorem log_eq_pow (k : ℕ) : Nat.log 2 (2 ^ k) = k :=
  Nat.log_pow (by decide : 1 < 2) k

private theorem clyLogSqOutputLength_eq_div {n L LL ℓ : ℕ} (hL : Nat.log 2 n = L)
    (hLL : Nat.log 2 L = LL) (hℓ : L ^ 2 / (64 * LL) = ℓ) : clyLogSqOutputLength n = ℓ := by
  simp [clyLogSqOutputLength, hL, hLL, hℓ]

/-- At the old minimum length, the log-squared output length is `36`. -/
theorem clyLogSqOutputLength_two_pow_128 : clyLogSqOutputLength (2 ^ 128) = 36 :=
  clyLogSqOutputLength_eq_div (log_eq_pow 128) (log_eq_pow 7) (by decide)

/-- At `Nat.log 2 n = 8192`, the log-squared output length is `80659`. -/
theorem clyLogSqOutputLength_two_pow_8192 : clyLogSqOutputLength (2 ^ 8192) = 80659 :=
  clyLogSqOutputLength_eq_div (log_eq_pow 8192) (log_eq_pow 13) (by decide)

private def constTrueCircuit (n : ℕ) : Circuit (fullSignature 2 Bool) n 1 :=
  Circuit.oneGate (FullOp.con true) Fin.elim0

private theorem eval_constTrueCircuit (n : ℕ) (x : BitString n) :
    (constTrueCircuit n).eval fullInterpretation x 0 = true := by
  rw [constTrueCircuit]
  rfl

private def constTrueProb (n s : ℕ) (hs : 1 ≤ s) : ProbabilisticB2Circuit n s where
  seed := Unit
  circuit := fun _ => constTrueCircuit n
  size_le := fun _ => by
    rw [constTrueCircuit]
    change 1 ≤ s
    exact hs

private theorem constTrueProb_oneSided {n s : ℕ} (hs : 1 ≤ s) (f : BitString n → Bool) {ε : ℝ}
    (hε : 1 ≤ ε) : ComputesWithOneSidedError (constTrueProb n s hs) f ε := by
  rw [computesWithOneSidedError_iff]
  refine ⟨fun x _ _ => by simpa [constTrueProb] using eval_constTrueCircuit n x,
    fun x _ => (errorProb_le_one _ f x).trans hε⟩

private theorem errorProb_constTrue_false {n s : ℕ} (hs : 1 ≤ s) (x : BitString n) :
    errorProb (constTrueProb n s hs) (fun _ => false) x = 1 :=
  errorProb_eq_one_of_forall_ne _ _ x fun _ => by
    simp [constTrueProb, eval_constTrueCircuit]

private theorem one_le_sharpCircuitSize (n sizeD : ℕ) :
    1 ≤ 2 * n + n / (32 * Nat.log 2 (Nat.log 2 n)) + 1 + sizeD :=
  Nat.le_add_right_of_le (Nat.le_add_left 1 _)

/-- On both bands where the collision factor exceeds `1`, `hHard` is false for every `S ≥ 1`. -/
theorem exists_constTrue_oneSided_of_clyVacuousLength {n sizeD S : ℕ} (hn : 2 ^ 128 ≤ n)
    (hS : 1 ≤ S) (hband : n < 2 ^ 3980 ∨ 2 ^ 4096 ≤ n ∧ n < 2 ^ 4157)
    (f : BitString n → Bool) :
    ∃ P : ProbabilisticB2Circuit n
        (2 * n + n / (32 * Nat.log 2 (Nat.log 2 n)) + 1 + sizeD),
      ComputesWithOneSidedError P f
        ((S : ℝ) * (3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480))) := by
  have hsize : 1 ≤ 2 * n + n / (32 * Nat.log 2 (Nat.log 2 n)) + 1 + sizeD :=
    one_le_sharpCircuitSize n sizeD
  have h4 : 4 ≤ n := (by decide : 4 ≤ 2 ^ 128).trans hn
  have hfac : 1 < 3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480) :=
    (one_lt_clyCollisionFactor_iff h4).mpr hband
  have hε : 1 ≤ (S : ℝ) * (3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hpos : 0 < 3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480) := by positivity
    nlinarith
  exact ⟨constTrueProb n _ hsize, constTrueProb_oneSided hsize f hε⟩

/-- At `n = 2 ^ 128`, a one-gate constant-`true` circuit meets the one-sided allowance for every
`S ≥ 1`. This length is outside the domain of
`exists_hard_hashedImage_of_hard_probabilisticB2_sharp`. -/
theorem sharp_hHard_false_at_two_pow_128 (S sizeD : ℕ) (hS : 1 ≤ S)
    (f : BitString (2 ^ 128) → Bool) :
    ∃ P : ProbabilisticB2Circuit (2 ^ 128)
        (2 * 2 ^ 128 + 2 ^ 128 / (32 * Nat.log 2 (Nat.log 2 (2 ^ 128))) + 1 + sizeD),
      ComputesWithOneSidedError P f
        ((S : ℝ) * (3 * Real.exp (-(clyLogSqOutputLength (2 ^ 128) : ℝ) / 20480))) :=
  exists_constTrue_oneSided_of_clyVacuousLength (Nat.le_refl _) hS
    (Or.inl (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 128 < 3980))) f

/-- At `n = 2 ^ 4157` the constant-`true` circuit's error probability `1` is not at most the
collision factor. The factor being less than `1` does not make the sharp magnification
hypothesis satisfiable at this length. -/
theorem not_constTrue_le_factor_at_two_pow_4157 (x : BitString (2 ^ 4157)) :
    ¬ errorProb (constTrueProb (2 ^ 4157) 1 (by decide)) (fun _ => false) x ≤
        3 * Real.exp (-(clyLogSqOutputLength (2 ^ 4157) : ℝ) / 20480) := by
  rw [errorProb_constTrue_false]
  exact not_le_of_gt (clyCollisionFactor_lt_one (Nat.le_refl _))

end CslibFrontierTests.Computability.MCSP.ExpanderWalkHashBoundary
