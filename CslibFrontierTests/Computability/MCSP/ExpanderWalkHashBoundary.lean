/-
Copyright (c) 2026 Samuel Schlesinger, Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dan Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.MCSP.SharpMagnification.ExpanderWalkHash
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- `log_pow` at `2 ^ 8192` and the comparisons `2 ^ 128 < 2 ^ 3980`, `2 ^ 4157 ≤ 2 ^ 8192`
-- evaluate those powers, past the default `exponentiation.threshold` of 256.
set_option exponentiation.threshold 9000

-- The witnesses use the hash API without re-exporting it, so the imports stay private.
set_option linter.privateModule false

/-!
# Boundary of the CLY22 log-squared collision factor

Regression for issue #12127. The one-sided allowance in the deleted
`mcspSquare_sharp_magnification` headline exceeded `1`. The same allowance is still above `1`
for the unconditional bridges on `main` wherever `3 * exp(-ℓ / 20480) > 1`, with
`ℓ = clyLogSqOutputLength n`: on `2 ^ 128 ≤ n < 2 ^ 3980` and again on
`2 ^ 4096 ≤ n < 2 ^ 4157`. A one-gate constant-`true` circuit witnesses that `hHard` fails for
every `S ≥ 1` on both bands.

From `n = 2 ^ 4157` onward the factor is strictly below `1`, so that constant circuit no longer
meets the `S = 1` allowance, and `exists_hard_hashedImage_of_hard_probabilisticB2_sharp` applies
to a one-sparse function once `hHard` is assumed. At `n = 2 ^ 8192` the factor is small enough
that a two-point set meets the numeric hypothesis of
`exists_hard_hashedObstruction_of_isB2Obstruction_sharp`.

These checks do not prove a circuit lower bound, and they do not build an obstruction at
`n = 2 ^ 4157`. `clyCollisionFactor_lt_one_iff` shows that `2 ^ 4157` is the least length from
which the collision factor of this formalization of Chen, Li, and Yang's log-squared hash stays
strictly below `1`. The development is part of the MIT Hardness Group's `cslib-frontier` library.
-/

namespace CslibFrontierTests.Computability.MCSP.ExpanderWalkHashBoundary

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Cslib.MCSP.SharpMagnification Cslib.MCSP.Restrictions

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
    (hε : 1 ≤ ε) : ComputesWithOneSidedError (constTrueProb n s hs) f ε :=
  computesWithOneSidedError_of_one_le _ f
    (fun x _ _ => by simpa [constTrueProb] using eval_constTrueCircuit n x) hε

private theorem errorProb_constTrue_false {n s : ℕ} (hs : 1 ≤ s) (x : BitString n) :
    errorProb (constTrueProb n s hs) (fun _ => false) x = 1 :=
  errorProb_eq_one_of_forall_ne _ _ x fun _ => by
    simp [constTrueProb, eval_constTrueCircuit]

/-- The sharp circuit size is at least `1`: it ends with `+ 1 + sizeD`. `omega` needs the quotient
named, because it otherwise treats `n / k` as an unconstrained integer. -/
private theorem one_le_sharpCircuitSize (n sizeD : ℕ) :
    1 ≤ 2 * n + n / (32 * Nat.log 2 (Nat.log 2 n)) + 1 + sizeD := by
  set q := n / (32 * Nat.log 2 (Nat.log 2 n))
  have hq : 0 ≤ q := Nat.zero_le _
  omega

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
  have hfac : 1 < 3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480) :=
    (one_lt_clyCollisionFactor_iff hn).mpr hband
  have hε : 1 ≤ (S : ℝ) * (3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hpos : 0 < 3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480) := by positivity
    nlinarith
  exact ⟨constTrueProb n _ hsize, constTrueProb_oneSided hsize f hε⟩

/-- At `n = 2 ^ 128`, `hHard` in `exists_hard_hashedImage_of_hard_probabilisticB2_sharp` is false
for every `S ≥ 1`. The circuit-size comparison is `omega`. -/
theorem sharp_hHard_false_at_two_pow_128 (S sizeD : ℕ) (hS : 1 ≤ S)
    (f : BitString (2 ^ 128) → Bool) :
    ∃ P : ProbabilisticB2Circuit (2 ^ 128)
        (2 * 2 ^ 128 + 2 ^ 128 / (32 * Nat.log 2 (Nat.log 2 (2 ^ 128))) + 1 + sizeD),
      ComputesWithOneSidedError P f
        ((S : ℝ) * (3 * Real.exp (-(clyLogSqOutputLength (2 ^ 128) : ℝ) / 20480))) :=
  exists_constTrue_oneSided_of_clyVacuousLength (Nat.le_refl _) hS
    (Or.inl (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 128 < 3980))) f

/-- At `n = 2 ^ 4157` the constant-`true` circuit's error probability `1` is not within the
`S = 1` allowance, because the collision factor is strictly less than `1`. -/
theorem not_constTrue_le_factor_at_two_pow_4157 (x : BitString (2 ^ 4157)) :
    ¬ errorProb (constTrueProb (2 ^ 4157) 1 (by decide)) (fun _ => false) x ≤
        3 * Real.exp (-(clyLogSqOutputLength (2 ^ 4157) : ℝ) / 20480) := by
  rw [errorProb_constTrue_false]
  exact not_le_of_gt (clyCollisionFactor_lt_one (Nat.le_refl _))

/-- The image bridge applies at `n = 2 ^ 4157` for a one-sparse `f` once `hHard` is assumed. -/
theorem exists_hard_hashedImage_one_at_two_pow_4157 {sizeD : ℕ}
    {f : BitString (2 ^ 4157) → Bool} (hSparse : (acceptingTables f).card ≤ 1)
    (hHard :
      have L : ℕ := Nat.log 2 (2 ^ 4157)
      have LL : ℕ := Nat.log 2 L
      have ℓ : ℕ := clyLogSqOutputLength (2 ^ 4157)
      ∀ P : ProbabilisticB2Circuit (2 ^ 4157)
          (2 * 2 ^ 4157 + 2 ^ 4157 / (32 * LL) + 1 + sizeD),
        ¬ ComputesWithOneSidedError P f
          (((1 : ℕ) : ℝ) * (3 * Real.exp (-(ℓ : ℝ) / 20480)))) :
    have L : ℕ := Nat.log 2 (2 ^ 4157)
    have LL : ℕ := Nat.log 2 L
    have ℓ : ℕ := clyLogSqOutputLength (2 ^ 4157)
    ∃ (H : AlmostUniversalHashB2 (2 ^ 4157) ℓ
        (2 * 2 ^ 4157 + 2 ^ 4157 / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
      sizeD < complexity Boolean.interpretation (single (hashedImage f H v)) := by
  refine exists_hard_hashedImage_of_hard_probabilisticB2_sharp (S := 1) ?_ hSparse hHard
  exact le_rfl

private theorem six_mul_exp_neg_80659_lt_one :
    6 * Real.exp (-((80659 : ℕ) : ℝ) / 20480) < 1 := by
  have hexp : Real.exp (-((80659 : ℕ) : ℝ) / 20480) < Real.exp (-3) := by
    rw [Real.exp_lt_exp]
    linarith
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
    pow_lt_pow_left₀ he (by norm_num) (by decide)
  have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
  have h6 : (6 : ℝ) / 2.7 ^ 3 < 1 := by norm_num
  calc
    6 * Real.exp (-((80659 : ℕ) : ℝ) / 20480) < 6 * Real.exp (-3) :=
      mul_lt_mul_of_pos_left hexp (by norm_num)
    _ = 6 / Real.exp 3 := by rw [Real.exp_neg, div_eq_mul_inv]
    _ = 6 / Real.exp 1 ^ 3 := by rw [hexp3]
    _ < 6 / 2.7 ^ 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpow
    _ < 1 := h6

/-- At `n = 2 ^ 8192`, a two-point set meets the numeric hypothesis of the obstruction bridge.
`hObs` stays a hypothesis: this check does not build an obstruction. -/
theorem exists_hard_hashedObstruction_two_point_at_two_pow_8192 {sizeD : ℕ}
    {S : Finset (BitString (2 ^ 8192))} {target : BitString (2 ^ 8192) → Bool}
    (hCard : S.card = 2)
    (hObs :
      let L : ℕ := Nat.log 2 (2 ^ 8192)
      let LL : ℕ := Nat.log 2 L
      IsB2Obstruction (2 * 2 ^ 8192 + 2 ^ 8192 / (32 * LL) + 1 + sizeD) S target) :
    let L : ℕ := Nat.log 2 (2 ^ 8192)
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := clyLogSqOutputLength (2 ^ 8192)
    ∃ (H : AlmostUniversalHashB2 (2 ^ 8192) ℓ
        (2 * 2 ^ 8192 + 2 ^ 8192 / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) (v : H.seed),
      sizeD < complexity (fullInterpretation (k := 2))
        (single (hashedObstructionTarget S target H v)) ∧
      sizeD < complexity Boolean.interpretation
        (single (hashedObstructionTarget S target H v)) := by
  refine exists_hard_hashedObstruction_of_isB2Obstruction_sharp ?_ hObs ?_
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 4157 ≤ 8192)
  · intro ℓ
    have hℓ : ℓ = 80659 := clyLogSqOutputLength_two_pow_8192
    rw [hCard, hℓ]
    refine lt_of_eq_of_lt ?_ six_mul_exp_neg_80659_lt_one
    have hcoe : ((2 * (2 - 1) : ℕ) : ℝ) = 2 := by norm_num
    rw [hcoe, ← mul_assoc]
    have h6 : (2 : ℝ) * 3 = 6 := by norm_num
    rw [h6]

end CslibFrontierTests.Computability.MCSP.ExpanderWalkHashBoundary
