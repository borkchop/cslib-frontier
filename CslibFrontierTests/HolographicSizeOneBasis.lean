/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.HolographicSizeOneBasis

set_option linter.privateModule false

/-!
# Checks for the `=₂` / `OR₃` size-one basis

Cai–Lu's size-one basis `!![5, 1; 4, 1]` over `ZMod 7` ([CaiLu2011], Section 5.1, p. 51) satisfies
`EqOr3.IsEq2Or3SizeOneMatchgateBasis`, and its determinant is `1`, so
`Bᵀ * (Bᵀ).adjugate = 1`. The modulus theorem rules the predicate out over `ℤ` and over `ZMod m`
when `m` does not divide `7`.

Two failing instances: the identity over `ZMod 7` is invertible and not a matchgate basis for
`=₂ [1, 0, 1]` and `OR₃ [0, 1, 1, 1]`, and `!![0, 1; 2, 0]` over `ZMod 4` has determinant `2`,
which is not a unit.
-/

namespace CslibFrontierTests.HolographicSizeOneBasis

open Cslib.Holographic.EqOr3
open scoped Matrix

/-- Cai–Lu's basis `!![5, 1; 4, 1]` ([CaiLu2011], Section 5.1, p. 51). -/
example :
    IsEq2Or3SizeOneMatchgateBasis
      (!![5, 1; 4, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  unfold IsEq2Or3SizeOneMatchgateBasis EvenGenParity OddRecParity equalityGenStd orRecognizerClear
  refine ⟨?_, Or.inl ⟨?_, ?_⟩, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
  · have hdet : Matrix.det (!![5, 1; 4, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 1 := by
      rw [Matrix.det_fin_two]
      decide
    exact hdet ▸ isUnit_one
  · decide
  · decide
  · rw [Matrix.adjugate_fin_two, Matrix.transpose_apply]
    decide
  · rw [Matrix.adjugate_fin_two, Matrix.transpose_apply]
    decide
  · rw [Matrix.adjugate_fin_two, Matrix.transpose_apply]
    decide
  · rw [Matrix.adjugate_fin_two, Matrix.transpose_apply]
    decide

/-- `det = 1`, so `Bᵀ * (Bᵀ).adjugate` is the identity. -/
example :
    (!![5, 1; 4, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7))ᵀ *
        (!![5, 1; 4, 1]ᵀ).adjugate =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  have hdet : Matrix.det (!![5, 1; 4, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 1 := by
    rw [Matrix.det_fin_two]
    decide
  rw [Matrix.mul_adjugate, Matrix.det_transpose, hdet, one_smul]

/-- Over `ℤ`, `7 ≠ 0`, so no such basis exists. -/
example (B : Matrix (Fin 2) (Fin 2) ℤ) : ¬ IsEq2Or3SizeOneMatchgateBasis B := by
  intro hB
  have h7 : (7 : ℤ) = 0 := seven_eq_zero_of_isEq2Or3SizeOneMatchgateBasis hB
  omega

/-- Over `ZMod 5`, `5` does not divide `7`. -/
example (B : Matrix (Fin 2) (Fin 2) (ZMod 5)) : ¬ IsEq2Or3SizeOneMatchgateBasis B := by
  intro hB
  exact (by decide : ¬ 5 ∣ 7) (dvd_seven_of_isEq2Or3SizeOneMatchgateBasis_zmod hB)

/-- Over `ZMod 2`, `2` does not divide `7`. -/
example (B : Matrix (Fin 2) (Fin 2) (ZMod 2)) : ¬ IsEq2Or3SizeOneMatchgateBasis B := by
  intro hB
  exact (by decide : ¬ 2 ∣ 7) (dvd_seven_of_isEq2Or3SizeOneMatchgateBasis_zmod hB)

/-- The identity over `ZMod 7` is invertible and realizes neither recognizer parity. -/
example : ¬ IsEq2Or3SizeOneMatchgateBasis (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  intro h
  rcases h.2.2 with hre | hro
  · have h111 := hre.2.2.2
    simp only [orRecognizerClear, Matrix.adjugate_fin_two, Matrix.transpose_one] at h111
    revert h111
    decide
  · have h011 := hro.2.1
    simp only [orRecognizerClear, Matrix.adjugate_fin_two, Matrix.transpose_one] at h011
    revert h011
    decide

/-- `!![0, 1; 2, 0]` over `ZMod 4` has determinant `2`, which is not a unit. -/
example :
    ¬ IsEq2Or3SizeOneMatchgateBasis
      (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 4)) := by
  intro h
  have hdet : Matrix.det (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 2 := by
    rw [Matrix.det_fin_two]
    decide
  have hu : IsUnit (2 : ZMod 4) := by simpa [hdet] using h.1
  obtain ⟨u, hu⟩ := hu
  fin_cases u <;> revert hu <;> decide

end CslibFrontierTests.HolographicSizeOneBasis
