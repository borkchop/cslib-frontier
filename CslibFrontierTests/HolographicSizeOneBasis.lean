/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Algebra.HolographicSizeOneBasis

/-!
# Client for size-one matchgate bases

A `module` client unfolds the exposed predicate at Cai–Lu's basis `!![5, 1; 4, 1]` over `ZMod 7`
([CaiLu2011], Section 5.1, p. 51), checks `Bᵀ * (Bᵀ).adjugate = det • 1`, and applies the modulus
theorem: no such basis exists over `ℤ` or over `ZMod m` when `m` does not divide `7`.

Two failing instances: `!![1, 1; 0, 1]` over `ZMod 7` is invertible but realizes neither parity of
`=₂ [1, 0, 1]`, and `!![0, 1; 2, 0]` over `ZMod 4` has determinant `2`, a zero-divisor, so
`IsUnit B.det` fails.
-/

open Cslib.Holographic
open scoped Matrix

public section

/-- External unfolding at Cai–Lu's basis `!![5, 1; 4, 1]` ([CaiLu2011], Section 5.1, p. 51). -/
lemma zmod_seven_basis_by_unfolding :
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
lemma zmod_seven_adjugate_is_identity :
    (!![5, 1; 4, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7))ᵀ *
        (!![5, 1; 4, 1]ᵀ).adjugate =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  have hdet : Matrix.det (!![5, 1; 4, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 1 := by
    rw [Matrix.det_fin_two]
    decide
  rw [Matrix.mul_adjugate, Matrix.det_transpose, hdet, one_smul]

/-- Over `ℤ`, `7 ≠ 0`, so no such basis exists. -/
lemma no_basis_int (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsEq2Or3SizeOneMatchgateBasis B := by
  intro hB
  have h7 : (7 : ℤ) = 0 := seven_eq_zero_of_isEq2Or3SizeOneMatchgateBasis hB
  omega

/-- Over `ZMod m`, the modulus theorem forbids a basis when `m` does not divide `7`. -/
lemma no_basis_zmod_of_not_dvd {m : ℕ} (hm : ¬ m ∣ 7)
    (B : Matrix (Fin 2) (Fin 2) (ZMod m)) : ¬ IsEq2Or3SizeOneMatchgateBasis B := by
  intro hB
  exact hm (dvd_seven_of_isEq2Or3SizeOneMatchgateBasis_zmod hB)

lemma no_basis_zmod_five (B : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    ¬ IsEq2Or3SizeOneMatchgateBasis B :=
  no_basis_zmod_of_not_dvd (by decide : ¬ 5 ∣ 7) B

lemma no_basis_zmod_two (B : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    ¬ IsEq2Or3SizeOneMatchgateBasis B :=
  no_basis_zmod_of_not_dvd (by decide : ¬ 2 ∣ 7) B

/-- `!![1, 1; 0, 1]` over `ZMod 7` is invertible, and neither parity of `=₂` holds. -/
lemma not_matchgate_zmod_seven :
    ¬ IsEq2Or3SizeOneMatchgateBasis
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  intro h
  rcases h.2.1 with ⟨h01, _⟩ | ⟨h00, _⟩
  · simp only [equalityGenStd] at h01
    revert h01
    decide
  · simp only [equalityGenStd] at h00
    revert h00
    decide

/-- `!![0, 1; 2, 0]` over `ZMod 4` has determinant `2`, which is not a unit. -/
lemma not_unit_det_zmod_four :
    ¬ IsEq2Or3SizeOneMatchgateBasis
      (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 4)) := by
  intro h
  have hdet : Matrix.det (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 4)) = 2 := by
    rw [Matrix.det_fin_two]
    decide
  have hu : IsUnit (2 : ZMod 4) := by simpa [hdet] using h.1
  obtain ⟨u, hu⟩ := hu
  fin_cases u <;> revert hu <;> decide
