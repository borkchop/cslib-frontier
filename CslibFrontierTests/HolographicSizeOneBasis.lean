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

A `module` client unfolds the exposed predicate to rebuild `!![1, 2; 1, 3]` over `ZMod 7`,
checks that the adjugate bridge sends this basis to `det = 1`, and applies the modulus theorems:
no such basis exists over `ℤ`, and none exists over `ZMod p` for a prime `p ≠ 7`.
-/

open Cslib.Holographic
open scoped Matrix

public section

/-- External unfolding of the eight exposed definitions at Valiant's basis. -/
lemma zmod_seven_basis_by_unfolding :
    IsCommonSizeOneMatchgateBasis
      (!![1, 2; 1, 3] : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  unfold IsCommonSizeOneMatchgateBasis EvenGenParity EvenRecParity equalityGenStd
    orRecognizerClear basisAdjTranspose
  refine ⟨?_, Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [Matrix.det_fin_two]; decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- `det = 1`, so `Bᵀ * basisAdjTranspose B` is the identity and the cleared recognizer is the
standard signature. -/
lemma zmod_seven_adjugate_is_identity :
    (!![1, 2; 1, 3] : Matrix (Fin 2) (Fin 2) (ZMod 7))ᵀ *
        basisAdjTranspose !![1, 2; 1, 3] =
      (1 : ZMod 7) • 1 ∧
      basisAdjTranspose (!![1, 2; 1, 3] : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
        (!![1, 2; 1, 3]ᵀ).adjugate := by
  refine ⟨?_, basisAdjTranspose_eq_adjugate _⟩
  have hmul := transpose_mul_basisAdjTranspose
    (!![1, 2; 1, 3] : Matrix (Fin 2) (Fin 2) (ZMod 7))
  have hdet : Matrix.det (!![1, 2; 1, 3] : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 1 := by
    rw [Matrix.det_fin_two]; decide
  simpa [hdet] using hmul

/-- Over `ℤ`, `7 ≠ 0`, so no common size-one basis exists. -/
lemma no_common_basis_int (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsCommonSizeOneMatchgateBasis B := by
  intro hB
  have h7 : (7 : ℤ) = 0 := seven_eq_zero_of_isCommonSizeOneMatchgateBasis hB
  omega

/-- Over `ZMod p` with `p` prime and `p ≠ 7`, no common size-one basis exists. -/
lemma no_common_basis_zmod_ne_seven {p : ℕ} (hp : Nat.Prime p) (hne : p ≠ 7)
    (B : Matrix (Fin 2) (Fin 2) (ZMod p)) : ¬ IsCommonSizeOneMatchgateBasis B := by
  intro hB
  exact hne (@eq_seven_of_isCommonSizeOneMatchgateBasis p ⟨hp⟩ B hB)

lemma no_common_basis_zmod_five (B : Matrix (Fin 2) (Fin 2) (ZMod 5)) :
    ¬ IsCommonSizeOneMatchgateBasis B :=
  no_common_basis_zmod_ne_seven Nat.prime_five (by decide) B

lemma no_common_basis_zmod_two (B : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    ¬ IsCommonSizeOneMatchgateBasis B :=
  no_common_basis_zmod_ne_seven Nat.prime_two (by decide) B
