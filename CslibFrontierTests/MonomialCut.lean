/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.MonomialCut
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# A two-bit inner product and a Boolean cancellation

`x₀ y₀ + x₁ y₁` over `ZMod 2` has communication-matrix rank `2`, with two monomial parts on
Alice's variables. `x₀ y₀ + x₀² y₀` has two parts and rank `0`: the powers agree on `{0,1}` and
cancel in characteristic two. The part counts are closed by `decide`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MonomialCut

open Cslib.Communication Cslib.BitString MvPolynomial Matrix

instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- `x₀ y₀ + x₁ y₁`. -/
noncomputable def ip : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2) :=
  X (Sum.inl 0) * X (Sum.inr 0) + X (Sum.inl 1) * X (Sum.inr 1)

private noncomputable def m0 : (Fin 2 ⊕ Fin 2) →₀ ℕ :=
  .single (Sum.inl 0) 1 + .single (Sum.inr 0) 1

private noncomputable def m1 : (Fin 2 ⊕ Fin 2) →₀ ℕ :=
  .single (Sum.inl 1) 1 + .single (Sum.inr 1) 1

private theorem ip_eq : ip = monomial m0 1 + monomial m1 1 := by
  simp only [ip, m0, m1, X, monomial_mul_monomial, one_mul]

private theorem m0_ne_m1 : m0 ≠ m1 := by
  intro h
  have := congrFun (congrArg DFunLike.coe h) (Sum.inl 0)
  simp [m0, m1, Finsupp.add_apply] at this

private theorem coeff_ip (m : (Fin 2 ⊕ Fin 2) →₀ ℕ) :
    (monomial m0 1 + monomial m1 1).coeff m =
      (monomial m0 1).coeff m + (monomial m1 1).coeff m := by
  simp

private theorem support_ip : ip.support = {m0, m1} := by
  classical
  ext m
  simp only [ip_eq, mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases h0 : m = m0 <;> by_cases h1 : m = m1
  · exact absurd (h0.symm.trans h1) m0_ne_m1
  · subst h0
    simp [coeff_monomial, h1, Ne.symm m0_ne_m1]
  · subst h1
    simp [coeff_monomial, h0, m0_ne_m1]
  · simpa [coeff_ip m, coeff_monomial, Ne.symm h0, Ne.symm h1] using ⟨h0, h1⟩

private theorem monomialPart_m0 : monomialPart m0 = .single 0 1 := by
  ext i
  fin_cases i <;> simp [monomialPart_apply, m0, Finsupp.add_apply]

private theorem monomialPart_m1 : monomialPart m1 = .single 1 1 := by
  ext i
  fin_cases i <;> simp [monomialPart_apply, m1, Finsupp.add_apply]

private theorem image_parts_ip :
    ip.support.image monomialPart = {.single (0 : Fin 2) 1, .single 1 1} := by
  classical
  ext μ
  rw [support_ip]
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rcases hm with rfl | rfl
    · exact Or.inl monomialPart_m0
    · exact Or.inr monomialPart_m1
  · rintro (rfl | rfl)
    · exact ⟨m0, Or.inl rfl, monomialPart_m0⟩
    · exact ⟨m1, Or.inr rfl, monomialPart_m1⟩

/-- The two Alice monomials differ already in the exponent of `x₀`. -/
private theorem parts_ip_ne :
    (Finsupp.single (0 : Fin 2) 1 : Fin 2 → ℕ) 0 ≠ (Finsupp.single 1 1 : Fin 2 → ℕ) 0 := by
  simp

private theorem ncard_parts_ip :
    (monomialPart '' (ip.support : Set ((Fin 2 ⊕ Fin 2) →₀ ℕ))).ncard = 2 := by
  rw [← Finset.coe_image, image_parts_ip, Set.ncard_coe_finset, Finset.card_pair_eq_two_iff]
  intro h
  exact parts_ip_ne (congrFun (congrArg DFunLike.coe h) 0)

private def rows : Fin 2 → Fin 2 → Bool := ![![true, false], ![false, true]]

private theorem submatrix_ip_eq_one :
    (polynomialMatrix ip).submatrix rows rows = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rows, cons_val_zero, cons_val_one, polynomialMatrix_apply, submatrix_apply, ip,
      eval_add, eval_mul, eval_X, bitVal_true, bitVal_false]

private theorem two_le_rank_ip : 2 ≤ (polynomialMatrix ip).rank := by
  have hsub := rank_submatrix_le (polynomialMatrix ip) rows rows
  rw [submatrix_ip_eq_one, rank_one, Fintype.card_fin] at hsub
  exact hsub

/-- The four rows are the distinct linear forms on Bob's input. -/
private theorem injective_row_ip : Function.Injective (polynomialMatrix ip).row := by
  intro a a' h
  funext i
  have hcoord (x : Fin 2 → Bool) :
      polynomialMatrix ip x (fun j => decide (j = i)) = bitVal _ (x i) := by
    fin_cases i <;> cases x 0 <;> cases x 1 <;>
      simp [polynomialMatrix_apply, ip, eval_add, eval_mul, eval_X, bitVal_true, bitVal_false]
  have := congrFun h (fun j => decide (j = i))
  rw [row_apply', row_apply', hcoord a, hcoord a'] at this
  cases ha : a i <;> cases ha' : a' i
  · rfl
  · rw [ha, ha', bitVal_false, bitVal_true] at this
    exact absurd this (by decide)
  · rw [ha, ha', bitVal_true, bitVal_false] at this
    exact absurd this (by decide)
  · rfl

private theorem ncard_rows_ip : (Set.range (polynomialMatrix ip).row).ncard = 4 := by
  rw [Set.ncard_range_of_injective injective_row_ip]
  simp

/-- `x₀ y₀ + x₁ y₁` over `ZMod 2` has rank `2`, with `2` monomial parts and `4` distinct rows. -/
theorem rank_ip :
    (polynomialMatrix ip).rank = 2 ∧
      (monomialPart '' (ip.support : Set ((Fin 2 ⊕ Fin 2) →₀ ℕ))).ncard = 2 ∧
      (Set.range (polynomialMatrix ip).row).ncard = 4 := by
  refine ⟨?_, ncard_parts_ip, ncard_rows_ip⟩
  exact le_antisymm
    ((rank_polynomialMatrix_le_ncard_monomialPart ip).trans_eq ncard_parts_ip) two_le_rank_ip

/-- The same matrix has rank at most its number of distinct rows. -/
theorem rank_ip_le_rows :
    (polynomialMatrix ip).rank ≤ (Set.range (polynomialMatrix ip).row).ncard :=
  rank_le_ncard_range_row _

/-- `x₀ y₀ + x₀² y₀`, whose two algebraic parts agree on Boolean inputs. -/
noncomputable def cancel : MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2) :=
  X (Sum.inl 0) * X (Sum.inr 0) + X (Sum.inl 0) ^ 2 * X (Sum.inr 0)

private noncomputable def c1 : (Fin 1 ⊕ Fin 1) →₀ ℕ :=
  .single (Sum.inl 0) 1 + .single (Sum.inr 0) 1

private noncomputable def c2 : (Fin 1 ⊕ Fin 1) →₀ ℕ :=
  .single (Sum.inl 0) 2 + .single (Sum.inr 0) 1

private theorem cancel_eq : cancel = monomial c1 1 + monomial c2 1 := by
  rw [cancel, c1, c2, X_pow_eq_monomial]
  simp [X, monomial_mul_monomial]

private theorem c1_ne_c2 : c1 ≠ c2 := by
  intro h
  have := congrFun (congrArg DFunLike.coe h) (Sum.inl 0)
  simp [c1, c2, Finsupp.add_apply] at this

private theorem coeff_cancel (m : (Fin 1 ⊕ Fin 1) →₀ ℕ) :
    (monomial c1 1 + monomial c2 1).coeff m =
      (monomial c1 1).coeff m + (monomial c2 1).coeff m := by
  simp

private theorem support_cancel : cancel.support = {c1, c2} := by
  classical
  ext m
  simp only [cancel_eq, mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : m = c1 <;> by_cases h2 : m = c2
  · exact absurd (h1.symm.trans h2) c1_ne_c2
  · subst h1
    simp [coeff_monomial, h2, Ne.symm c1_ne_c2]
  · subst h2
    simp [coeff_monomial, h1, c1_ne_c2]
  · simpa [coeff_cancel m, coeff_monomial, Ne.symm h1, Ne.symm h2] using ⟨h1, h2⟩

private theorem ncard_parts_cancel :
    (monomialPart '' (cancel.support : Set ((Fin 1 ⊕ Fin 1) →₀ ℕ))).ncard = 2 := by
  classical
  have h1 : monomialPart c1 = .single 0 1 := by
    apply Finsupp.ext
    intro j
    fin_cases j
    simp [monomialPart_apply, c1, Finsupp.add_apply]
  have h2 : monomialPart c2 = .single 0 2 := by
    apply Finsupp.ext
    intro j
    fin_cases j
    simp [monomialPart_apply, c2, Finsupp.add_apply]
  have himage : cancel.support.image monomialPart = {.single (0 : Fin 1) 1, .single 0 2} := by
    ext μ
    rw [support_cancel]
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases hm with rfl | rfl
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (rfl | rfl)
      · exact ⟨c1, Or.inl rfl, h1⟩
      · exact ⟨c2, Or.inr rfl, h2⟩
  rw [← Finset.coe_image, himage, Set.ncard_coe_finset, Finset.card_pair_eq_two_iff]
  intro h
  have := congrFun (congrArg DFunLike.coe h) 0
  simp at this

/-- On `{0,1}` the two parts cancel, so the matrix is zero while two parts occur. -/
theorem rank_cancel :
    (polynomialMatrix cancel).rank = 0 ∧
      (monomialPart '' (cancel.support : Set ((Fin 1 ⊕ Fin 1) →₀ ℕ))).ncard = 2 := by
  refine ⟨?_, ncard_parts_cancel⟩
  have hzero : polynomialMatrix cancel = 0 := by
    ext a b
    have hentry (u v : Bool) :
        bitVal (ZMod 2) u * bitVal (ZMod 2) v + bitVal (ZMod 2) u ^ 2 * bitVal (ZMod 2) v = 0 := by
      cases u <;> cases v <;> simp only [bitVal_true, bitVal_false] <;> decide
    simp only [polynomialMatrix_apply, Matrix.zero_apply, cancel, eval_add, eval_mul, eval_X,
      eval_pow, Sum.elim_inl, Sum.elim_inr]
    exact hentry (a 0) (b 0)
  rw [hzero, rank_zero]

end CslibFrontierTests.MonomialCut
