/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.MonomialCut
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

-- The support lemmas below are private. `linter.privateModule` warns when every constant of a
-- module is private, and `lake build --wfail` rejects that warning.
set_option linter.privateModule false

/-!
# A two-bit inner product and a Boolean cancellation

`x₀ y₀ + x₁ y₁` over `ZMod 2`, evaluated on bits, has rank `2`, two Alice exponent vectors, and
two Alice supports. `rank_bitVal_eval_le_ncard_support_comapDomain_inl` supplies the matching
upper bound. `x₀ y₀ + x₀² y₀` has two exponent vectors and one Alice support: the powers agree
on `{0, 1}` and cancel in characteristic two, so the matrix has rank `0`, strictly below the
support count.
-/

namespace CslibFrontierTests.Computability.Communication.MonomialCut

open Cslib.Communication Cslib.BitString Finset Finsupp MvPolynomial

/-- Exponent vector on the left summand. -/
private noncomputable abbrev alice {α β : Type*} (m : (α ⊕ β) →₀ ℕ) : α →₀ ℕ :=
  m.comapDomain Sum.inl Sum.inl_injective.injOn

private theorem comapDomain_inl_add {α β : Type*} (a : α) (k : ℕ) (b : β) (n : ℕ) :
    alice (single (Sum.inl a) k + single (Sum.inr b) n) = single a k := by
  ext i
  rw [alice, comapDomain_apply, Finsupp.add_apply, single_apply_left Sum.inl_injective,
    single_eq_of_ne' (show Sum.inr b ≠ Sum.inl i by intro h; cases h), add_zero]

/-- `X_a^k Y_b^n` and `X_{a'}^{k'} Y_{b'}^{n'}` differ when the left exponent vectors differ. -/
private theorem sum_single_ne_of_inl {α β : Type*} {a₁ a₂ : α} {b₁ b₂ : β} {k₁ k₂ n₁ n₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (h : ¬(a₁ = a₂ ∧ k₁ = k₂)) :
    single (Sum.inl a₁) k₁ + single (Sum.inr b₁) n₁ ≠
      single (Sum.inl a₂) k₂ + single (Sum.inr b₂) n₂ := by
  classical
  intro hEq
  have hAt := DFunLike.congr_fun hEq (Sum.inl a₁)
  rw [Finsupp.add_apply, Finsupp.add_apply, single_eq_same,
    single_eq_of_ne' (show Sum.inr b₁ ≠ Sum.inl a₁ by intro h; cases h),
    single_eq_of_ne' (show Sum.inr b₂ ≠ Sum.inl a₁ by intro h; cases h),
    add_zero, add_zero, single_apply] at hAt
  by_cases ha : a₂ = a₁
  · have hk : k₁ = k₂ := by simpa [ha, Sum.inl.injEq] using hAt
    exact h ⟨ha.symm, hk⟩
  · have hk : k₁ = 0 := by simpa [ha, Sum.inl.injEq] using hAt
    exact hk₁ hk

private theorem support_sum_two {σ R : Type*} [CommSemiring R] [DecidableEq σ] {m₁ m₂ : σ →₀ ℕ}
    (hne : m₁ ≠ m₂) {c₁ c₂ : R} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (monomial m₁ c₁ + monomial m₂ c₂).support = {m₁, m₂} := by
  ext m
  have hcoeff :
      (monomial m₁ c₁ + monomial m₂ c₂).coeff m =
        (monomial m₁ c₁).coeff m + (monomial m₂ c₂).coeff m := by
    simp [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [MvPolynomial.mem_support_iff, hcoeff, coeff_monomial, coeff_monomial, mem_insert,
    mem_singleton]
  by_cases h₁ : m₁ = m <;> by_cases h₂ : m₂ = m
  · exact absurd (h₁.trans h₂.symm) hne
  · simp [h₁, h₂, hc₁]
  · simp [h₁, h₂, hc₂]
  · rw [ite_eq_right h₁, ite_eq_right h₂, add_zero]
    constructor
    · intro hzero
      exact absurd rfl hzero
    · rintro (hm | hm)
      · exact False.elim (h₁ hm.symm)
      · exact False.elim (h₂ hm.symm)

private theorem ncard_image_pair {α β : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    {f : α → β} (hs : s = {a, b}) (hf : f a ≠ f b) : (f '' (s : Set α)).ncard = 2 := by
  rw [hs, Finset.coe_insert, Finset.coe_singleton, Set.image_pair,
    Set.ncard_insert_of_notMem (by simpa using hf), Set.ncard_singleton]

private theorem ncard_image_const {α β : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    {f : α → β} {c : β} (hs : s = {a, b}) (ha : f a = c) (hb : f b = c) :
    (f '' (s : Set α)).ncard = 1 := by
  rw [hs, Finset.coe_insert, Finset.coe_singleton, Set.image_pair, ha, hb]
  simp

-- `x₀ y₀ + x₁ y₁` over `ZMod 2` has rank `2`, with two Alice exponent vectors and two
-- Alice supports.
example :
    let ip : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 2) :=
      X (Sum.inl 0) * X (Sum.inr 0) + X (Sum.inl 1) * X (Sum.inr 1)
    let ipMatrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) (ZMod 2) :=
      Matrix.of fun a b =>
        ip.eval (Sum.elim (fun i => bitVal (ZMod 2) (a i)) (fun j => bitVal (ZMod 2) (b j)))
    ipMatrix.rank = 2 ∧
      ((fun m : (Fin 2 ⊕ Fin 2) →₀ ℕ => m.comapDomain Sum.inl Sum.inl_injective.injOn) ''
        (ip.support : Set ((Fin 2 ⊕ Fin 2) →₀ ℕ))).ncard = 2 ∧
      ((fun m : (Fin 2 ⊕ Fin 2) →₀ ℕ =>
          (m.comapDomain Sum.inl Sum.inl_injective.injOn).support) ''
        (ip.support : Set ((Fin 2 ⊕ Fin 2) →₀ ℕ))).ncard = 2 := by
  intro ip ipMatrix
  let m0 : (Fin 2 ⊕ Fin 2) →₀ ℕ := .single (Sum.inl 0) 1 + .single (Sum.inr 0) 1
  let m1 : (Fin 2 ⊕ Fin 2) →₀ ℕ := .single (Sum.inl 1) 1 + .single (Sum.inr 1) 1
  have hip : ip = monomial m0 1 + monomial m1 1 := by
    simp only [ip, m0, m1, X, monomial_mul_monomial, one_mul]
  have hsupIp : ip.support = {m0, m1} := by
    rw [hip]
    exact support_sum_two
      (sum_single_ne_of_inl one_ne_zero (by decide : ¬((0 : Fin 2) = 1 ∧ 1 = 1)))
      one_ne_zero one_ne_zero
  have hne : alice m0 ≠ alice m1 := by
    unfold m0 m1
    rw [comapDomain_inl_add, comapDomain_inl_add]
    intro h
    have := DFunLike.congr_fun h 0
    rw [single_eq_same, single_eq_of_ne' (by decide : (1 : Fin 2) ≠ 0)] at this
    exact absurd this (by decide)
  have hexp :
      ((fun m : (Fin 2 ⊕ Fin 2) →₀ ℕ => m.comapDomain Sum.inl Sum.inl_injective.injOn) ''
        (ip.support : Set _)).ncard = 2 :=
    ncard_image_pair hsupIp hne
  have h0 : (alice m0).support = {0} := by
    unfold m0
    rw [comapDomain_inl_add, support_single _ one_ne_zero]
  have h1 : (alice m1).support = {1} := by
    unfold m1
    rw [comapDomain_inl_add, support_single _ one_ne_zero]
  have hneS : (alice m0).support ≠ (alice m1).support := by
    rw [h0, h1]
    intro h
    exact absurd (singleton_injective h) (by decide : (0 : Fin 2) ≠ 1)
  have hsup :
      ((fun m : (Fin 2 ⊕ Fin 2) →₀ ℕ =>
          (m.comapDomain Sum.inl Sum.inl_injective.injOn).support) ''
        (ip.support : Set _)).ncard = 2 :=
    ncard_image_pair hsupIp hneS
  have hlower : 2 ≤ ipMatrix.rank := by
    let rows : Fin 2 → Fin 2 → Bool := ![![true, false], ![false, true]]
    have hsub : (ipMatrix.submatrix rows rows).rank ≤ ipMatrix.rank :=
      Matrix.rank_submatrix_le ipMatrix rows rows
    have hone : ipMatrix.submatrix rows rows = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ipMatrix, rows, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.submatrix_apply,
          Matrix.of_apply, ip, eval_add, eval_mul, eval_X, bitVal_true, bitVal_false,
          Sum.elim_inl, Sum.elim_inr]
    rw [hone, Matrix.rank_one, Fintype.card_fin] at hsub
    exact hsub
  have hupper :=
    rank_bitVal_eval_le_ncard_support_comapDomain_inl
      (X := Fin 2 → Bool) (Y := Fin 2 → Bool) ip (fun a => a)
      (fun b => fun j => bitVal (ZMod 2) (b j))
  exact ⟨le_antisymm (by simpa [ipMatrix] using hupper.trans_eq hsup) hlower, hexp, hsup⟩

-- On `{0, 1}` the two monomials cancel, so the rank is `0` while two exponent vectors and one
-- Alice support occur. The support bound still applies, and the rank is strictly smaller.
example :
    let cancel : MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2) :=
      X (Sum.inl 0) * X (Sum.inr 0) + X (Sum.inl 0) ^ 2 * X (Sum.inr 0)
    let cancelMatrix : Matrix (Fin 1 → Bool) (Fin 1 → Bool) (ZMod 2) :=
      Matrix.of fun a b =>
        cancel.eval (Sum.elim (fun i => bitVal (ZMod 2) (a i)) (fun j => bitVal (ZMod 2) (b j)))
    cancelMatrix.rank = 0 ∧
      ((fun m : (Fin 1 ⊕ Fin 1) →₀ ℕ => m.comapDomain Sum.inl Sum.inl_injective.injOn) ''
        (cancel.support : Set ((Fin 1 ⊕ Fin 1) →₀ ℕ))).ncard = 2 ∧
      ((fun m : (Fin 1 ⊕ Fin 1) →₀ ℕ =>
          (m.comapDomain Sum.inl Sum.inl_injective.injOn).support) ''
        (cancel.support : Set ((Fin 1 ⊕ Fin 1) →₀ ℕ))).ncard = 1 ∧
      cancelMatrix.rank ≤
        ((fun m : (Fin 1 ⊕ Fin 1) →₀ ℕ =>
            (m.comapDomain Sum.inl Sum.inl_injective.injOn).support) ''
          (cancel.support : Set ((Fin 1 ⊕ Fin 1) →₀ ℕ))).ncard := by
  intro cancel cancelMatrix
  let c1 : (Fin 1 ⊕ Fin 1) →₀ ℕ := .single (Sum.inl 0) 1 + .single (Sum.inr 0) 1
  let c2 : (Fin 1 ⊕ Fin 1) →₀ ℕ := .single (Sum.inl 0) 2 + .single (Sum.inr 0) 1
  have hc : cancel = monomial c1 1 + monomial c2 1 := by
    unfold cancel c1 c2
    rw [X_pow_eq_monomial]
    simp [X, monomial_mul_monomial]
  have hsupC : cancel.support = {c1, c2} := by
    rw [hc]
    exact support_sum_two
      (sum_single_ne_of_inl one_ne_zero (by decide : ¬((0 : Fin 1) = 0 ∧ (1 : ℕ) = 2)))
      one_ne_zero one_ne_zero
  have hne : alice c1 ≠ alice c2 := by
    unfold c1 c2
    rw [comapDomain_inl_add, comapDomain_inl_add]
    intro h
    have := DFunLike.congr_fun h 0
    rw [single_eq_same, single_eq_same] at this
    exact absurd this (by decide)
  have hexp :
      ((fun m : (Fin 1 ⊕ Fin 1) →₀ ℕ => m.comapDomain Sum.inl Sum.inl_injective.injOn) ''
        (cancel.support : Set _)).ncard = 2 :=
    ncard_image_pair hsupC hne
  have h0 : (alice c1).support = {(0 : Fin 1)} := by
    unfold c1
    rw [comapDomain_inl_add, support_single _ one_ne_zero]
  have h2 : (alice c2).support = {(0 : Fin 1)} := by
    unfold c2
    rw [comapDomain_inl_add, support_single _ (by decide : (2 : ℕ) ≠ 0)]
  have hsup :
      ((fun m : (Fin 1 ⊕ Fin 1) →₀ ℕ =>
          (m.comapDomain Sum.inl Sum.inl_injective.injOn).support) ''
        (cancel.support : Set _)).ncard = 1 :=
    ncard_image_const hsupC h0 h2
  have hzero : cancelMatrix = 0 := by
    ext a b
    simp only [cancelMatrix, Matrix.of_apply, Matrix.zero_apply, cancel, eval_add, eval_mul,
      eval_pow, eval_X, Sum.elim_inl, Sum.elim_inr]
    cases a 0 <;> cases b 0 <;> simp only [bitVal_true, bitVal_false] <;> decide
  refine ⟨?_, hexp, hsup, ?_⟩
  · rw [hzero, Matrix.rank_zero]
  · simpa [cancelMatrix] using
      rank_bitVal_eval_le_ncard_support_comapDomain_inl
        (X := Fin 1 → Bool) (Y := Fin 1 → Bool) cancel (fun a => a)
        (fun b => fun j => bitVal (ZMod 2) (b j))

-- A constant non-bit value on `β`, over `ℤ`, is in the scope of the support bound.
example (p : MvPolynomial (Fin 1 ⊕ Fin 1) ℤ) :
    (Matrix.of fun (a : Fin 1 → Bool) (_ : Fin 1) =>
        p.eval (Sum.elim (fun i => bitVal ℤ (a i)) (fun _ => (2 : ℤ)))).rank ≤
      ((fun m : (Fin 1 ⊕ Fin 1) →₀ ℕ =>
          (m.comapDomain Sum.inl Sum.inl_injective.injOn).support) ''
        (p.support : Set ((Fin 1 ⊕ Fin 1) →₀ ℕ))).ncard :=
  rank_bitVal_eval_le_ncard_support_comapDomain_inl (Y := Fin 1) p (fun a => a) (fun _ _ => (2 : ℤ))

end CslibFrontierTests.Computability.Communication.MonomialCut
