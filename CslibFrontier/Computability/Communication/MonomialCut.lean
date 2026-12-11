/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of a polynomial across a split of its variables

The matrix with entry `p.eval (Sum.elim (x a) (y b))` factors as a product whose middle index is
the set of exponent vectors of `p` on the variables `α`. Over a commutative semiring with the
strong rank condition, its rank is therefore at most the number of those vectors
(`rank_eval_le_ncard_comapDomain_inl`). Evaluation multiplies only over the finite support of each
monomial (`MvPolynomial.eval_eq`), so `α` and `β` need not be finite, and the row index need not
be finite.

When every entry is read from a bit, `bitVal b ^ k = bitVal b` for `k ≥ 1`, so vectors with the
same support on `α` give the same row factor. The rank is then at most the number of distinct
supports (`rank_bitVal_eval_le_ncard_aliceSupport`). That count is at most the number of exponent
vectors, and it can be strictly smaller.

To our knowledge these bounds are not a numbered theorem of a cited source. They are the
factorization above together with `Matrix.rank_mul_le_left` and `Matrix.rank_le_card_width`.
Neither bound assumes a degree restriction, so both apply in particular to multilinear
polynomials. Neither claims that the rank equals the count: grouped coefficients can cancel.
The communication matrix of a Boolean function is `Cslib.Communication.communicationMatrix`.
This file makes no running-time claim.

## Main results

* `Cslib.Communication.rank_eval_le_ncard_comapDomain_inl`: the rank is at most the number of
  distinct exponent vectors on `α`.
* `Cslib.Communication.rank_bitVal_eval_le_ncard_aliceSupport`: on bits read as `0` and `1`, the
  rank is at most the number of distinct supports of those vectors.
-/

public section

namespace Cslib.Communication

open Finset Finsupp Matrix MvPolynomial Cslib.BitString

variable {α β F : Type*}

/-- Exponent vector of a monomial on the `α` summand. -/
private noncomputable abbrev aliceExponent (m : (α ⊕ β) →₀ ℕ) : α →₀ ℕ :=
  m.comapDomain Sum.inl Sum.inl_injective.injOn

/-- Exponent vector of a monomial on the `β` summand. -/
private noncomputable abbrev bobExponent (m : (α ⊕ β) →₀ ℕ) : β →₀ ℕ :=
  m.comapDomain Sum.inr Sum.inr_injective.injOn

variable [CommSemiring F]

private theorem prod_eval_eq_alice_mul_bob (x : α → F) (y : β → F) (m : (α ⊕ β) →₀ ℕ) :
    (∏ i ∈ m.support, Sum.elim x y i ^ m i) =
      (∏ a ∈ (aliceExponent m).support, x a ^ aliceExponent m a) *
        ∏ b ∈ (bobExponent m).support, y b ^ bobExponent m b := by
  simpa [Finsupp.prod, Sum.elim_inl, Sum.elim_inr] using
    prod_sumElim (aliceExponent m) (bobExponent m) fun i k => Sum.elim x y i ^ k

open Classical in
/-- Evaluation at `Sum.elim x y` groups by the exponent vector on `α`. -/
private theorem eval_sum_elim_eq_sum_alice (p : MvPolynomial (α ⊕ β) F) (x : α → F) (y : β → F) :
    p.eval (Sum.elim x y) =
      ∑ μ ∈ p.support.image aliceExponent,
        (∏ a ∈ μ.support, x a ^ μ a) *
          ∑ m ∈ p.support with aliceExponent m = μ,
            p.coeff m * ∏ b ∈ (bobExponent m).support, y b ^ bobExponent m b := by
  classical
  rw [eval_eq]
  have hrewrite :
      ∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, Sum.elim x y i ^ m i =
        ∑ m ∈ p.support,
          (∏ a ∈ (aliceExponent m).support, x a ^ aliceExponent m a) *
            (p.coeff m * ∏ b ∈ (bobExponent m).support, y b ^ bobExponent m b) := by
    refine sum_congr rfl fun m _ => ?_
    rw [prod_eval_eq_alice_mul_bob, mul_left_comm]
  rw [hrewrite, ← sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem aliceExponent hm)]
  refine sum_congr rfl fun μ _ => ?_
  have hpull :
      ∑ m ∈ p.support with aliceExponent m = μ,
          (∏ a ∈ (aliceExponent m).support, x a ^ aliceExponent m a) *
            (p.coeff m * ∏ b ∈ (bobExponent m).support, y b ^ bobExponent m b) =
        ∑ m ∈ p.support with aliceExponent m = μ,
          (∏ a ∈ μ.support, x a ^ μ a) *
            (p.coeff m * ∏ b ∈ (bobExponent m).support, y b ^ bobExponent m b) := by
    refine sum_congr rfl fun m hm => ?_
    rw [(mem_filter.mp hm).2]
  rw [hpull, ← Finset.mul_sum]

/-- On bits, `v ^ k = v` for `k ≠ 0`. -/
private theorem bitVal_pow_ne_zero (b : Bool) {k : ℕ} (hk : k ≠ 0) :
    bitVal F b ^ k = bitVal F b := by
  cases b with
  | false =>
    simp only [bitVal_false]
    exact zero_pow hk
  | true => simp [bitVal_true]

private theorem prod_bitVal_pow_eq (x : α → Bool) (μ : α →₀ ℕ) :
    (∏ a ∈ μ.support, bitVal F (x a) ^ μ a) = ∏ a ∈ μ.support, bitVal F (x a) := by
  refine prod_congr rfl fun a ha => ?_
  exact bitVal_pow_ne_zero (x a) (mem_support_iff.mp ha)

open Classical in
/-- On `0`/`1` inputs the same sum groups by the support of the `α` exponent vector. -/
private theorem eval_bitVal_eq_sum_support (p : MvPolynomial (α ⊕ β) F) (x : α → Bool)
    (y : β → Bool) :
    p.eval (Sum.elim (fun i => bitVal F (x i)) (fun j => bitVal F (y j))) =
      ∑ S ∈ p.support.image fun m => (aliceExponent m).support,
        (∏ a ∈ S, bitVal F (x a)) *
          ∑ m ∈ p.support with (aliceExponent m).support = S,
            p.coeff m * ∏ b ∈ (bobExponent m).support,
              bitVal F (y b) ^ bobExponent m b := by
  rw [eval_sum_elim_eq_sum_alice]
  simp_rw [prod_bitVal_pow_eq]
  have hmaps : ∀ μ ∈ p.support.image aliceExponent,
      μ.support ∈ p.support.image fun m => (aliceExponent m).support := by
    intro μ hμ
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hμ
    exact mem_image_of_mem (fun n => (aliceExponent n).support) hm
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun S _ => ?_
  have hpow :
      ∑ μ ∈ p.support.image aliceExponent with μ.support = S,
          (∏ a ∈ μ.support, bitVal F (x a)) *
            ∑ m ∈ p.support with aliceExponent m = μ,
              p.coeff m * ∏ b ∈ (bobExponent m).support, bitVal F (y b) =
        ∑ μ ∈ p.support.image aliceExponent with μ.support = S,
          (∏ a ∈ S, bitVal F (x a)) *
            ∑ m ∈ p.support with aliceExponent m = μ,
              p.coeff m * ∏ b ∈ (bobExponent m).support, bitVal F (y b) := by
    refine sum_congr rfl fun μ hμ => ?_
    rw [(mem_filter.mp hμ).2]
  rw [hpow, ← Finset.mul_sum]
  refine congrArg (fun z => (∏ a ∈ S, bitVal F (x a)) * z) ?_
  have hmem : ∀ m ∈ p.support.filter fun m => (aliceExponent m).support = S,
      aliceExponent m ∈ (p.support.image aliceExponent).filter fun μ => μ.support = S := by
    intro m hm
    obtain ⟨hm, hS⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_image_of_mem aliceExponent hm, hS⟩
  have hslice : ∀ μ ∈ (p.support.image aliceExponent).filter fun ν => ν.support = S,
      ∑ m ∈ p.support with aliceExponent m = μ,
          p.coeff m * ∏ b ∈ (bobExponent m).support, bitVal F (y b) =
        ∑ m ∈ p.support.filter fun m => (aliceExponent m).support = S with aliceExponent m = μ,
          p.coeff m * ∏ b ∈ (bobExponent m).support, bitVal F (y b) := by
    intro μ hμ
    refine sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [mem_filter] at hμ ⊢
    constructor
    · intro ⟨hm, hμeq⟩
      exact ⟨⟨hm, by rw [hμeq]; exact hμ.2⟩, hμeq⟩
    · intro ⟨⟨hm, _⟩, hμeq⟩
      exact ⟨hm, hμeq⟩
  rw [show ∑ μ ∈ (p.support.image aliceExponent).filter fun ν => ν.support = S,
        ∑ m ∈ p.support with aliceExponent m = μ,
          p.coeff m * ∏ b ∈ (bobExponent m).support, bitVal F (y b) =
      ∑ μ ∈ (p.support.image aliceExponent).filter fun ν => ν.support = S,
        ∑ m ∈ p.support.filter fun m => (aliceExponent m).support = S with aliceExponent m = μ,
          p.coeff m * ∏ b ∈ (bobExponent m).support, bitVal F (y b) from
    sum_congr rfl hslice]
  exact sum_fiberwise_of_maps_to hmem fun m =>
    p.coeff m * ∏ b ∈ (bobExponent m).support, bitVal F (y b)

variable {X Y : Type*} [StrongRankCondition F] [Finite Y]

private theorem rank_le_card_of_eq_mul {ι : Type*} {parts : Finset ι} {A : Matrix X Y F}
    {U : Matrix X parts F} {V : Matrix parts Y F} (hAV : A = U * V) : A.rank ≤ parts.card := by
  rw [hAV]
  exact (Matrix.rank_mul_le_left U V).trans
    ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_coe parts))

/-- The rank of `(a, b) ↦ p.eval (Sum.elim (x a) (y b))` is at most the number of distinct
exponent vectors of `p` on `α`.

The matrix equals `U * V`, with columns of `U` indexed by those vectors, so the bound is
`Matrix.rank_mul_le_left` followed by `Matrix.rank_le_card_width`. The row index `X` and the
variable types `α` and `β` need not be finite. -/
theorem rank_eval_le_ncard_comapDomain_inl (p : MvPolynomial (α ⊕ β) F) (x : X → α → F)
    (y : Y → β → F) :
    (of fun a b => p.eval (Sum.elim (x a) (y b))).rank ≤
      ((fun m => m.comapDomain Sum.inl Sum.inl_injective.injOn) ''
        (p.support : Set ((α ⊕ β) →₀ ℕ))).ncard := by
  classical
  let parts := p.support.image aliceExponent
  let U : Matrix X parts F :=
    of fun a μ => ∏ i ∈ μ.val.support, x a i ^ μ.val i
  let V : Matrix parts Y F :=
    of fun μ b =>
      ∑ m ∈ p.support with aliceExponent m = μ.val,
        p.coeff m * ∏ j ∈ (bobExponent m).support, y b j ^ bobExponent m j
  have hUV : of (fun a b => p.eval (Sum.elim (x a) (y b))) = U * V := by
    ext a b
    rw [Matrix.of_apply, Matrix.mul_apply]
    simp only [U, V, Matrix.of_apply]
    rw [eval_sum_elim_eq_sum_alice]
    exact (sum_coe_sort parts fun μ =>
      (∏ i ∈ μ.support, x a i ^ μ i) *
        ∑ m ∈ p.support with aliceExponent m = μ,
          p.coeff m * ∏ j ∈ (bobExponent m).support, y b j ^ bobExponent m j).symm
  calc (of fun a b => p.eval (Sum.elim (x a) (y b))).rank
      ≤ parts.card := rank_le_card_of_eq_mul hUV
    _ = (↑parts : Set (α →₀ ℕ)).ncard := by rw [Set.ncard_coe_finset]
    _ = ((fun m => m.comapDomain Sum.inl Sum.inl_injective.injOn) ''
          (p.support : Set ((α ⊕ β) →₀ ℕ))).ncard := by
        rw [coe_image]

/-- On inputs read as `0` and `1`, the same rank is at most the number of distinct supports of
the exponent vectors on `α`.

Positive powers do not change a bit (`bitVal b ^ k = bitVal b` for `k ≥ 1`), so the row factor
of a vector depends only on its support. The resulting count is at most the exponent-vector
count of `rank_eval_le_ncard_comapDomain_inl`. -/
theorem rank_bitVal_eval_le_ncard_aliceSupport (p : MvPolynomial (α ⊕ β) F) (x : X → α → Bool)
    (y : Y → β → Bool) :
    (of fun a b =>
        p.eval (Sum.elim (fun i => bitVal F (x a i)) (fun j => bitVal F (y b j)))).rank ≤
      ((fun m => (m.comapDomain Sum.inl Sum.inl_injective.injOn).support) ''
        (p.support : Set ((α ⊕ β) →₀ ℕ))).ncard := by
  classical
  let supports := p.support.image fun m => (aliceExponent m).support
  let U : Matrix X supports F :=
    of fun a S => ∏ i ∈ S.val, bitVal F (x a i)
  let V : Matrix supports Y F :=
    of fun S b =>
      ∑ m ∈ p.support with (aliceExponent m).support = S.val,
        p.coeff m * ∏ j ∈ (bobExponent m).support, bitVal F (y b j) ^ bobExponent m j
  have hUV :
      of (fun a b =>
          p.eval (Sum.elim (fun i => bitVal F (x a i)) (fun j => bitVal F (y b j)))) =
        U * V := by
    ext a b
    rw [Matrix.of_apply, Matrix.mul_apply]
    simp only [U, V, Matrix.of_apply]
    rw [eval_bitVal_eq_sum_support]
    exact (sum_coe_sort supports fun S =>
      (∏ i ∈ S, bitVal F (x a i)) *
        ∑ m ∈ p.support with (aliceExponent m).support = S,
          p.coeff m * ∏ j ∈ (bobExponent m).support,
            bitVal F (y b j) ^ bobExponent m j).symm
  calc (of fun a b =>
        p.eval (Sum.elim (fun i => bitVal F (x a i)) (fun j => bitVal F (y b j)))).rank
      ≤ supports.card := rank_le_card_of_eq_mul hUV
    _ = (↑supports : Set (Finset α)).ncard := by rw [Set.ncard_coe_finset]
    _ = ((fun m => (m.comapDomain Sum.inl Sum.inl_injective.injOn).support) ''
          (p.support : Set ((α ⊕ β) →₀ ℕ))).ncard := by
        rw [coe_image]

end Cslib.Communication
