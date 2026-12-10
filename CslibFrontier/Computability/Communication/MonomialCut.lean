/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank of a polynomial across a split of its variables

Alice's variables are the summand `α` and Bob's are `β`. The *communication matrix* of a
polynomial `p` over a field sends a pair of Boolean assignments to the value of `p` there, reading
`false` as `0` and `true` as `1` (`polynomialMatrix`).

Grouping the terms of `p` by the exponent vector on `α` writes this matrix as a sum of outer
products, one for each vector that occurs in the support. Each outer product has rank at most
one, so the rank is at most the number of such vectors
(`rank_polynomialMatrix_le_ncard_monomialPart`).
The same matrix, like every finite matrix, has rank at most its number of distinct rows
(`Matrix.rank_le_ncard_range_row`).

The monomial bound does not assume that `p` is multilinear. It therefore applies to every
multilinear polynomial, and also to polynomials with higher powers: a power `X i ^ k` is a
different part from `X i`, even though the two agree as functions on `{0,1}`. Cancellation on
the Boolean cube can make the inequality strict.

## Main definitions

* `Cslib.Communication.monomialPart`: the exponent vector of a monomial on the variables `α`.
* `Cslib.Communication.polynomialMatrix`: the communication matrix of a polynomial.

## Main results

* `Matrix.rank_le_ncard_range_row`: the rank is at most the number of distinct rows.
* `Cslib.Communication.rank_polynomialMatrix_le_ncard_monomialPart`: the rank is at most the
  number of distinct exponent vectors on `α` in the support.

These are linear-algebra bounds on the Boolean evaluation matrix, not a numbered theorem of a
cited source. The communication matrix of a Boolean function is
`Cslib.Communication.communicationMatrix`.
-/

public section

namespace Matrix

variable {m n K : Type*}

/-- Over a field, a matrix with finitely many rows and columns has rank at most the number of
distinct rows. The row index is finite, so `Set.ncard` is the cardinality of that set. -/
theorem rank_le_ncard_range_row [Field K] [Finite m] [Finite n] (A : Matrix m n K) :
    A.rank ≤ (Set.range A.row).ncard := by
  rw [← finrank_span_range_row]
  exact finrank_span_le_ncard _ (Set.finite_range _)

end Matrix

namespace Cslib.Communication

open Finset Matrix MvPolynomial
open Cslib.BitString

variable {α β F : Type*}

/-- The exponent vector of a monomial on the variables `α` in a split `α ⊕ β`. -/
@[expose] noncomputable def monomialPart (m : (α ⊕ β) →₀ ℕ) : α →₀ ℕ :=
  m.comapDomain Sum.inl Sum.inl_injective.injOn

@[simp] theorem monomialPart_apply (m : (α ⊕ β) →₀ ℕ) (i : α) :
    monomialPart m i = m (Sum.inl i) :=
  rfl

/-- The communication matrix of a polynomial `p` in the variables `α ⊕ β`. The entry at Alice's
assignment `a` and Bob's assignment `b` is `p` evaluated there, with `false` read as `0` and
`true` read as `1`. -/
@[expose] def polynomialMatrix [CommSemiring F] (p : MvPolynomial (α ⊕ β) F) :
    Matrix (α → Bool) (β → Bool) F :=
  of fun a b =>
    p.eval (Sum.elim (fun i => bitVal F (a i)) (fun j => bitVal F (b j)))

@[simp] theorem polynomialMatrix_apply [CommSemiring F] (p : MvPolynomial (α ⊕ β) F)
    (a : α → Bool) (b : β → Bool) :
    polynomialMatrix p a b =
      p.eval (Sum.elim (fun i => bitVal F (a i)) (fun j => bitVal F (b j))) :=
  rfl

/-- The rank of the communication matrix of `p` is at most the number of distinct exponent
vectors on the variables `α` that occur in the support of `p`.

The matrix is the sum, over those vectors `μ`, of the outer product of the monomial function of
`μ` on Alice's input with the function of Bob's input obtained by grouping the terms whose
`α`-part is `μ`. Each outer product has rank at most one (`Matrix.rank_vecMulVec_le`), and rank
is subadditive over finite sums (`Matrix.rank_finset_sum_le`).

No bound on the degree is required, so the result applies in particular to multilinear
polynomials. It does not claim that the rank equals the number of parts: distinct powers can
agree on `{0,1}`, and the grouped coefficients can cancel there. -/
theorem rank_polynomialMatrix_le_ncard_monomialPart [Finite α] [Finite β] [Field F]
    (p : MvPolynomial (α ⊕ β) F) :
    (polynomialMatrix p).rank ≤
      (monomialPart '' (p.support : Set ((α ⊕ β) →₀ ℕ))).ncard := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let parts := p.support.image monomialPart
  let env (a : α → Bool) (b : β → Bool) : (α ⊕ β) → F :=
    Sum.elim (fun i => bitVal F (a i)) (fun j => bitVal F (b j))
  let left (μ : α →₀ ℕ) (a : α → Bool) : F := ∏ i, bitVal F (a i) ^ μ i
  let right (m : (α ⊕ β) →₀ ℕ) (b : β → Bool) : F :=
    ∏ j, bitVal F (b j) ^ m (Sum.inr j)
  let grouped (μ : α →₀ ℕ) (b : β → Bool) : F :=
    ∑ m ∈ p.support with monomialPart m = μ, p.coeff m * right m b
  have hprod (a : α → Bool) (b : β → Bool) (m : (α ⊕ β) →₀ ℕ) :
      (∏ i, env a b i ^ m i) = left (monomialPart m) a * right m b := by
    rw [← univ_disjSum_univ]
    rw [prod_disjSum]
    refine congr_arg₂ (· * ·) ?_ ?_
    · refine prod_congr rfl fun i _ => ?_
      simp [env, monomialPart_apply]
    · refine prod_congr rfl fun j _ => ?_
      simp [env]
  have hentry (a : α → Bool) (b : β → Bool) :
      (∑ μ ∈ parts, vecMulVec (left μ) (grouped μ)) a b =
        ∑ μ ∈ parts, left μ a * grouped μ b := by
    simp [vecMulVec_apply]
  have hM : polynomialMatrix p = ∑ μ ∈ parts, vecMulVec (left μ) (grouped μ) := by
    ext a b
    rw [polynomialMatrix_apply, hentry]
    change p.eval (env a b) = ∑ μ ∈ parts, left μ a * grouped μ b
    rw [eval_eq']
    simp_rw [hprod]
    rw [← sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem monomialPart hm)
        (fun m => p.coeff m * (left (monomialPart m) a * right m b))]
    refine sum_congr rfl fun μ _ => ?_
    have hfactor :
        ∑ i ∈ p.support with monomialPart i = μ,
            p.coeff i * (left (monomialPart i) a * right i b) =
          ∑ i ∈ p.support with monomialPart i = μ,
            left μ a * (p.coeff i * right i b) := by
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2, mul_left_comm]
    rw [hfactor, ← Finset.mul_sum]
  have hncard : (monomialPart '' (↑p.support : Set ((α ⊕ β) →₀ ℕ))).ncard = parts.card := by
    rw [← Finset.coe_image]
    exact Set.ncard_coe_finset parts
  calc (polynomialMatrix p).rank
      ≤ ∑ μ ∈ parts, (vecMulVec (left μ) (grouped μ)).rank := by
        rw [hM]; exact rank_finset_sum_le parts _
    _ ≤ ∑ μ ∈ parts, 1 := sum_le_sum fun _ _ => rank_vecMulVec_le _ _
    _ = parts.card := by simp
    _ = (monomialPart '' (↑p.support : Set ((α ⊕ β) →₀ ℕ))).ncard := hncard.symm

end Cslib.Communication
