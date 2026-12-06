/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey

/-!
# The MacWilliams identity for binary linear codes

For a binary linear code `C ≤ 𝔽₂ⁿ` and any real `λ`, the weight sum of `C` is determined by its
dual code `C⊥ = orthogonal C`:
`∑_{x ∈ C} λ ^ |x| = |C| · ∑_{z ∈ C⊥} ((1 + λ) / 2) ^ (n - |z|) · ((1 - λ) / 2) ^ |z|`
(`Cslib.Code.sum_pow_hammingNorm_eq_card_mul_sum_orthogonal`), where `|x|` is the Hamming weight.
This is the MacWilliams identity [MacWilliams1963] in the form of a one-variable weight
enumerator; substituting `λ = y / x` and clearing denominators gives the familiar homogeneous form
`W_C(x, y) = |C| / 2 ^ n · W_{C⊥}(x + y, x - y)` [MacWilliamsSloane1977, Chapter 5, Theorem 1].

The proof is the standard Fourier argument. Pointwise, `λ ^ |x|` is a product of one-coordinate
factors, and each factor `[b = 0] + λ [b ≠ 0]` expands in the two characters of `𝔽₂`, so
`λ ^ |x| = ∑_z w(z) (-1) ^ (x ⬝ᵥ z)` with `w(z) = ((1 + λ) / 2) ^ (n - |z|) ((1 - λ) / 2) ^ |z|`.
Summing over `x ∈ C`, the character `(-1) ^ (x ⬝ᵥ z)` sums to `|C|` when `z ∈ C⊥` and to `0`
otherwise. As in `CslibFrontier/Foundations/Data/Code/CosetWeight.lean`, a binary linear code is a
`Submodule (ZMod 2) (ι → ZMod 2)`, and its dual is `Cslib.BitString.orthogonal`.

## Main results

* `Cslib.Code.sum_pow_hammingNorm_eq_card_mul_sum_orthogonal`: the MacWilliams identity.

## References

* [F. J. MacWilliams, *A theorem on the distribution of weights in a systematic code*]
  [MacWilliams1963]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], Chapter 5
-/

public section

namespace Cslib.Code

open Finset Matrix Cslib.BitString

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign of a sum in `𝔽₂` is the product of the signs. -/
private theorem neg_one_pow_val_sum' {α : Type*} (s : Finset α) (a : α → ZMod 2) :
    (-1 : ℝ) ^ (∑ i ∈ s, a i).val = ∏ i ∈ s, (-1 : ℝ) ^ (a i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, ZMod.neg_one_pow_val_add, ih]

/-- The one-coordinate expansion `[b = 0] + λ [b ≠ 0] = ∑_c w(c) (-1) ^ (b c)`. -/
private theorem ite_eq_sum_neg_one_pow (lam : ℝ) (b : ZMod 2) :
    (if b = 0 then (1 : ℝ) else lam) =
      ∑ c : ZMod 2, (if c = 0 then (1 + lam) / 2 else (1 - lam) / 2) * (-1 : ℝ) ^ (b * c).val := by
  have hs : ∀ f : ZMod 2 → ℝ, ∑ c, f c = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [hs]
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl
  · simp [h10]; ring
  · simp [h10, ZMod.val_one]; ring

/-- **Pointwise Fourier expansion of `λ ^ |x|`** over the characters of `𝔽₂ⁿ`. -/
private theorem pow_hammingNorm_eq_sum (lam : ℝ) (x : ι → ZMod 2) :
    lam ^ hammingNorm x = ∑ z : ι → ZMod 2,
      (∏ i, if z i = 0 then (1 + lam) / 2 else (1 - lam) / 2) * (-1 : ℝ) ^ (x ⬝ᵥ z).val := by
  have hL : lam ^ hammingNorm x = ∏ i, (if x i = 0 then (1 : ℝ) else lam) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rfl
  rw [hL]
  simp_rw [ite_eq_sum_neg_one_pow lam]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [dotProduct, neg_one_pow_val_sum', ← Finset.prod_mul_distrib]

/-- **Character sums over a binary linear code**: `∑_{x ∈ C} (-1) ^ (x ⬝ᵥ z)` is `|C|` when
`z ∈ C⊥` and `0` otherwise. -/
private theorem sum_neg_one_pow_val_dotProduct_mem (C : Submodule (ZMod 2) (ι → ZMod 2))
    [DecidablePred (· ∈ C)] [DecidablePred (· ∈ orthogonal C)] (z : ι → ZMod 2) :
    ∑ x ∈ univ.filter (· ∈ C), (-1 : ℝ) ^ (x ⬝ᵥ z).val =
      if z ∈ orthogonal C then ((univ.filter (· ∈ C)).card : ℝ) else 0 := by
  split_ifs with hz
  · rw [Finset.sum_congr rfl fun x hx => by
      rw [mem_orthogonal.1 hz x (Finset.mem_filter.1 hx).2, ZMod.val_zero, pow_zero]]
    simp
  · obtain ⟨x₀, hx₀, hne⟩ : ∃ x₀ ∈ C, x₀ ⬝ᵥ z ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (mem_orthogonal.2 h)
    have h1 : x₀ ⬝ᵥ z = 1 := by
      rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (x₀ ⬝ᵥ z) with h | h
      · exact absurd h hne
      · exact h
    have hshift : ∑ x ∈ univ.filter (· ∈ C), (-1 : ℝ) ^ ((x + x₀) ⬝ᵥ z).val =
        ∑ x ∈ univ.filter (· ∈ C), (-1 : ℝ) ^ (x ⬝ᵥ z).val := by
      rw [Finset.sum_subtype (p := (· ∈ C)) _ (fun _ => by simp)
          (fun x => (-1 : ℝ) ^ ((x + x₀) ⬝ᵥ z).val),
        Finset.sum_subtype (p := (· ∈ C)) _ (fun _ => by simp) (fun x => (-1 : ℝ) ^ (x ⬝ᵥ z).val)]
      exact Fintype.sum_equiv (Equiv.addRight (⟨x₀, hx₀⟩ : C)) _ _ (fun _ => rfl)
    simp_rw [add_dotProduct, ZMod.neg_one_pow_val_add, h1, ZMod.val_one, pow_one,
      ← Finset.sum_mul] at hshift
    linarith

omit [DecidableEq ι] in
/-- The product weight `∏_i ([z_i = 0] a + [z_i ≠ 0] b)` is `a ^ (n - |z|) * b ^ |z|`. -/
private theorem prod_ite_eq_pow_mul_pow (a b : ℝ) (z : ι → ZMod 2) :
    (∏ i, if z i = 0 then a else b) = a ^ (Fintype.card ι - hammingNorm z) * b ^ hammingNorm z := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => z i = 0)
  rw [Finset.card_univ] at hc
  have hn : hammingNorm z = (univ.filter fun i => ¬ z i = 0).card := rfl
  rw [hn]
  congr 2
  omega

/-- **The MacWilliams identity** [MacWilliams1963]. For a binary linear code `C ≤ 𝔽₂ⁿ` and any
real `λ`, `∑_{x ∈ C} λ ^ |x| = |C| · ∑_{z ∈ C⊥} ((1 + λ) / 2) ^ (n - |z|) · ((1 - λ) / 2) ^ |z|`,
where `C⊥ = orthogonal C` is the dual code. -/
theorem sum_pow_hammingNorm_eq_card_mul_sum_orthogonal (C : Submodule (ZMod 2) (ι → ZMod 2))
    [DecidablePred (· ∈ C)] [DecidablePred (· ∈ orthogonal C)] (lam : ℝ) :
    ∑ x ∈ univ.filter (· ∈ C), lam ^ hammingNorm x =
      (univ.filter (· ∈ C)).card * ∑ z ∈ univ.filter (· ∈ orthogonal C),
        ((1 + lam) / 2) ^ (Fintype.card ι - hammingNorm z) * ((1 - lam) / 2) ^ hammingNorm z := by
  simp_rw [pow_hammingNorm_eq_sum lam]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_neg_one_pow_val_dotProduct_mem C, prod_ite_eq_pow_mul_pow]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

end Cslib.Code
