/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.BooleanAnalysis.OrDegree
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.HessianChainRule
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Degree at most 2 does not weakly represent `OR` on 21 variables over `ZMod 6`

A step of [TardosBarrington1998], §3. That section records that the argument of the paper
makes 21 variables impossible for a quadratic weak representation of `OR` modulo 6, by
constructing sets of size at most `s₁ = 5`, `s₂ = 7` and `s₃ = 9`. The theorem here is that
step for an arbitrary index type: at most 20 coordinates.

It is not the paper's `Ω(log n)` bound, and not the ad hoc refinement in the same section
that improves the first block from 5 to 3 and the variable count from 20 to 18.

## Main definitions

* `Cslib.Circuits.Boolean.Mod6.WeaklyRepresentsOR`: the value at the origin differs from the
  value at every nonempty Boolean point.

## Main results

* `Cslib.Circuits.Boolean.Mod6.card_le_of_weakOR_mod6_deg_two`: a polynomial over `ZMod 6` of
  total degree at most 2 that weakly represents `OR` has at most 20 variables.

## References

* [G. Tardos and D. A. Mix Barrington, *A lower bound on the mod 6 degree of the OR
  function*][TardosBarrington1998]
-/

public section

namespace Cslib.Circuits.Boolean.Mod6

open Finset MvPolynomial Cslib.BitString

variable {ι : Type*} [DecidableEq ι]

/-- `P` weakly represents `OR`: its value at the origin differs from its value at every
nonempty Boolean point. The point of `V` is `1` on `V` and `0` elsewhere. -/
abbrev WeaklyRepresentsOR {κ : Type*} [DecidableEq κ] {R : Type*} [CommSemiring R]
    (P : MvPolynomial κ R) : Prop :=
  ∀ V : Finset κ, V ≠ ∅ →
    eval (fun i => if i ∈ V then (1 : R) else 0) P ≠ eval (fun _ => (0 : R)) P

/-- The Boolean point of a set, as bits in `R`. -/
private abbrev pt {R : Type*} [Zero R] [One R] (V : Finset ι) : ι → R :=
  fun i => bitVal R (decide (i ∈ V))

omit [DecidableEq ι] in
/-- In a prime field, `y ^ (p - 1)` is `0` at `0` and `1` elsewhere. -/
private lemma pow_sub_one_eq_ite {p : ℕ} [hp : Fact p.Prime] (y : ZMod p) :
    y ^ (p - 1) = if y = 0 then 0 else 1 := by
  split_ifs with hy
  · subst hy
    exact zero_pow (by
      have := hp.out.two_le
      omega)
  · exact ZMod.pow_card_sub_one_eq_one hy

omit [DecidableEq ι] in
/-- A value modulo `m * n` vanishes exactly when both Chinese-remainder components do. -/
private theorem zmod_mul_eq_zero_iff {m n : ℕ} (h : m.Coprime n)
    (x : ZMod (m * n)) :
    x = 0 ↔ (ZMod.cast x : ZMod m) = 0 ∧ (ZMod.cast x : ZMod n) = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hm, hn⟩
    apply (ZMod.chineseRemainder h).injective
    rw [map_zero]
    ext
    · simpa [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.fst_zmod_cast] using hm
    · simpa [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.snd_zmod_cast] using hn

/-- The Boolean point of `x` on the coordinates of `S`, viewed as a subset of `ι`. -/
private def liftedPoint (S : Finset ι) (x : {i // i ∈ S} → Bool) : Finset ι :=
  (univ.filter fun s : {i // i ∈ S} => x s).map ⟨Subtype.val, Subtype.val_injective⟩

omit [DecidableEq ι] in
private lemma liftedPoint_subset (S : Finset ι) (x : {i // i ∈ S} → Bool) :
    liftedPoint S x ⊆ S := by
  intro i hi
  obtain ⟨s, _, rfl⟩ := mem_map.mp hi
  exact s.property

omit [DecidableEq ι] in
private lemma mem_liftedPoint {S : Finset ι} {x : {i // i ∈ S} → Bool} {i : ι} (hi : i ∈ S) :
    i ∈ liftedPoint S x ↔ x ⟨i, hi⟩ = true := by
  constructor
  · intro hiV
    obtain ⟨s, hs, hsval⟩ := mem_map.mp hiV
    simp only [mem_filter, mem_univ, true_and] at hs
    have : s = ⟨i, hi⟩ := Subtype.ext hsval
    simpa [this] using hs
  · intro hx
    refine mem_map.mpr ⟨⟨i, hi⟩, ?_, rfl⟩
    simp [hx]

omit [DecidableEq ι] in
private lemma liftedPoint_eq_empty_iff (S : Finset ι) (x : {i // i ∈ S} → Bool) :
    liftedPoint S x = ∅ ↔ ¬ ∃ i, x i = true := by
  constructor
  · intro hempty ⟨s, hs⟩
    have : (s : ι) ∈ liftedPoint S x := by
      refine mem_map.mpr ⟨s, ?_, rfl⟩
      simp [hs]
    rw [hempty] at this
    exact notMem_empty _ this
  · intro hnone
    ext i
    constructor
    · intro hi
      obtain ⟨s, hs, rfl⟩ := mem_map.mp hi
      simp only [mem_filter, mem_univ, true_and] at hs
      exact (hnone ⟨s, hs⟩).elim
    · simp

/-- On the subcube of `S`, `1 - ∏ (1 - f^(p-1))` agrees with `OR` after the variables
outside `S` are sent to `0`. -/
private lemma eval_subcube_commonZero {p : ℕ} [Fact p.Prime] {k : ℕ}
    (S : Finset ι) (f : Fin k → MvPolynomial ι (ZMod p))
    (h : ∀ V ⊆ S, (∀ j, eval (pt V) (f j) = 0) ↔ V = ∅) :
    ∀ x : {i // i ∈ S} → Bool,
      eval (bitPoint x) (aeval (fun i => if hi : i ∈ S then X ⟨i, hi⟩ else 0)
        ((1 : MvPolynomial ι (ZMod p)) - ∏ j, (1 - (f j) ^ (p - 1)))) =
        bitVal (ZMod p) (decide (∃ i, x i = true)) := by
  classical
  let g : ι → MvPolynomial {i // i ∈ S} (ZMod p) := fun i =>
    if hi : i ∈ S then X ⟨i, hi⟩ else 0
  let indicator : MvPolynomial ι (ZMod p) := ∏ j, (1 - (f j) ^ (p - 1))
  let Q : MvPolynomial ι (ZMod p) := 1 - indicator
  intro x
  let V : Finset ι := liftedPoint S x
  have hVsub : V ⊆ S := liftedPoint_subset S x
  have hpt (i : ι) : eval (bitPoint x) (g i) = pt V i := by
    by_cases hi : i ∈ S
    · simp only [g, hi, dite_true, eval_X, bitPoint, pt, bitVal]
      cases hxi : x ⟨i, hi⟩
      · simp [hxi, mem_liftedPoint hi, V]
      · simp [hxi, mem_liftedPoint hi, V]
    · have hnot : i ∉ V := fun hiV => hi (hVsub hiV)
      simp [g, hi, pt, bitVal, hnot]
  rw [eval_aeval]
  have harg : (fun i => eval (bitPoint x) (g i)) = pt V := by
    funext i
    exact hpt i
  rw [harg]
  have hfac (j : Fin k) :
      eval (pt V) (1 - (f j) ^ (p - 1)) =
        if eval (pt V) (f j) = 0 then (1 : ZMod p) else 0 := by
    rw [eval_sub, map_one, eval_pow, pow_sub_one_eq_ite]
    split_ifs with hz
    · ring
    · ring
  have hprodEval :
      eval (pt V) indicator = if ∀ j, eval (pt V) (f j) = 0 then 1 else 0 := by
    simp only [indicator, map_prod]
    by_cases hall : ∀ j, eval (pt V) (f j) = 0
    · simp [hfac, hall]
    · obtain ⟨j0, hj0⟩ := not_forall.mp hall
      have hzero : eval (pt V) (1 - (f j0) ^ (p - 1)) = 0 := by
        simp [hfac, hj0]
      rw [prod_eq_zero (mem_univ j0) hzero]
      simp [hall]
  have hiff := h V hVsub
  have hQeval : eval (pt V) Q = if V = ∅ then 0 else 1 := by
    by_cases hall : ∀ j, eval (pt V) (f j) = 0
    · have hempty : V = ∅ := hiff.mp hall
      rw [hempty] at hprodEval hall ⊢
      simp only [Q, eval_sub, map_one, hprodEval, hall]
      simp
    · have hne : V ≠ ∅ := fun hempty => hall (hiff.mpr hempty)
      simp only [Q, eval_sub, map_one, hprodEval]
      rw [ite_eq_right hall]
      simp [hne]
  have hVempty : V = ∅ ↔ ¬ ∃ i, x i = true := liftedPoint_eq_empty_iff S x
  rw [hQeval]
  by_cases hex : ∃ i, x i = true
  · have hne : V ≠ ∅ := by
      simpa [hVempty] using hex
    simp [hne, hex, bitVal]
  · have hempty : V = ∅ := by
      simpa [hVempty] using hex
    simp [hempty, hex, bitVal]

/-- If the only Boolean point of `S` at which every `f j` vanishes is the origin, then
`|S| ≤ ∑ j, (p - 1) * (f j).totalDegree`. -/
private theorem card_le_of_commonBooleanZero {p : ℕ} [Fact p.Prime] {k : ℕ}
    (S : Finset ι) (f : Fin k → MvPolynomial ι (ZMod p))
    (h : ∀ V ⊆ S, (∀ j, eval (pt V) (f j) = 0) ↔ V = ∅) :
    S.card ≤ ∑ j : Fin k, (p - 1) * (f j).totalDegree := by
  classical
  let indicator : MvPolynomial ι (ZMod p) := ∏ j, (1 - (f j) ^ (p - 1))
  let Q : MvPolynomial ι (ZMod p) := 1 - indicator
  have hfacDeg (j : Fin k) :
      (1 - (f j) ^ (p - 1)).totalDegree ≤ (p - 1) * (f j).totalDegree := by
    total_degree
  have hprod : indicator.totalDegree ≤ ∑ j : Fin k, (p - 1) * (f j).totalDegree := by
    simpa [indicator] using
      (totalDegree_finsetProd_le (fun j (_ : j ∈ (univ : Finset (Fin k))) => hfacDeg j))
  have hQdeg : Q.totalDegree ≤ ∑ j : Fin k, (p - 1) * (f j).totalDegree := by
    have hsub := totalDegree_sub (1 : MvPolynomial ι (ZMod p)) indicator
    exact (hsub.trans (max_le (by simp) hprod))
  let g : ι → MvPolynomial {i // i ∈ S} (ZMod p) := fun i =>
    if hi : i ∈ S then X ⟨i, hi⟩ else 0
  have hg (i : ι) : (g i).totalDegree ≤ 1 := by
    total_degree
  have hdegR : (aeval g Q).totalDegree ≤ Q.totalDegree :=
    totalDegree_aeval_le hg Q
  have hOR := eval_subcube_commonZero S f h
  have hsame :
      aeval g Q = aeval (fun i => if hi : i ∈ S then X ⟨i, hi⟩ else 0)
        ((1 : MvPolynomial ι (ZMod p)) - ∏ j, (1 - (f j) ^ (p - 1))) := by
    simp [g, Q, indicator]
  have hcard := card_le_totalDegree_of_eval_eq_or (p := aeval g Q) (by
    simpa [hsame] using hOR)
  have hcoe : Fintype.card {i // i ∈ S} = S.card := Fintype.card_coe S
  rw [hcoe] at hcard
  exact hcard.trans (hdegR.trans hQdeg)

/-- A common Boolean zero on `S` exists once the degree bound is smaller than `|S|`. -/
private theorem exists_commonBooleanZero {p : ℕ} [Fact p.Prime] {k : ℕ}
    (S : Finset ι) (f : Fin k → MvPolynomial ι (ZMod p))
    (h0 : ∀ j, eval (pt (∅ : Finset ι)) (f j) = 0)
    (hcard : ∑ j : Fin k, (p - 1) * (f j).totalDegree < S.card) :
    ∃ V ⊆ S, V.Nonempty ∧ ∀ j, eval (pt V) (f j) = 0 := by
  by_contra hnone
  have hiff : ∀ V ⊆ S, (∀ j, eval (pt V) (f j) = 0) ↔ V = ∅ := by
    intro V hV
    constructor
    · intro hz
      by_contra hne
      exact hnone ⟨V, hV, nonempty_of_ne_empty hne, hz⟩
    · rintro rfl
      exact h0
  have hle := card_le_of_commonBooleanZero S f hiff
  omega

omit [DecidableEq ι] in
private lemma card_support_le_sum (s : ι →₀ ℕ) : s.support.card ≤ s.sum fun _ e => e := by
  rw [card_eq_sum_ones, Finsupp.sum]
  refine sum_le_sum fun i hi => ?_
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

private lemma support_pair {i j : ι} (hij : i ≠ j) :
    (Finsupp.single i 1 + Finsupp.single j 1 : ι →₀ ℕ).support = {i, j} := by
  ext k
  by_cases hki : k = i
  · simp [hki, hij, Finsupp.mem_support_iff, Finsupp.add_apply]
  · by_cases hkj : k = j
    · simp [hkj, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
    · simp [hki, hkj, Finsupp.mem_support_iff, Finsupp.add_apply]

private lemma support_add_single_subset (i j : ι) :
    (Finsupp.single i 1 + Finsupp.single j 1 : ι →₀ ℕ).support ⊆ ({i, j} : Finset ι) := by
  intro k hk
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at hk
  by_cases hki : i = k
  · simp [hki]
  · by_cases hkj : j = k
    · simp [hkj]
    · simp [hki, hkj] at hk

omit [DecidableEq ι] in
private lemma single_add_mem_left (i j : ι) :
    i ∈ (Finsupp.single i 1 + Finsupp.single j 1 : ι →₀ ℕ).support := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
  by_cases hij : i = j
  · simp [hij]
  · simp [Finsupp.single_eq_of_ne hij]

omit [DecidableEq ι] in
private lemma single_add_mem_right (i j : ι) :
    j ∈ (Finsupp.single i 1 + Finsupp.single j 1 : ι →₀ ℕ).support := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [Finsupp.single_eq_of_ne (Ne.symm hij), Finsupp.single_eq_same]

/-- On a `0`-`1` point, a monomial evaluates to its coefficient when its support lies in
the point, and to `0` otherwise. -/
private lemma eval_monomial_pt {R : Type*} [CommRing R] (V : Finset ι) (s : ι →₀ ℕ) (a : R) :
    eval (pt V) (monomial s a) = if s.support ⊆ V then a else 0 := by
  classical
  rw [eval_monomial, Finsupp.prod]
  by_cases hs : s.support ⊆ V
  · have hpow : ∀ i ∈ s.support, pt V i ^ s i = (1 : R) := by
      intro i hi
      have hpt : pt V i = (1 : R) := by
        simp [pt, bitVal, mem_of_subset hs hi]
      rw [hpt, one_pow]
    rw [prod_eq_one hpow, mul_one]
    simp [hs]
  · obtain ⟨i, hi, hni⟩ := not_subset.mp hs
    have hsi : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hpt : pt V i = (0 : R) := by
      simp [pt, bitVal, hni]
    rw [ite_eq_right hs, prod_eq_zero hi (by rw [hpt, zero_pow hsi]), mul_zero]

/-- Sum of the cross terms `X i X j` with `i ∈ A` and `j ∈ S`. -/
private noncomputable def crossLinear {R : Type*} [CommRing R]
    (A S : Finset ι) (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ j ∈ S, C (∑ i ∈ A, P.coeff (Finsupp.single i 1 + Finsupp.single j 1)) * X j

omit [DecidableEq ι] in
private lemma totalDegree_crossLinear {R : Type*} [CommRing R]
    (A S : Finset ι) (P : MvPolynomial ι R) :
    (crossLinear A S P).totalDegree ≤ 1 := by
  total_degree [crossLinear]

private lemma eval_crossLinear_empty {R : Type*} [CommRing R]
    (A S : Finset ι) (P : MvPolynomial ι R) :
    eval (pt (∅ : Finset ι)) (crossLinear A S P) = 0 := by
  simp [crossLinear, pt, bitVal, map_sum, eval_mul, eval_C, eval_X]

private lemma eval_crossLinear {R : Type*} [CommRing R] {A S T : Finset ι}
    (hT : T ⊆ S) (P : MvPolynomial ι R) :
    eval (pt T) (crossLinear A S P) =
      ∑ j ∈ T, ∑ i ∈ A, P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  classical
  unfold crossLinear
  rw [map_sum]
  have hzero : ∀ j ∈ S, j ∉ T →
      eval (pt T) (C (∑ i ∈ A, P.coeff (Finsupp.single i 1 + Finsupp.single j 1)) * X j) = 0 := by
    intro j _ hjt
    rw [eval_mul, eval_C, eval_X]
    simp [pt, bitVal, hjt]
  rw [← sum_subset hT hzero]
  refine sum_congr rfl fun j hj => ?_
  rw [eval_mul, eval_C, eval_X]
  simp [pt, bitVal, hj]

private lemma crossLinear_union {R : Type*} [CommRing R] {A B S : Finset ι}
    (h : Disjoint A B) (P : MvPolynomial ι R) :
    crossLinear (A ∪ B) S P = crossLinear A S P + crossLinear B S P := by
  unfold crossLinear
  simp_rw [sum_union h, map_add, add_mul, sum_add_distrib]

/-- A cross pair cannot lie entirely in `A` or entirely in `T` when those sets are disjoint. -/
private lemma crossSum_eq_zero_of_subset {R : Type*} [CommRing R] {A T : Finset ι}
    (hAT : Disjoint A T) (s : ι →₀ ℕ) (a : R)
    (hsub : s.support ⊆ A ∨ s.support ⊆ T) :
    (∑ j ∈ T, ∑ i ∈ A,
      if s = Finsupp.single i 1 + Finsupp.single j 1 then a else 0) = 0 := by
  refine sum_eq_zero fun j' hj' => sum_eq_zero fun i' hi' => ?_
  by_cases hseq : s = Finsupp.single i' 1 + Finsupp.single j' 1
  · have himem : i' ∈ s.support := by
      rw [hseq]
      exact single_add_mem_left i' j'
    have hjmem : j' ∈ s.support := by
      rw [hseq]
      exact single_add_mem_right i' j'
    rcases hsub with hA | hT
    · exact (disjoint_left.mp hAT (hA hjmem) hj').elim
    · exact (disjoint_left.mp hAT hi' (hT himem)).elim
  · simp [hseq]

/-- The monomial identity when the support lies in the switched-on block. -/
private lemma monomial_diff_subset_first {R : Type*} [CommRing R] {A T : Finset ι}
    (hAT : Disjoint A T) (s : ι →₀ ℕ) (a : R) (hAs : s.support ⊆ A) :
    eval (pt (A ∪ T)) (monomial s a) =
      eval (pt T) (monomial s a) +
        (∑ j ∈ T, ∑ i ∈ A,
          if s = Finsupp.single i 1 + Finsupp.single j 1 then a else 0) +
        (eval (pt A) (monomial s a) - eval (pt (∅ : Finset ι)) (monomial s a)) := by
  classical
  simp_rw [eval_monomial_pt]
  have hcross := crossSum_eq_zero_of_subset hAT s a (Or.inl hAs)
  by_cases hTs : s.support ⊆ T
  · have hempty : s.support = ∅ := by
      ext k
      constructor
      · intro hk
        exact (disjoint_left.mp hAT (hAs hk) (hTs hk)).elim
      · simp
    simp [hcross, hempty, empty_subset]
  · have hn0 : ¬ s.support ⊆ (∅ : Finset ι) := by
      intro hempty
      exact hTs ((subset_empty.mp hempty) ▸ empty_subset _)
    have hU : s.support ⊆ A ∪ T := hAs.trans subset_union_left
    simp [hU, hAs, hTs, hn0, hcross]

/-- The monomial identity when the support lies in the block that stays off. -/
private lemma monomial_diff_subset_second {R : Type*} [CommRing R] {A T : Finset ι}
    (hAT : Disjoint A T) (s : ι →₀ ℕ) (a : R)
    (hAs : ¬ s.support ⊆ A) (hTs : s.support ⊆ T) :
    eval (pt (A ∪ T)) (monomial s a) =
      eval (pt T) (monomial s a) +
        (∑ j ∈ T, ∑ i ∈ A,
          if s = Finsupp.single i 1 + Finsupp.single j 1 then a else 0) +
        (eval (pt A) (monomial s a) - eval (pt (∅ : Finset ι)) (monomial s a)) := by
  classical
  simp_rw [eval_monomial_pt]
  have hcross := crossSum_eq_zero_of_subset hAT s a (Or.inr hTs)
  have hn0 : ¬ s.support ⊆ (∅ : Finset ι) := by
    intro hempty
    exact hAs ((subset_empty.mp hempty) ▸ empty_subset _)
  have hU : s.support ⊆ A ∪ T := hTs.trans subset_union_right
  simp [hU, hAs, hTs, hn0, hcross]

/-- The monomial identity when the support meets the complement of `A ∪ T`. -/
private lemma monomial_diff_outside {R : Type*} [CommRing R] {A T : Finset ι}
    (s : ι →₀ ℕ) (a : R) (hU : ¬ s.support ⊆ A ∪ T) :
    eval (pt (A ∪ T)) (monomial s a) =
      eval (pt T) (monomial s a) +
        (∑ j ∈ T, ∑ i ∈ A,
          if s = Finsupp.single i 1 + Finsupp.single j 1 then a else 0) +
        (eval (pt A) (monomial s a) - eval (pt (∅ : Finset ι)) (monomial s a)) := by
  classical
  simp_rw [eval_monomial_pt]
  have hcross :
      (∑ j ∈ T, ∑ i ∈ A,
        if s = Finsupp.single i 1 + Finsupp.single j 1 then a else 0) = 0 := by
    refine sum_eq_zero fun j' hj' => sum_eq_zero fun i' hi' => ?_
    by_cases hseq : s = Finsupp.single i' 1 + Finsupp.single j' 1
    · have hsub : s.support ⊆ A ∪ T := by
        rw [hseq]
        intro k hk
        have hk' : k ∈ ({i', j'} : Finset ι) := support_add_single_subset i' j' hk
        simp only [mem_insert, mem_singleton] at hk'
        rcases hk' with rfl | rfl
        · exact mem_union_left _ hi'
        · exact mem_union_right _ hj'
      exact (hU hsub).elim
    · simp [hseq]
  have hnA : ¬ s.support ⊆ A := fun h => hU (h.trans subset_union_left)
  have hnT : ¬ s.support ⊆ T := fun h => hU (h.trans subset_union_right)
  have hn0 : ¬ s.support ⊆ (∅ : Finset ι) := fun h => hU (h.trans (empty_subset _))
  simp [hU, hnA, hnT, hn0, hcross]

/-- A degree-at-most-2 monomial that meets both blocks has support of size exactly 2. -/
private lemma support_card_eq_two_of_cross {A T : Finset ι} (s : ι →₀ ℕ)
    (hs : s.sum (fun _ e => e) ≤ 2) (hU : s.support ⊆ A ∪ T)
    (hAs : ¬ s.support ⊆ A) (hTs : ¬ s.support ⊆ T) : s.support.card = 2 := by
  have hle : s.support.card ≤ 2 := (card_support_le_sum s).trans hs
  have hpos : 0 < s.support.card := by
    refine card_pos.mpr ?_
    by_contra hempty
    exact hAs ((not_nonempty_iff_eq_empty.mp hempty) ▸ empty_subset _)
  have hnot1 : s.support.card ≠ 1 := by
    intro h1
    obtain ⟨i, hi⟩ := card_eq_one.mp h1
    have hiU : i ∈ A ∪ T := by
      have : i ∈ s.support := by simp [hi]
      exact hU this
    rcases mem_union.mp hiU with hia | hit
    · exact hAs (by simp [hi, hia])
    · exact hTs (by simp [hi, hit])
  omega

/-- Two distinct support elements of a card-2 monomial. -/
private lemma exists_support_pair (s : ι →₀ ℕ) (hcard : s.support.card = 2) :
    ∃ i j, i ≠ j ∧ i ∈ s.support ∧ j ∈ s.support ∧ s.support = {i, j} := by
  have hpos : 0 < s.support.card := by omega
  obtain ⟨i, hi⟩ := card_pos.mp hpos
  obtain ⟨j, hj, hij⟩ := exists_mem_ne (by omega : 1 < s.support.card) i
  refine ⟨i, j, Ne.symm hij, hi, hj, ?_⟩
  ext k
  constructor
  · intro hk
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · simp [hkj]
      · have hcard3 : (insert k (insert i ({j} : Finset ι))).card = 3 := by
          rw [card_insert_of_notMem (by simp [hki, hkj])]
          rw [card_insert_of_notMem (by simp [Ne.symm hij])]
          simp
        have hsub3 : insert k (insert i ({j} : Finset ι)) ⊆ s.support := by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact hk
          · exact hi
          · exact hj
        have := card_le_card hsub3
        rw [hcard3, hcard] at this
        omega
  · intro hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj

/-- A card-2 monomial of total degree at most 2 is the product of two distinct variables. -/
private lemma eq_single_sum_of_pair {i j : ι} (hij : i ≠ j) (s : ι →₀ ℕ)
    (hsup : s.support = {i, j}) (hs : s.sum (fun _ e => e) ≤ 2) :
    s = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hi : i ∈ s.support := by simp [hsup]
  have hj : j ∈ s.support := by simp [hsup]
  have hsum : s.sum (fun _ e => e) = s i + s j := by
    rw [Finsupp.sum, hsup, sum_pair hij]
  have hsi : s i = 1 := by
    have hi1 : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have hj1 : 1 ≤ s j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    omega
  have hsj : s j = 1 := by
    have hi1 : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have hj1 : 1 ≤ s j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    omega
  ext k
  by_cases hki : k = i
  · simp [hki, hsi, hij, Finsupp.add_apply]
  · by_cases hkj : k = j
    · simp [hkj, hsj, hij, Finsupp.add_apply]
    · have hk0 : s k = 0 := by
        have hk : k ∉ s.support := by simp [hsup, hki, hkj]
        simpa [Finsupp.mem_support_iff] using hk
      simp [hki, hkj, hk0, Finsupp.add_apply]

omit [DecidableEq ι] in
/-- Only one ordered pair from `A` and `T` can match a fixed cross monomial. -/
private lemma cross_indices_unique {A T : Finset ι} {s : ι →₀ ℕ} {i0 j0 i' j' : ι}
    (hi0 : i0 ∈ A) (hj0 : j0 ∈ T) (h0A : j0 ∉ A) (h0T : i0 ∉ T)
    (hs0 : s = Finsupp.single i0 1 + Finsupp.single j0 1)
    (hi' : i' ∈ A) (hj' : j' ∈ T)
    (hseq : s = Finsupp.single i' 1 + Finsupp.single j' 1) : i' = i0 ∧ j' = j0 := by
  classical
  have hne0 : i0 ≠ j0 := by
    intro h
    apply h0T
    simpa [h] using hj0
  have hpair : (Finsupp.single i' 1 + Finsupp.single j' 1).support = {i0, j0} := by
    rw [← hseq, hs0, support_pair hne0]
  by_cases hij' : i' = j'
  · have hcard1 : (Finsupp.single i' 1 + Finsupp.single j' 1).support.card = 1 := by
      have hsum : (Finsupp.single j' (1 : ℕ) + Finsupp.single j' 1) = Finsupp.single j' 2 := by
        ext t
        by_cases ht : t = j'
        · simp [ht, Finsupp.add_apply]
        · simp [ht, Finsupp.add_apply]
      rw [hij', hsum]
      simp
    have hcard2 : ({i0, j0} : Finset ι).card = 2 := by
      simp [hne0]
    rw [hpair] at hcard1
    omega
  · rw [support_pair hij'] at hpair
    have hi'eq : i' = i0 := by
      have : i' ∈ ({i0, j0} : Finset ι) := by simp [← hpair]
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · rfl
      · exact (h0A (by simpa using hi')).elim
    have hj'eq : j' = j0 := by
      have : j' ∈ ({i0, j0} : Finset ι) := by simp [← hpair]
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact (h0T (by simpa using hj')).elim
      · rfl
    exact ⟨hi'eq, hj'eq⟩

/-- The cross sum of one ordered pair is the monomial coefficient. -/
private lemma crossSum_eq_of_pair {R : Type*} [CommRing R] {A T : Finset ι}
    {s : ι →₀ ℕ} {a : R} {i0 j0 : ι} (hi0 : i0 ∈ A) (hj0 : j0 ∈ T)
    (hs0 : s = Finsupp.single i0 1 + Finsupp.single j0 1)
    (h0A : j0 ∉ A) (h0T : i0 ∉ T) :
    (∑ j ∈ T, ∑ i ∈ A,
      if s = Finsupp.single i 1 + Finsupp.single j 1 then a else 0) = a := by
  rw [sum_eq_single j0]
  · rw [sum_eq_single i0]
    · simp [hs0]
    · intro i' hi' hne
      by_cases hseq : s = Finsupp.single i' 1 + Finsupp.single j0 1
      · exact (hne (cross_indices_unique hi0 hj0 h0A h0T hs0 hi' hj0 hseq).1).elim
      · simp [hseq]
    · intro h
      exact (h hi0).elim
  · intro j' hj' hne
    refine sum_eq_zero fun i' hi' => ?_
    by_cases hseq : s = Finsupp.single i' 1 + Finsupp.single j' 1
    · exact (hne (cross_indices_unique hi0 hj0 h0A h0T hs0 hi' hj' hseq).2).elim
    · simp [hseq]
  · intro h
    exact (h hj0).elim

/-- The monomial identity for one cross pair, with `i` in `A` and `j` in `T` or the swap. -/
private lemma monomial_diff_cross {R : Type*} [CommRing R] {A T : Finset ι}
    (hAT : Disjoint A T) (s : ι →₀ ℕ) (a : R) (hs : s.sum (fun _ e => e) ≤ 2)
    (hU : s.support ⊆ A ∪ T) (hAs : ¬ s.support ⊆ A) (hTs : ¬ s.support ⊆ T) :
    eval (pt (A ∪ T)) (monomial s a) =
      eval (pt T) (monomial s a) +
        (∑ j ∈ T, ∑ i ∈ A,
          if s = Finsupp.single i 1 + Finsupp.single j 1 then a else 0) +
        (eval (pt A) (monomial s a) - eval (pt (∅ : Finset ι)) (monomial s a)) := by
  classical
  simp_rw [eval_monomial_pt]
  have hcard := support_card_eq_two_of_cross s hs hU hAs hTs
  obtain ⟨i, j, hij, hi, hj, hsup⟩ := exists_support_pair s hcard
  have hsEq := eq_single_sum_of_pair hij s hsup hs
  have hiU : i ∈ A ∪ T := hU (by simp [hsup])
  have hjU : j ∈ A ∪ T := hU (by simp [hsup])
  have hn0 : ¬ s.support ⊆ (∅ : Finset ι) := by
    intro hempty
    exact hAs ((subset_empty.mp hempty) ▸ empty_subset _)
  by_cases hiA : i ∈ A
  · have hjA : j ∉ A := by
      intro hjA
      exact hAs (by
        intro k hk
        simp only [hsup, mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hiA
        · exact hjA)
    have hjT : j ∈ T := (mem_union.mp hjU).resolve_left hjA
    have hiT : i ∉ T := fun hit => (disjoint_left.mp hAT hiA hit).elim
    have hcross := crossSum_eq_of_pair (a := a) hiA hjT hsEq hjA hiT
    simp [hU, hAs, hTs, hn0, hcross]
  · have hiT : i ∈ T := (mem_union.mp hiU).resolve_left hiA
    have hjA : j ∈ A := by
      by_contra hjnA
      have hjTm : j ∈ T := (mem_union.mp hjU).resolve_left hjnA
      exact hTs (by
        intro k hk
        simp only [hsup, mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hiT
        · exact hjTm)
    have hjT : j ∉ T := fun hjTm => (disjoint_left.mp hAT hjA hjTm).elim
    have hsSwap : s = Finsupp.single j 1 + Finsupp.single i 1 := by
      simpa [add_comm] using hsEq
    have hcross := crossSum_eq_of_pair (a := a) hjA hiT hsSwap hiA hjT
    simp [hU, hAs, hTs, hn0, hcross]

/-- For degree at most 2, a monomial supported on `A ∪ T` is either supported on `A`,
supported on `T`, or a single cross term `X i X j`. -/
private lemma monomial_restriction_diff {R : Type*} [CommRing R] {A T : Finset ι}
    (hAT : Disjoint A T) (s : ι →₀ ℕ) (a : R) (hs : s.sum (fun _ e => e) ≤ 2) :
    eval (pt (A ∪ T)) (monomial s a) =
      eval (pt T) (monomial s a) +
        (∑ j ∈ T, ∑ i ∈ A,
          if s = Finsupp.single i 1 + Finsupp.single j 1 then a else 0) +
        (eval (pt A) (monomial s a) - eval (pt (∅ : Finset ι)) (monomial s a)) := by
  classical
  by_cases hU : s.support ⊆ A ∪ T
  · by_cases hAs : s.support ⊆ A
    · exact monomial_diff_subset_first hAT s a hAs
    · by_cases hTs : s.support ⊆ T
      · exact monomial_diff_subset_second hAT s a hAs hTs
      · exact monomial_diff_cross hAT s a hs hU hAs hTs
  · exact monomial_diff_outside s a hU

/-- For degree at most 2, switching a block `A` on, with `T ⊆ S` disjoint from `A`,
changes `P` by the cross-linear form, up to the constant `P(A) - P(∅)`. -/
private lemma restriction_diff {R : Type*} [CommRing R] {A S T : Finset ι}
    (hAS : Disjoint A S) (hT : T ⊆ S) (P : MvPolynomial ι R) (hdeg : P.totalDegree ≤ 2) :
    eval (pt (A ∪ T)) P =
      eval (pt T) P + eval (pt T) (crossLinear A S P) +
        (eval (pt A) P - eval (pt (∅ : Finset ι)) P) := by
  classical
  have hAT : Disjoint A T := hAS.mono_right hT
  have hmon (s : ι →₀ ℕ) (hs : s ∈ P.support) :
      eval (pt (A ∪ T)) (monomial s (P.coeff s)) =
        eval (pt T) (monomial s (P.coeff s)) +
          (∑ j ∈ T, ∑ i ∈ A,
            if s = Finsupp.single i 1 + Finsupp.single j 1 then P.coeff s else 0) +
          (eval (pt A) (monomial s (P.coeff s)) -
            eval (pt (∅ : Finset ι)) (monomial s (P.coeff s))) :=
    monomial_restriction_diff hAT s (P.coeff s) ((le_totalDegree hs).trans hdeg)
  have hcoeff (i j : ι) :
      P.coeff (Finsupp.single i 1 + Finsupp.single j 1) =
        ∑ s ∈ P.support,
          if s = Finsupp.single i 1 + Finsupp.single j 1 then P.coeff s else 0 := by
    by_cases hs : Finsupp.single i 1 + Finsupp.single j 1 ∈ P.support
    · rw [sum_eq_single (Finsupp.single i 1 + Finsupp.single j 1)]
      · simp
      · intro t _ hne
        simp [hne]
      · intro h
        exact (h hs).elim
    · have hz : P.coeff (Finsupp.single i 1 + Finsupp.single j 1) = (0 : R) :=
        notMem_support_iff.mp hs
      simp [hz]
  rw [eval_crossLinear hT]
  simp_rw [hcoeff]
  have hswap :
      (∑ j ∈ T, ∑ i ∈ A, ∑ s ∈ P.support,
        if s = Finsupp.single i 1 + Finsupp.single j 1 then P.coeff s else 0) =
      ∑ s ∈ P.support, ∑ j ∈ T, ∑ i ∈ A,
        if s = Finsupp.single i 1 + Finsupp.single j 1 then P.coeff s else 0 := by
    have hinner :
        (∑ j ∈ T, ∑ i ∈ A, ∑ s ∈ P.support,
          if s = Finsupp.single i 1 + Finsupp.single j 1 then P.coeff s else 0) =
        (∑ j ∈ T, ∑ s ∈ P.support, ∑ i ∈ A,
          if s = Finsupp.single i 1 + Finsupp.single j 1 then P.coeff s else 0) := by
      refine sum_congr rfl fun _ _ => sum_comm
    rw [hinner, sum_comm]
  rw [hswap]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  have hTsum : eval (pt T) P =
      ∑ s ∈ P.support, eval (pt T) (monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hAsum : eval (pt A) P =
      ∑ s ∈ P.support, eval (pt A) (monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hEsum : eval (pt (∅ : Finset ι)) P =
      ∑ s ∈ P.support, eval (pt ∅) (monomial s (P.coeff s)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hTsum, hAsum, hEsum, ← sum_sub_distrib]
  have hpoint := sum_congr rfl fun s hs => hmon s hs
  rw [sum_add_distrib] at hpoint
  refine hpoint.trans ?_
  congr 1
  exact sum_add_distrib

private lemma exists_second_block (P : MvPolynomial ι (ZMod 3)) (hdeg : P.totalDegree ≤ 2)
    {A T : Finset ι} (hAT : Disjoint A T) (hT : 7 ≤ T.card)
    (hA : eval (pt A) P = 0) (h0 : eval (pt (∅ : Finset ι)) P = 0) :
    ∃ V ⊆ T, V.Nonempty ∧ eval (pt V) P = 0 ∧ eval (pt (A ∪ V)) P = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let L : MvPolynomial ι (ZMod 3) := crossLinear A T P
  have hLdeg : L.totalDegree ≤ 1 := by
    simpa [L] using totalDegree_crossLinear A T P
  have hL0 : eval (pt (∅ : Finset ι)) L = 0 := by
    simpa [L] using eval_crossLinear_empty A T P
  let f : Fin 2 → MvPolynomial ι (ZMod 3)
    | 0 => P
    | 1 => L
  have h0f : ∀ j, eval (pt (∅ : Finset ι)) (f j) = 0 := by
    intro j
    fin_cases j
    · exact h0
    · exact hL0
  have hsum : ∑ j : Fin 2, (3 - 1) * (f j).totalDegree ≤ 6 := by
    rw [Fin.sum_univ_two]
    have hPd : (f 0).totalDegree ≤ 2 := by simpa [f] using hdeg
    have hLd : (f 1).totalDegree ≤ 1 := by simpa [f] using hLdeg
    omega
  have hlt : ∑ j : Fin 2, (3 - 1) * (f j).totalDegree < T.card := by omega
  obtain ⟨V, hV, hne, hall⟩ := exists_commonBooleanZero T f h0f hlt
  have hPV : eval (pt V) P = 0 := by simpa [f] using hall 0
  have hLV : eval (pt V) L = 0 := by simpa [f] using hall 1
  refine ⟨V, hV, hne, hPV, ?_⟩
  have hdiff := restriction_diff (A := A) (S := T) (T := V) hAT hV P hdeg
  have hconst : eval (pt A) P - eval (pt (∅ : Finset ι)) P = 0 := by
    rw [hA, h0, sub_self]
  rw [hdiff, hconst, add_zero, hPV, zero_add]
  simpa [L] using hLV

private lemma exists_third_block (P : MvPolynomial ι (ZMod 3)) (hdeg : P.totalDegree ≤ 2)
    {A B U : Finset ι} (hAU : Disjoint A U) (hBU : Disjoint B U) (hAB : Disjoint A B)
    (hU : 9 ≤ U.card) (hA : eval (pt A) P = 0) (hB : eval (pt B) P = 0)
    (hABP : eval (pt (A ∪ B)) P = 0) (h0 : eval (pt (∅ : Finset ι)) P = 0) :
    ∃ V ⊆ U, V.Nonempty ∧ eval (pt V) P = 0 ∧ eval (pt (A ∪ V)) P = 0 ∧
      eval (pt (B ∪ V)) P = 0 ∧ eval (pt (A ∪ B ∪ V)) P = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let L : MvPolynomial ι (ZMod 3) := crossLinear A U P
  let M : MvPolynomial ι (ZMod 3) := crossLinear B U P
  have hLdeg : L.totalDegree ≤ 1 := by
    simpa [L] using totalDegree_crossLinear A U P
  have hMdeg : M.totalDegree ≤ 1 := by
    simpa [M] using totalDegree_crossLinear B U P
  have hL0 : eval (pt (∅ : Finset ι)) L = 0 := by
    simpa [L] using eval_crossLinear_empty A U P
  have hM0 : eval (pt (∅ : Finset ι)) M = 0 := by
    simpa [M] using eval_crossLinear_empty B U P
  let f : Fin 3 → MvPolynomial ι (ZMod 3)
    | 0 => P
    | 1 => L
    | 2 => M
  have h0f : ∀ j, eval (pt (∅ : Finset ι)) (f j) = 0 := by
    intro j
    fin_cases j
    · exact h0
    · exact hL0
    · exact hM0
  have hsum : ∑ j : Fin 3, (3 - 1) * (f j).totalDegree ≤ 8 := by
    rw [Fin.sum_univ_three]
    have hPd : (f 0).totalDegree ≤ 2 := by simpa [f] using hdeg
    have hLd : (f 1).totalDegree ≤ 1 := by simpa [f] using hLdeg
    have hMd : (f 2).totalDegree ≤ 1 := by simpa [f] using hMdeg
    omega
  have hlt : ∑ j : Fin 3, (3 - 1) * (f j).totalDegree < U.card := by omega
  obtain ⟨V, hV, hne, hall⟩ := exists_commonBooleanZero U f h0f hlt
  have hPV : eval (pt V) P = 0 := by simpa [f] using hall 0
  have hLV : eval (pt V) L = 0 := by simpa [f] using hall 1
  have hMV : eval (pt V) M = 0 := by simpa [f] using hall 2
  have hAU' := restriction_diff (A := A) (S := U) (T := V) hAU hV P hdeg
  have hconstA : eval (pt A) P - eval (pt (∅ : Finset ι)) P = 0 := by
    rw [hA, h0, sub_self]
  have hAUV : eval (pt (A ∪ V)) P = 0 := by
    rw [hAU', hconstA, add_zero, hPV, zero_add]
    simpa [L] using hLV
  have hBU' := restriction_diff (A := B) (S := U) (T := V) hBU hV P hdeg
  have hconstB : eval (pt B) P - eval (pt (∅ : Finset ι)) P = 0 := by
    rw [hB, h0, sub_self]
  have hBUV : eval (pt (B ∪ V)) P = 0 := by
    rw [hBU', hconstB, add_zero, hPV, zero_add]
    simpa [M] using hMV
  have hABU : Disjoint (A ∪ B) U := disjoint_union_left.mpr ⟨hAU, hBU⟩
  have hdiff := restriction_diff (A := A ∪ B) (S := U) (T := V) hABU hV P hdeg
  have hconst : eval (pt (A ∪ B)) P - eval (pt (∅ : Finset ι)) P = 0 := by
    rw [hABP, h0, sub_self]
  have hcross : eval (pt V) (crossLinear (A ∪ B) U P) = eval (pt V) L + eval (pt V) M := by
    rw [crossLinear_union hAB, eval_add]
  have hABUV : eval (pt (A ∪ B ∪ V)) P = 0 := by
    rw [hdiff, hconst, add_zero, hcross, hPV, hLV, hMV]
    simp
  exact ⟨V, hV, hne, hPV, hAUV, hBUV, hABUV⟩

/-- The coordinates selected by a set of blocks. -/
private def unionBlocks (S : Fin 3 → Finset ι) (V : Finset (Fin 3)) : Finset ι :=
  V.biUnion S

private lemma unionBlocks_nonempty (S : Fin 3 → Finset ι) (hne : ∀ k, (S k).Nonempty)
    {V : Finset (Fin 3)} (hV : V.Nonempty) : (unionBlocks S V).Nonempty := by
  obtain ⟨k, hk⟩ := hV
  obtain ⟨i, hi⟩ := hne k
  exact ⟨i, mem_biUnion.mpr ⟨k, hk, hi⟩⟩

private lemma unionBlocks_pieces (S : Fin 3 → Finset ι) (V : Finset (Fin 3)) :
    unionBlocks S V =
      (if 0 ∈ V then S 0 else ∅) ∪ (if 1 ∈ V then S 1 else ∅) ∪
        (if 2 ∈ V then S 2 else ∅) := by
  ext i
  simp only [unionBlocks, mem_biUnion, mem_union]
  constructor
  · rintro ⟨k, hk, hik⟩
    fin_cases k
    · have h0 : (0 : Fin 3) ∈ V := by simpa using hk
      have hi0 : i ∈ S 0 := by simpa using hik
      refine Or.inl (Or.inl ?_)
      rw [ite_eq_left h0]
      exact hi0
    · have h1 : (1 : Fin 3) ∈ V := by simpa using hk
      have hi1 : i ∈ S 1 := by simpa using hik
      refine Or.inl (Or.inr ?_)
      rw [ite_eq_left h1]
      exact hi1
    · have h2 : (2 : Fin 3) ∈ V := by simpa using hk
      have hi2 : i ∈ S 2 := by simpa using hik
      refine Or.inr ?_
      rw [ite_eq_left h2]
      exact hi2
  · rintro ((hi | hi) | hi)
    · by_cases h0 : (0 : Fin 3) ∈ V
      · rw [ite_eq_left h0] at hi
        exact ⟨0, h0, hi⟩
      · rw [ite_eq_right h0] at hi
        exact (notMem_empty _ hi).elim
    · by_cases h1 : (1 : Fin 3) ∈ V
      · rw [ite_eq_left h1] at hi
        exact ⟨1, h1, hi⟩
      · rw [ite_eq_right h1] at hi
        exact (notMem_empty _ hi).elim
    · by_cases h2 : (2 : Fin 3) ∈ V
      · rw [ite_eq_left h2] at hi
        exact ⟨2, h2, hi⟩
      · rw [ite_eq_right h2] at hi
        exact (notMem_empty _ hi).elim

private lemma zero_on_unionBlocks {R : Type*} [CommRing R]
    (S : Fin 3 → Finset ι) (P : MvPolynomial ι R)
    (hE : eval (pt (∅ : Finset ι)) P = 0)
    (h0 : eval (pt (S 0)) P = 0) (h1 : eval (pt (S 1)) P = 0)
    (h2 : eval (pt (S 2)) P = 0) (h01 : eval (pt (S 0 ∪ S 1)) P = 0)
    (h02 : eval (pt (S 0 ∪ S 2)) P = 0) (h12 : eval (pt (S 1 ∪ S 2)) P = 0)
    (h012 : eval (pt (S 0 ∪ S 1 ∪ S 2)) P = 0) (V : Finset (Fin 3)) :
    eval (pt (unionBlocks S V)) P = 0 := by
  rw [unionBlocks_pieces S V]
  by_cases a0 : (0 : Fin 3) ∈ V
  · by_cases a1 : (1 : Fin 3) ∈ V
    · by_cases a2 : (2 : Fin 3) ∈ V
      · rw [ite_eq_left a0, ite_eq_left a1, ite_eq_left a2]
        exact h012
      · rw [ite_eq_left a0, ite_eq_left a1, ite_eq_right a2, union_empty]
        exact h01
    · by_cases a2 : (2 : Fin 3) ∈ V
      · rw [ite_eq_left a0, ite_eq_right a1, ite_eq_left a2, union_empty]
        exact h02
      · rw [ite_eq_left a0, ite_eq_right a1, ite_eq_right a2, union_empty, union_empty]
        exact h0
  · by_cases a1 : (1 : Fin 3) ∈ V
    · by_cases a2 : (2 : Fin 3) ∈ V
      · rw [ite_eq_right a0, ite_eq_left a1, ite_eq_left a2, empty_union]
        exact h12
      · rw [ite_eq_right a0, ite_eq_left a1, ite_eq_right a2, empty_union, union_empty]
        exact h1
    · by_cases a2 : (2 : Fin 3) ∈ V
      · rw [ite_eq_right a0, ite_eq_right a1, ite_eq_left a2, empty_union, empty_union]
        exact h2
      · rw [ite_eq_right a0, ite_eq_right a1, ite_eq_right a2, empty_union, union_empty]
        exact hE

/-- Send a coordinate to the variable of the unique block that contains it. -/
private noncomputable def blockOf {R : Type*} [CommSemiring R]
    (S : Fin 3 → Finset ι) (i : ι) : MvPolynomial (Fin 3) R :=
  ∑ k : Fin 3, if i ∈ S k then X k else 0

private lemma totalDegree_blockOf {R : Type*} [CommRing R]
    (S : Fin 3 → Finset ι) (i : ι) : (blockOf (R := R) S i).totalDegree ≤ 1 := by
  unfold blockOf
  refine totalDegree_finsetSum_le fun k _ => ?_
  by_cases hik : i ∈ S k
  · simpa [hik] using totalDegree_X_le (R := R) k
  · simp [hik, totalDegree_zero]

private lemma eval_blockOf {R : Type*} [CommRing R] {S : Fin 3 → Finset ι}
    (hdisj : Pairwise fun a b => Disjoint (S a) (S b))
    (V : Finset (Fin 3)) (i : ι) :
    eval (pt V) (blockOf (R := R) S i) = pt (unionBlocks S V) i := by
  classical
  have hterm (k : Fin 3) :
      eval (pt V) (if i ∈ S k then X k else 0) =
        if i ∈ S k then pt V k else (0 : R) := by
    by_cases hik : i ∈ S k
    · simp [hik, eval_X]
    · simp [hik]
  unfold blockOf
  rw [map_sum]
  refine Eq.trans (sum_congr rfl fun k _ => hterm k) ?_
  by_cases hex : ∃ k, i ∈ S k
  · obtain ⟨k, hk⟩ := hex
    have huniq : ∀ k', i ∈ S k' → k' = k := by
      intro k' hk'
      by_contra hne
      exact (disjoint_left.mp (hdisj hne) hk') hk
    rw [sum_eq_single k]
    · have hkV : k ∈ V ↔ i ∈ unionBlocks S V := by
        constructor
        · intro hkv
          exact mem_biUnion.mpr ⟨k, hkv, hk⟩
        · intro hiU
          obtain ⟨k', hk', hik'⟩ := mem_biUnion.mp hiU
          exact huniq k' hik' ▸ hk'
      have hbool : decide (k ∈ V) = decide (i ∈ unionBlocks S V) :=
        decide_eq_decide.mpr hkV
      simp [hk, pt, bitVal, hbool]
    · intro k' _ hne
      have hnot : i ∉ S k' := fun hik' => hne (huniq k' hik')
      simp [hnot]
    · intro hknot
      exact (hknot (mem_univ k)).elim
  · have hex' : ∀ k, i ∉ S k := by simpa using hex
    simp [hex', pt, bitVal, unionBlocks, mem_biUnion]

private lemma eval_restrictBlocks {R : Type*} [CommRing R] {S : Fin 3 → Finset ι}
    (hdisj : Pairwise fun a b => Disjoint (S a) (S b))
    (V : Finset (Fin 3)) (P : MvPolynomial ι R) :
    eval (pt V) (aeval (blockOf (R := R) S) P) = eval (pt (unionBlocks S V)) P := by
  rw [eval_aeval]
  have harg : (fun i => eval (pt V) (blockOf (R := R) S i)) = pt (unionBlocks S V) := by
    funext i
    exact eval_blockOf hdisj V i
  rw [harg]

private lemma castHom_pt {n m : ℕ} (h : m ∣ n) (V : Finset ι) :
    ZMod.castHom h (ZMod m) ∘ pt V = (pt V : ι → ZMod m) := by
  funext i
  simp [pt, Function.comp_apply, map_bitVal]

private lemma eval_map_castHom {n m : ℕ} (h : m ∣ n) (V : Finset ι)
    (P : MvPolynomial ι (ZMod n)) :
    eval (pt V) (map (ZMod.castHom h (ZMod m)) P) =
      ZMod.castHom h (ZMod m) (eval (pt V) P) := by
  rw [eval_map, ← castHom_pt h V, ← eval₂_comp]

private lemma weakOR_mod6_components (P : MvPolynomial ι (ZMod 6))
    (h : ∀ V : Finset ι, eval (pt V) P = 0 ↔ V = ∅) :
    (∀ V, (eval (pt V) (map (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) P) = 0 ∧
        eval (pt V) (map (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)) P) = 0) ↔ V = ∅) ∧
      (map (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) P).totalDegree ≤ P.totalDegree ∧
      (map (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)) P).totalDegree ≤ P.totalDegree := by
  refine ⟨fun V => ?_, totalDegree_map_le _ P, totalDegree_map_le _ P⟩
  constructor
  · intro h0
    rw [eval_map_castHom, eval_map_castHom, ZMod.castHom_apply, ZMod.castHom_apply] at h0
    have hz := (zmod_mul_eq_zero_iff (m := 2) (n := 3) (by decide) (eval (pt V) P)).mpr h0
    exact (h V).mp hz
  · rintro rfl
    have hzero : eval (pt (∅ : Finset ι)) P = 0 := (h ∅).mpr rfl
    constructor
    · rw [eval_map_castHom, hzero, map_zero]
    · rw [eval_map_castHom, hzero, map_zero]

private def block (e : Fin 21 ↪ ι) (a b : ℕ) : Finset ι :=
  (Ico a b).image fun n => if h : n < 21 then e ⟨n, h⟩ else e 0

private lemma card_block (e : Fin 21 ↪ ι) {a b : ℕ} (hb : b ≤ 21) :
    (block e a b).card = b - a := by
  unfold block
  refine (card_image_of_injOn ?_).trans (Nat.card_Ico a b)
  intro n hn m hm hnm
  have hn21 : n < 21 := lt_of_lt_of_le (mem_Ico.mp hn).2 hb
  have hm21 : m < 21 := lt_of_lt_of_le (mem_Ico.mp hm).2 hb
  have h' : e ⟨n, hn21⟩ = e ⟨m, hm21⟩ := by
    simpa [hn21, hm21] using hnm
  exact Fin.ext_iff.mp (e.injective h')

private lemma disjoint_Ico_le {a b c d : ℕ} (hbc : b ≤ c) :
    Disjoint (Ico a b) (Ico c d) := by
  refine disjoint_left.mpr fun n hn hm => ?_
  simp only [mem_Ico] at hn hm
  omega

private lemma disjoint_block (e : Fin 21 ↪ ι) {a b c d : ℕ}
    (hb : b ≤ 21) (hd : d ≤ 21) (h : Disjoint (Ico a b) (Ico c d)) :
    Disjoint (block e a b) (block e c d) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  simp only [block, mem_image] at hx hy
  obtain ⟨n, hn, hnEq⟩ := hx
  obtain ⟨m, hm, hmEq⟩ := hy
  have hn21 : n < 21 := lt_of_lt_of_le (mem_Ico.mp hn).2 hb
  have hm21 : m < 21 := lt_of_lt_of_le (mem_Ico.mp hm).2 hd
  have hnm : e ⟨n, hn21⟩ = e ⟨m, hm21⟩ := by
    simpa [hn21, hm21] using hnEq.trans hmEq.symm
  have hnmeq : n = m := Fin.ext_iff.mp (e.injective hnm)
  exact disjoint_left.mp h hn (hnmeq ▸ hm)

private def threeBlocks (A T U : Finset ι) : Fin 3 → Finset ι
  | 0 => A
  | 1 => T
  | 2 => U

omit [DecidableEq ι] in
private lemma pairwise_threeBlocks {A T U : Finset ι}
    (hAT : Disjoint A T) (hAU : Disjoint A U) (hTU : Disjoint T U) :
    Pairwise fun a b => Disjoint (threeBlocks A T U a) (threeBlocks A T U b) := by
  intro a b hab
  fin_cases a
  · fin_cases b
    · exact (hab rfl).elim
    · simpa [threeBlocks] using hAT
    · simpa [threeBlocks] using hAU
  · fin_cases b
    · simpa [threeBlocks] using hAT.symm
    · exact (hab rfl).elim
    · simpa [threeBlocks] using hTU
  · fin_cases b
    · simpa [threeBlocks] using hAU.symm
    · simpa [threeBlocks] using hTU.symm
    · exact (hab rfl).elim

private lemma no_mod2_on_three_blocks
    (P2 : MvPolynomial ι (ZMod 2)) (P3 : MvPolynomial ι (ZMod 3))
    (hdeg : P2.totalDegree ≤ 2)
    (hjoint : ∀ V : Finset ι, (eval (pt V) P2 = 0 ∧ eval (pt V) P3 = 0) ↔ V = ∅)
    (S : Fin 3 → Finset ι) (hne : ∀ k, (S k).Nonempty)
    (hdisj : Pairwise fun a b => Disjoint (S a) (S b))
    (hzero : ∀ V : Finset (Fin 3), eval (pt (unionBlocks S V)) P3 = 0) : False := by
  let Q : MvPolynomial (Fin 3) (ZMod 2) := aeval (blockOf S) P2
  have hdegQ : Q.totalDegree ≤ 2 :=
    (totalDegree_aeval_le (fun i => totalDegree_blockOf S i) P2).trans hdeg
  have hQ : ∀ V : Finset (Fin 3), eval (pt V) Q = 0 ↔ V = ∅ := by
    intro V
    constructor
    · intro hQ0
      by_contra hneV
      have hU := unionBlocks_nonempty S hne (nonempty_of_ne_empty hneV)
      have hP2 : eval (pt (unionBlocks S V)) P2 = 0 := by
        rw [← eval_restrictBlocks hdisj V P2]
        exact hQ0
      exact hU.ne_empty ((hjoint _).mp ⟨hP2, hzero V⟩)
    · rintro rfl
      rw [eval_restrictBlocks hdisj, unionBlocks]
      simp [(hjoint ∅).mpr rfl]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : Fin 1 → MvPolynomial (Fin 3) (ZMod 2) := fun _ => Q
  have hiff : ∀ V ⊆ (univ : Finset (Fin 3)),
      (∀ j, eval (pt V) (f j) = 0) ↔ V = ∅ := by
    intro V _
    simpa [f] using hQ V
  have hle := card_le_of_commonBooleanZero (univ : Finset (Fin 3)) f hiff
  rw [Fin.sum_univ_one] at hle
  have hf : (f 0).totalDegree = Q.totalDegree := by simp [f]
  rw [hf] at hle
  have h3 : (univ : Finset (Fin 3)).card = 3 := by simp
  have hmul : (2 - 1) * Q.totalDegree ≤ 2 := by omega
  omega

private theorem no_oneSided_mod6_deg_two [Fintype ι]
    (P : MvPolynomial ι (ZMod 6)) (hdeg : P.totalDegree ≤ 2)
    (hOR : ∀ V : Finset ι, eval (pt V) P = 0 ↔ V = ∅)
    (h21 : 21 ≤ Fintype.card ι) : False := by
  let e : Fin 21 ↪ ι :=
    (Fin.castLEEmb h21).trans (Fintype.equivFin ι).symm.toEmbedding
  let A := block e 0 5
  let T := block e 5 12
  let U := block e 12 21
  have hAc : A.card = 5 := card_block e (by omega)
  have hTc : T.card = 7 := card_block e (by omega)
  have hUc : U.card = 9 := card_block e (by omega)
  have hAT : Disjoint A T := disjoint_block e (by omega) (by omega) (disjoint_Ico_le (by omega))
  have hAU : Disjoint A U := disjoint_block e (by omega) (by omega) (disjoint_Ico_le (by omega))
  have hTU : Disjoint T U := disjoint_block e (by omega) (by omega) (disjoint_Ico_le (by omega))
  have hcomp := weakOR_mod6_components P hOR
  let P2 := map (ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)) P
  let P3 := map (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)) P
  have hjoint : ∀ V, (eval (pt V) P2 = 0 ∧ eval (pt V) P3 = 0) ↔ V = ∅ := hcomp.1
  have hdeg2 : P2.totalDegree ≤ 2 := hcomp.2.1.trans hdeg
  have hdeg3 : P3.totalDegree ≤ 2 := hcomp.2.2.trans hdeg
  have hP30 : eval (pt (∅ : Finset ι)) P3 = 0 := ((hjoint ∅).mpr rfl).2
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let f1 : Fin 1 → MvPolynomial ι (ZMod 3) := fun _ => P3
  have h0f : ∀ j, eval (pt (∅ : Finset ι)) (f1 j) = 0 := by
    intro j
    fin_cases j
    exact hP30
  have hlt1 : ∑ j : Fin 1, (3 - 1) * (f1 j).totalDegree < A.card := by
    rw [Fin.sum_univ_one, hAc]
    have hPd : (f1 0).totalDegree ≤ 2 := by simpa [f1] using hdeg3
    omega
  obtain ⟨S1, hS1, hS1ne, hS1z⟩ := exists_commonBooleanZero A f1 h0f hlt1
  have hS1P : eval (pt S1) P3 = 0 := by simpa [f1] using hS1z 0
  have hS1T : Disjoint S1 T := hAT.mono_left hS1
  obtain ⟨S2, hS2, hS2ne, hS2z, hS12z⟩ :=
    exists_second_block P3 hdeg3 hS1T (by omega) hS1P hP30
  have hS1U : Disjoint S1 U := hAU.mono_left hS1
  have hS2U : Disjoint S2 U := hTU.mono_left hS2
  have hS12 : Disjoint S1 S2 := hS1T.mono_right hS2
  obtain ⟨S3, hS3, hS3ne, hS3z, hS13z, hS23z, hS123z⟩ :=
    exists_third_block P3 hdeg3 hS1U hS2U hS12 (by omega) hS1P hS2z hS12z hP30
  let S := threeBlocks S1 S2 S3
  have hne : ∀ k, (S k).Nonempty := by
    intro k
    fin_cases k
    · simpa [S, threeBlocks] using hS1ne
    · simpa [S, threeBlocks] using hS2ne
    · simpa [S, threeBlocks] using hS3ne
  have hdisj : Pairwise fun a b => Disjoint (S a) (S b) := by
    simpa [S] using pairwise_threeBlocks hS12
      (hS1U.mono_right hS3) (hS2U.mono_right hS3)
  have hzero : ∀ V : Finset (Fin 3), eval (pt (unionBlocks S V)) P3 = 0 := by
    intro V
    refine zero_on_unionBlocks S P3 hP30 ?_ ?_ ?_ ?_ ?_ ?_ ?_ V
    · simpa [S, threeBlocks] using hS1P
    · simpa [S, threeBlocks] using hS2z
    · simpa [S, threeBlocks] using hS3z
    · simpa [S, threeBlocks] using hS12z
    · simpa [S, threeBlocks] using hS13z
    · simpa [S, threeBlocks] using hS23z
    · simpa [S, threeBlocks] using hS123z
  exact no_mod2_on_three_blocks P2 P3 hdeg2 hjoint S hne hdisj hzero

/-- A step of [TardosBarrington1998], §3: a degree-at-most-2 polynomial over `ZMod 6` that
weakly represents `OR` uses at most 20 variables.

The same section records that the argument produces sets of size at most 5, 7 and 9, so 21
variables are impossible. This is not the paper's `Ω(log n)` bound, and not the ad hoc
refinement to 18 variables. -/
theorem card_le_of_weakOR_mod6_deg_two [Fintype ι] (P : MvPolynomial ι (ZMod 6))
    (hdeg : P.totalDegree ≤ 2) (hW : WeaklyRepresentsOR P) : Fintype.card ι ≤ 20 := by
  by_contra hgt
  have h21 : 21 ≤ Fintype.card ι := by omega
  let Q : MvPolynomial ι (ZMod 6) := P - C (eval (fun _ => (0 : ZMod 6)) P)
  have hdegQ : Q.totalDegree ≤ 2 := by
    total_degree [hdeg]
  have hpt (V : Finset ι) : (pt V : ι → ZMod 6) = fun i => if i ∈ V then 1 else 0 := by
    funext i
    by_cases hi : i ∈ V
    · simp [pt, bitVal, hi]
    · simp [pt, bitVal, hi]
  have hzero : (fun _ : ι => (0 : ZMod 6)) = pt ∅ := by
    funext i
    simp [pt, bitVal]
  have hQ : ∀ V : Finset ι, eval (pt V) Q = 0 ↔ V = ∅ := by
    intro V
    have heval : eval (pt V) Q = eval (pt V) P - eval (fun _ => (0 : ZMod 6)) P := by
      simp [Q, eval_sub, eval_C]
    constructor
    · intro hz
      by_contra hne
      have hdiff := hW V hne
      rw [← hpt V, hzero] at hdiff
      rw [heval] at hz
      exact hdiff (sub_eq_zero.mp hz)
    · rintro rfl
      rw [heval, ← hzero, sub_self]
  exact no_oneSided_mod6_deg_two Q hdegQ hQ h21

end Cslib.Circuits.Boolean.Mod6
