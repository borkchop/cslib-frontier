/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixOR
import CslibFrontier.Computability.Circuit.Boolean.Mod6.Internal
import CslibFrontier.Foundations.Data.MvPolynomial.ConsecutiveLayers
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.TotalDegree

/-!
# Refinements of the mod-six weak `OR` bounds in degrees three and four

These results refine the degree bounds of
`CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixOR`. They are original.

For cubics, a nonempty ternary zero of size at most five saves one coordinate in the bound of
41. On eleven coordinates there is always a ternary zero of size at most six, so the bound of 40
reduces to a single finite statement about eleven variables, `ElevenBitCubicCheck`. That
statement is not proved here. Even when every set of size at most five avoids the ternary zeros,
ten inputs are attainable.

For quartics, a symmetric ternary component alone forces at most 36 inputs, which is sharp for
fully symmetric polynomials. Without symmetry, 36 inputs admit a nonsymmetric example.

Two tools apply in every degree. An odd family of nonempty ternary zeros must meet some binary
monomial of the allowed degree an odd number of times. Two affine digit functions, one over
`ZMod 2` and one over `ZMod 3`, that jointly separate every nonempty set from the origin
combine by the Chinese remainder theorem into a linear weak representation, so there are at most
five coordinates.

## Main definitions

* `Cslib.Circuits.Boolean.Mod6.ElevenBitCubicCheck`: no cubic weak representation on eleven
  coordinates has a ternary zero of size six without one of size between one and five.

## Main results

* `card_le_of_weakOR_mod6_deg_three_of_eleven_bit_check`: `ElevenBitCubicCheck` implies the
  cubic bound 40.
* `exists_weakOR_mod6_deg_three_without_small_ternary_zero`: a cubic on ten inputs whose
  ternary component avoids its origin value on every nonempty set of at most five coordinates.
* `card_le_of_weakOR_mod6_deg_four_of_symmetric_mod_three`: the bound 36 for quartics whose
  ternary component depends only on Hamming weight.
* `exists_symmetric_weakOR_mod6_deg_four_iff`: the exact symmetric quartic cutoff 36.
* `exists_nonsymmetric_weakOR_mod6_deg_four`: a nonsymmetric quartic on 36 inputs.
* `exists_odd_incidence_of_weakOR_mod6`: the odd-incidence obstruction for families of ternary
  zeros.
* `card_le_of_affine_crt_detection`, `card_le_of_crt_profile_shifts`: the linear bound 5 for
  jointly separating affine digit functions.
-/

public section

namespace Cslib.Circuits.Boolean.Mod6

open Finset MvPolynomial Cslib.BitString Internal
variable {ι : Type*} [DecidableEq ι]

/-! ### Cubics -/

/-- The finite statement on eleven coordinates behind the cubic bound 40: a cubic weak
representation whose ternary component takes its origin value on some six-set also takes it on
some nonempty set of at most five coordinates. It is stated here, not proved. -/
def ElevenBitCubicCheck : Prop :=
  ∀ P : MvPolynomial (Fin 11) (ZMod 6), P.totalDegree ≤ 3 → WeaklyRepresentsOR P →
    ∀ A : Finset (Fin 11), A.card = 6 →
      (ZMod.cast (eval (fun i => if i ∈ A then 1 else 0) P) : ZMod 3) =
        ZMod.cast (eval (fun _ => 0) P) →
      ∃ B : Finset (Fin 11), B.Nonempty ∧ B.card ≤ 5 ∧
        (ZMod.cast (eval (fun i => if i ∈ B then 1 else 0) P) : ZMod 3) =
          ZMod.cast (eval (fun _ => 0) P)

private theorem small_zero_eleven (check : ElevenBitCubicCheck)
    (P : MvPolynomial (Fin 11) (ZMod 6)) (hd : P.totalDegree ≤ 3)
    (hw : WeaklyRepresentsOR P) :
    ∃ B : Finset (Fin 11), B.Nonempty ∧ B.card ≤ 5 ∧
      (ZMod.cast (eval (fun i => if i ∈ B then 1 else 0) P) : ZMod 3) =
        ZMod.cast (eval (fun _ => 0) P) := by
  obtain ⟨A, ha, hc, hz⟩ :=
    exists_small_ternary_zero_of_weakOR_mod6_deg_three P hd hw (by simp)
  by_cases h6 : A.card = 6
  · exact check P hd hw A h6 hz
  exact ⟨A, ha, by omega, hz⟩

/-- The unrestricted 40 bound follows from a single finite exclusion. -/
theorem card_le_of_weakOR_mod6_deg_three_of_eleven_bit_check [Fintype ι]
    (check : ElevenBitCubicCheck) (P : MvPolynomial ι (ZMod 6))
    (hd : P.totalDegree ≤ 3) (hw : WeaklyRepresentsOR P) : Fintype.card ι ≤ 40 := by
  by_cases hc : Fintype.card ι ≤ 40
  · exact hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 11) ≤ Fintype.card ι by simp; omega)
  let f : ι → MvPolynomial (Fin 11) (ZMod 6) := Function.extend e (fun i => X i) (fun _ => 0)
  have hf (i : ι) : (f i).totalDegree ≤ 1 := by
    by_cases h : ∃ u, e u = i
    · obtain ⟨u, rfl⟩ := h
      rw [show f (e u) = X u from e.injective.extend_apply _ _ _]
      total_degree
    · simp [f, Function.extend_apply' _ _ _ h]
  have he (U : Finset (Fin 11)) : eval (pt U) (aeval f P) = eval (pt (U.map e)) P := by
    rw [← aeval_eq_eval, comp_aeval_apply (f := f) (aeval (pt U))]
    simp only [aeval_eq_eval]
    congr 2
    funext i
    by_cases h : ∃ u, e u = i
    · obtain ⟨u, rfl⟩ := h
      simp [pt, bitVal, f, e.injective.extend_apply]
    · have hn : i ∉ U.map e := by
        intro hi
        obtain ⟨u, _, hu⟩ := mem_map.mp hi
        exact h ⟨u, hu⟩
      simp [pt, bitVal, f, Function.extend_apply' _ _ _ h, hn]
  have h0 : eval (fun _ => 0) (aeval f P) = eval (fun _ => 0) P := by
    simpa only [map_empty, pt_empty] using he ∅
  have hr : WeaklyRepresentsOR (aeval f P) := by
    intro V hv
    rw [← pt_eq, he, h0, pt_eq]
    exact hw (V.map e) (nonempty_of_ne_empty hv).map.ne_empty
  have hdeg := (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le hf P).trans hd
  obtain ⟨V,hv,hm,hz⟩ := small_zero_eleven check _ hdeg hr
  rw [← pt_eq, he, h0, pt_eq] at hz
  exact card_le_of_weakOR_mod6_deg_three_of_small_zero P hd hw (V.map e) hv.map
    (by simpa using hm) hz

private def splitValue (a b : ℕ) : ZMod 6 :=
  b + 2 * b.choose 2 + 4 * b.choose 3 + 4 * a + 2 * a * b + 4 * a * b.choose 2 +
    5 * a.choose 2 + 5 * a.choose 2 * b + 4 * a.choose 3

private lemma splitValue_ok {a b : ℕ} (ha : a ≤ 7) (hb : b ≤ 3) (h : 0 < a + b) :
    splitValue a b ≠ 0 ∧ (a + b ≤ 5 → (ZMod.cast (splitValue a b) : ZMod 3) ≠ 0) := by
  have he : ∀ i : Fin 8, ∀ j : Fin 4, 0 < i.val + j.val →
      splitValue i.val j.val ≠ 0 ∧
      (i.val + j.val ≤ 5 → (ZMod.cast (splitValue i.val j.val) : ZMod 3) ≠ 0) := by
    decide +kernel
  exact he ⟨a, by omega⟩ ⟨b, by omega⟩ h

/-- Ten inputs are attainable even if every nonempty set of size at most
five already separates from zero in the ternary component. -/
theorem exists_weakOR_mod6_deg_three_without_small_ternary_zero :
    ∃ P : MvPolynomial (Fin 7 ⊕ Fin 3) (ZMod 6),
      P.totalDegree ≤ 3 ∧ WeaklyRepresentsOR P ∧ eval (fun _ => 0) P = 0 ∧
      ∀ V : Finset (Fin 7 ⊕ Fin 3), V.Nonempty → V.card ≤ 5 →
        (ZMod.cast (eval (fun i => if i ∈ V then 1 else 0) P) : ZMod 3) ≠ 0 := by
  let A (i : ℕ) : MvPolynomial (Fin 7 ⊕ Fin 3) (ZMod 6) :=
    rename Sum.inl (esymm (Fin 7) (ZMod 6) i)
  let B (i : ℕ) : MvPolynomial (Fin 7 ⊕ Fin 3) (ZMod 6) :=
    rename Sum.inr (esymm (Fin 3) (ZMod 6) i)
  let P := B 1 + C 2 * B 2 + C 4 * B 3 + C 4 * A 1 + C 2 * A 1 * B 1 +
    C 4 * A 1 * B 2 + C 5 * A 2 + C 5 * A 2 * B 1 + C 4 * A 3
  have he (V : Finset (Fin 7 ⊕ Fin 3)) :
      eval (pt V) P = splitValue V.toLeft.card V.toRight.card := by
    have hl (i : ℕ) : eval (pt V) (A i) = V.toLeft.card.choose i := by
      unfold A
      rw [eval_rename]
      simpa [pt_eq, Function.comp_def] using
        (eval_esymm_indicator (R := ZMod 6) V.toLeft i)
    have hr (i : ℕ) : eval (pt V) (B i) = V.toRight.card.choose i := by
      unfold B
      rw [eval_rename]
      simpa [pt_eq, Function.comp_def] using
        (eval_esymm_indicator (R := ZMod 6) V.toRight i)
    simp only [P, splitValue, eval_add, eval_mul, eval_C, hl, hr, Nat.choose_one_right]
  have h0 : eval (fun _ => 0) P = 0 := by
    rw [← pt_empty, he]
    decide +kernel
  have hk (V : Finset (Fin 7 ⊕ Fin 3)) (hv : V.Nonempty) :=
    splitValue_ok (a := V.toLeft.card) (b := V.toRight.card)
      (by simpa using card_le_univ V.toLeft) (by simpa using card_le_univ V.toRight)
      (by rw [card_toLeft_add_card_toRight]; exact card_pos.mpr hv)
  refine ⟨P, ?_, ?_, h0, ?_⟩
  · have ha (i : ℕ) : (A i).totalDegree ≤ i :=
      (totalDegree_rename_le _ _).trans (totalDegree_esymm_le _ _ _)
    have hb (i : ℕ) : (B i).totalDegree ≤ i :=
      (totalDegree_rename_le _ _).trans (totalDegree_esymm_le _ _ _)
    unfold P
    total_degree [ha 1, ha 2, ha 3, hb 1, hb 2, hb 3]
  · intro V hv
    rw [← pt_eq, he, h0]
    exact (hk V (nonempty_of_ne_empty hv)).1
  · intro V hv hm
    rw [← pt_eq, he]
    exact (hk V hv).2 (by rw [card_toLeft_add_card_toRight]; exact hm)

/-! ### Quartics -/

private def quarticValue (w : ℕ) (b : ZMod 6) : ZMod 6 :=
  3 * w + w.choose 2 + w.choose 3 + w.choose 4 + 4 * b * w.choose 2

private lemma quartic_ne {w : ℕ} (hw : 0 < w) (hm : w ≤ 36) (b : ZMod 6)
    (hb : b = 0 ∨ b = 1) : quarticValue w b ≠ 0 := by
  have h : ∀ k : Fin 37, 0 < k.val →
      quarticValue k.val 0 ≠ 0 ∧ quarticValue k.val 1 ≠ 0 := by
    simp only [quarticValue, Nat.choose_eq_fast_choose]
    decide +kernel
  rcases hb with rfl | rfl
  · exact (h ⟨w, by omega⟩ hw).1
  · exact (h ⟨w, by omega⟩ hw).2

/-- Degree four permits a genuinely nonsymmetric table on 36 coordinates. -/
theorem exists_nonsymmetric_weakOR_mod6_deg_four :
    ∃ P : MvPolynomial (Fin 36) (ZMod 6), P.totalDegree ≤ 4 ∧ WeaklyRepresentsOR P ∧
      eval (fun i => if i ∈ ({0, 1} : Finset (Fin 36)) then 1 else 0) P ≠
      eval (fun i => if i ∈ ({1, 2} : Finset (Fin 36)) then 1 else 0) P := by
  let E := esymm (Fin 36) (ZMod 6)
  let P := C 3 * E 1 + E 2 + E 3 + E 4 + C 4 * X 0 * E 2
  have he (V : Finset (Fin 36)) : eval (pt V) P =
      quarticValue V.card (if 0 ∈ V then 1 else 0) := by
    simp only [P, E, quarticValue, pt_eq, eval_add, eval_mul, eval_C, eval_X,
      eval_esymm_indicator, Nat.choose_one_right]
  refine ⟨P, ?_, ?_, ?_⟩
  · have hd (i : ℕ) : (E i).totalDegree ≤ i := totalDegree_esymm_le _ _ i
    unfold P
    total_degree [hd 1, hd 2, hd 3, hd 4]
  · intro V hv
    rw [← pt_eq, ← pt_empty, he, he, card_empty]
    have hm : V.card ≤ 36 := by simpa using card_le_univ V
    have hz (b : ZMod 6) : quarticValue 0 b = 0 := by simp [quarticValue]
    rw [hz]
    exact quartic_ne (card_pos.mpr (nonempty_of_ne_empty hv)) hm _ (by split <;> simp)
  · rw [← pt_eq, ← pt_eq, he, he]
    decide +kernel

private def hits (n d : ℕ) (L : Finset ℕ) (c : ZMod 2) : Prop :=
  ∀ i : Fin (d + 1), ∑ k ∈ L,
    (if i.val ≤ k then (Nat.choose (n-i.val) (k-i.val) : ZMod 2) else 0) =
      if i.val = 0 then c else 0

/-- The parity functional on chosen layers, evaluated on a monomial basis. -/
private lemma layer_parity {n d : ℕ} {L : Finset ℕ} {c : ZMod 2}
    {f : (ι → Bool) → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) ι d)
    {U : Finset ι} (hu : U.card = n) (hd : hits n d L c) :
    ∑ k ∈ L, ∑ V ∈ U.powersetCard k, f (fun i => decide (i ∈ V)) =
      c * f (fun i => decide (i ∈ (∅ : Finset ι))) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, ht, rfl⟩ := hg
    change T.card ≤ d at ht
    simp only [Cslib.BitString.monomial_apply, decide_eq_true_eq, ← subset_iff,
      ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hz (k : ℕ) (h : ¬(T ⊆ U ∧ T.card ≤ k)) :
        ((U.powersetCard k).filter (T ⊆ ·)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro V hv
      obtain ⟨hv', ht'⟩ := mem_filter.mp hv
      obtain ⟨hvu, hvc⟩ := mem_powersetCard.mp hv'
      exact h ⟨ht'.trans hvu, (card_le_card ht').trans hvc.le⟩
    by_cases h : T ⊆ U
    · simp only [subset_empty, ← card_eq_zero, mul_ite, mul_one, mul_zero]
      refine Eq.trans ?_ (hd ⟨T.card, by omega⟩)
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : T.card ≤ k
      · simp [card_filter_powersetCard_subset _ _ _ h hk, hu, hk]
      · simp [hz k (fun hh => hk hh.2), hk]
    · simp only [fun k => hz k (fun hh => h hh.1), card_empty, Nat.cast_zero, sum_const_zero,
        ite_eq_right (fun he : T ⊆ ∅ => h (he.trans (empty_subset U))), mul_zero]
  | zero => simp
  | add g h _ _ hg hh => simp only [Pi.add_apply, sum_add_distrib, mul_add, hg, hh]
  | smul a g _ hg =>
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hg, mul_left_comm a c]

private lemma two_faces {n : ℕ} {L M : Finset ℕ} {Z : Binary ι}
    {A U : Finset ι} (hu : U.card = n) (ha : Disjoint A U)
    (hd : Z.totalDegree ≤ 4) (h0 : eval (pt (∅ : Finset ι)) Z = 1)
    (hl : hits n 4 (L ∪ M) 1) (hm : hits n 3 M 0) (hdis : Disjoint L M)
    (hz : ∀ V ⊆ U, V.card ∈ L → eval (pt V) Z = 0)
    (hz' : ∀ V ⊆ U, V.card ∈ M → eval (pt (A ∪ V)) Z = 0) : False := by
  have he : ∑ k ∈ L ∪ M, ∑ V ∈ U.powersetCard k, eval (pt V) Z =
      1 * eval (pt (∅ : Finset ι)) Z :=
    layer_parity (eval_mem_lowDegree Z hd) hu hl
  rw [sum_union hdis, h0, one_mul] at he
  have hl0 : ∑ k ∈ L, ∑ V ∈ U.powersetCard k, eval (pt V) Z = 0 := by
    refine sum_eq_zero fun k hk => sum_eq_zero fun V hv => ?_
    obtain ⟨hv', hc⟩ := mem_powersetCard.mp hv
    exact hz V hv' (hc.symm ▸ hk)
  rw [hl0, zero_add] at he
  let Y := shift (pt A : ι → ZMod 2) Z - Z
  have hy : Y.totalDegree ≤ 3 := (totalDegree_shift_sub_le _ Z).trans (by omega)
  have he' : ∑ k ∈ M, ∑ V ∈ U.powersetCard k, eval (pt V) Y =
      0 * eval (pt (∅ : Finset ι)) Y :=
    layer_parity (eval_mem_lowDegree Y hy) hu hm
  have hdif : ∑ k ∈ M, ∑ V ∈ U.powersetCard k, eval (pt V) Y =
      - (∑ k ∈ M, ∑ V ∈ U.powersetCard k, eval (pt V) Z) := by
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => sum_congr rfl fun V hv => ?_
    obtain ⟨hv', hc⟩ := mem_powersetCard.mp hv
    unfold Y
    rw [eval_diff (ha.mono_right hv'), hz' V hv' (hc.symm ▸ hk), zero_sub]
  rw [hdif, he, zero_mul, neg_eq_zero] at he'
  exact one_ne_zero he'

private def val3 (a b c d : ZMod 3) (w : ℕ) : ZMod 3 :=
  w * a + w.choose 2 * b + w.choose 3 * c + w.choose 4 * d

private lemma weight_four {P : Ternary ι} (hd : P.totalDegree ≤ 4)
    (h0 : eval (pt (∅ : Finset ι)) P = 0)
    (g : ℕ → ZMod 3) (hg : ∀ V : Finset ι, eval (pt V) P = g V.card) :
    ∃ a b c d, ∀ V : Finset ι, 4 ≤ V.card → eval (pt V) P = val3 a b c d V.card := by
  obtain ⟨u, hu, he⟩ := weight_expansion hd g hg
  refine ⟨u 1, u 2, u 3, u 4, fun V hv => ?_⟩
  rw [he V hv]
  simp only [val3, sum_range_succ, sum_range_zero, zero_add, hu, h0, Nat.choose_zero_right,
    Nat.choose_one_right, nsmul_eq_mul, Nat.cast_one, mul_zero]

private lemma patterns (a b c d : ZMod 3) :
    val3 a b c d 8 = 0 ∨ val3 a b c d 16 = 0 ∨ val3 a b c d 24 = 0 ∨
    val3 a b c d 32 = 0 ∨ val3 a b c d 9 = 0 ∧ (
      val3 a b c d 4 = 0 ∧ val3 a b c d 13 = 0 ∨
      val3 a b c d 20 = 0 ∧ val3 a b c d 29 = 0 ∨
      val3 a b c d 28 = 0 ∧ val3 a b c d 37 = 0) := by
  revert a b c d
  simp only [val3, Nat.choose_eq_fast_choose]
  decide +kernel

local macro "check_hits" : tactic =>
  `(tactic| (simp only [hits, Nat.choose_eq_fast_choose]; decide +kernel))

private lemma parity_obstruction [Fintype ι] {Z : Binary ι} (hc : 37 ≤ Fintype.card ι)
    (hd : Z.totalDegree ≤ 4) (h0 : eval (pt (∅ : Finset ι)) Z = 1)
    (a b c d : ZMod 3)
    (hz : ∀ V : Finset ι, 4 ≤ V.card → val3 a b c d V.card = 0 → eval (pt V) Z = 0) :
    False := by
  obtain ⟨U, _, hu⟩ := exists_subset_card_eq
    (show 31 ≤ (univ : Finset ι).card by rw [card_univ]; omega)
  obtain ⟨A, ha, ha'⟩ := exists_subset_card_eq
    (show 6 ≤ ((univ : Finset ι) \ U).card by
      rw [card_sdiff_of_subset (subset_univ U), card_univ]; omega)
  have hAU : Disjoint A U := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (ha hi)).2 hj
  have single {n k : ℕ} (hn : n ≤ 37) (hk : 4 ≤ k)
      (hl : hits n 4 ({k} ∪ ∅) 1) (hv : val3 a b c d k = 0) : False := by
    obtain ⟨W, _, hw⟩ := exists_subset_card_eq
      (show n ≤ (univ : Finset ι).card by rw [card_univ]; omega)
    refine two_faces (A := ∅) (M := ∅) (L := {k}) hw (by simp) hd h0 hl
      (by simp [hits]) (by simp) ?_ (by simp)
    intro V _ hm
    rw [mem_singleton] at hm
    exact hz V (hm.symm ▸ hk) (hm.symm ▸ hv)
  have pair {k t : ℕ} (hk : 4 ≤ k)
      (hl : hits 31 4 ({k} ∪ {3,t}) 1) (hm : hits 31 3 {3,t} 0)
      (hs : Disjoint ({k} : Finset ℕ) {3,t})
      (h9 : val3 a b c d 9 = 0) (hv : val3 a b c d k = 0 ∧ val3 a b c d (6+t) = 0) :
      False := by
    refine two_faces hu hAU hd h0 hl hm hs ?_ ?_
    · intro V _ h
      rw [mem_singleton] at h
      exact hz V (h.symm ▸ hk) (h.symm ▸ hv.1)
    · intro V hV h
      apply hz
      · rw [card_union_of_disjoint (hAU.mono_right hV), ha']; omega
      rw [card_union_of_disjoint (hAU.mono_right hV), ha']
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h
      · rw [h]; exact h9
      · rw [h]; exact hv.2
  rcases patterns a b c d with h|h|h|h|⟨h9,h|h|h⟩
  · exact single (n := 31) (by decide) (by decide : 4 ≤ 8) (by check_hits) h
  · exact single (n := 31) (by decide) (by decide : 4 ≤ 16) (by check_hits) h
  · exact single (n := 31) (by decide) (by decide : 4 ≤ 24) (by check_hits) h
  · exact single (n := 36) (by decide) (by decide : 4 ≤ 32) (by check_hits) h
  · exact pair (k := 4) (t := 7) (by decide) (by check_hits)
      (by check_hits) (by decide) h9 h
  · exact pair (k := 20) (t := 23) (by decide) (by check_hits)
      (by check_hits) (by decide) h9 h
  · exact pair (k := 28) (t := 31) (by decide) (by check_hits)
      (by check_hits) (by decide) h9 h

/-- A symmetric ternary component alone enforces the sharp quartic bound. -/
theorem card_le_of_weakOR_mod6_deg_four_of_symmetric_mod_three [Fintype ι]
    (P : MvPolynomial ι (ZMod 6)) (hd : P.totalDegree ≤ 4) (hW : WeaklyRepresentsOR P)
    (g : ℕ → ZMod 3) (hg : ∀ V : Finset ι,
      (ZMod.cast (eval (fun i => if i ∈ V then 1 else 0) P) : ZMod 3) = g V.card) :
    Fintype.card ι ≤ 36 := by
  obtain ⟨q, F, h, hq, hf, _, he⟩ := components P hd hW univ
  obtain ⟨h0, h0'⟩ := (h ∅ (empty_subset _)).mpr rfl
  obtain ⟨a,b,c,d,hv⟩ := weight_four (hf ()) (h0' ())
    (fun w => g w - ZMod.cast (eval (fun _ => 0) P)) (fun V => by rw [he, pt_eq, hg])
  by_contra! hc
  refine parity_obstruction (Z := 1 - q) hc (by total_degree)
    (by rw [eval_sub, map_one, h0, sub_zero]) a b c d ?_
  intro V hm hz
  have hn : eval (pt V) q ≠ 0 := by
    intro hq'
    have hem := (h V (subset_univ _)).mp ⟨hq', fun _ => (hv V hm).trans hz⟩
    rw [hem, card_empty] at hm
    omega
  rw [eval_sub, map_one, ZMod.eq_one_of_ne_zero hn, sub_self]

/-- The symmetric quartic cutoff, including arbitrary constant terms. -/
theorem exists_symmetric_weakOR_mod6_deg_four_iff (ι : Type*) [DecidableEq ι] [Fintype ι] :
    (∃ (P : MvPolynomial ι (ZMod 6)) (g : ℕ → ZMod 6),
      P.totalDegree ≤ 4 ∧ WeaklyRepresentsOR P ∧
      ∀ V : Finset ι, eval (fun i => if i ∈ V then 1 else 0) P = g V.card) ↔
      Fintype.card ι ≤ 36 := by
  constructor
  · rintro ⟨P,g,hd,hw,hg⟩
    exact card_le_of_weakOR_mod6_deg_four_of_symmetric_mod_three P hd hw
      (fun w => ZMod.cast (g w)) (fun V => by rw [hg])
  intro hc
  let E := esymm ι (ZMod 6)
  let P := C 3 * E 1 + E 2 + E 3 + E 4
  have he (V : Finset ι) : eval (pt V) P = quarticValue V.card 0 := by
    simp only [P, E, quarticValue, pt_eq, eval_add, eval_mul, eval_C, eval_esymm_indicator,
      Nat.choose_one_right, mul_zero, zero_mul, add_zero]
  refine ⟨P, fun w => quarticValue w 0, ?_, ?_, fun V => by rw [← pt_eq, he]⟩
  · have hd (i : ℕ) : (E i).totalDegree ≤ i := totalDegree_esymm_le _ _ i
    unfold P
    total_degree [hd 1, hd 2, hd 3, hd 4]
  intro V hv
  rw [← pt_eq, ← pt_empty, he, he, card_empty, show quarticValue 0 0 = 0 by decide]
  exact quartic_ne (card_pos.mpr (nonempty_of_ne_empty hv))
    ((card_le_univ V).trans hc) 0 (Or.inl rfl)

/-! ### Tools for every degree -/

/-- An odd family of non-origin ternary zeros needs an odd incidence with
some nonconstant binary monomial of degree at most d. -/
theorem exists_odd_incidence_of_weakOR_mod6 {d : ℕ}
    (P : MvPolynomial ι (ZMod 6)) (hd : P.totalDegree ≤ d) (hw : WeaklyRepresentsOR P)
    (Z : Finset (Finset ι)) (ho : Odd Z.card)
    (hz : ∀ V ∈ Z, V ≠ ∅ ∧
      (ZMod.cast (eval (fun i => if i ∈ V then 1 else 0) P) : ZMod 3) =
        ZMod.cast (eval (fun _ => 0) P)) :
    ∃ T : Finset ι, T.Nonempty ∧ T.card ≤ d ∧ Odd (Z.filter (T ⊆ ·)).card := by
  classical
  obtain ⟨q, F, h, hq, _, _, he⟩ := components P hd hw (Z.biUnion id)
  have hzero := ((h ∅ (empty_subset _)).mpr rfl).1
  have hone (V) (hv : V ∈ Z) : eval (pt V) q = 1 := by
    apply ZMod.eq_one_of_ne_zero
    intro hn
    apply (hz V hv).1
    apply (h V (fun i hi => mem_biUnion.mpr ⟨V, hv, hi⟩)).mp
    refine ⟨hn, fun j => ?_⟩
    cases j
    rw [he, pt_eq, (hz V hv).2, sub_self]
  by_contra! hbad
  have hsum (f : (ι → Bool) → ZMod 2) (hf : f ∈ lowDegree (ZMod 2) ι d) :
      ∑ V ∈ Z, f (fun i => decide (i ∈ V)) =
        (Z.card : ZMod 2) * f (fun i => decide (i ∈ (∅ : Finset ι))) := by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, ht, rfl⟩ := hg
      change T.card ≤ d at ht
      simp only [Cslib.BitString.monomial_apply, decide_eq_true_eq, ← subset_iff,
        ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rcases T.eq_empty_or_nonempty with rfl | hT
      · simp
      rw [ite_eq_right (fun he => hT.ne_empty (subset_empty.mp he)), mul_zero]
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      exact even_iff_two_dvd.mp (hbad T hT ht)
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply, sum_add_distrib, ha, hb, mul_add]
    | smul c g _ hg =>
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hg, mul_left_comm c]
  have hh : ∑ V ∈ Z, eval (pt V) q = (Z.card : ZMod 2) * eval (pt (∅ : Finset ι)) q :=
    hsum _ (eval_mem_lowDegree q hq)
  rw [sum_congr rfl hone, sum_const, nsmul_eq_mul, mul_one, hzero, mul_zero] at hh
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
    ((ZMod.natCast_eq_zero_iff _ _).mp hh))) ho

/-- A pair of affine digit functions that jointly distinguish the empty tag
is limited by the ordinary linear mod-six bound. -/
theorem card_le_of_affine_crt_detection [Fintype ι]
    (q : MvPolynomial ι (ZMod 2)) (F : MvPolynomial ι (ZMod 3))
    (hq : q.totalDegree ≤ 1) (hf : F.totalDegree ≤ 1)
    (h : ∀ V : Finset ι, V ≠ ∅ →
      eval (fun i => if i ∈ V then 1 else 0) q ≠ eval (fun _ => 0) q ∨
      eval (fun i => if i ∈ V then 1 else 0) F ≠ eval (fun _ => 0) F) :
    Fintype.card ι ≤ 5 := by
  let e : ZMod 6 ≃+* ZMod 2 × ZMod 3 :=
    ZMod.chineseRemainder (m := 2) (n := 3) (by decide)
  let label (V : Finset ι) := (eval (pt V) q, eval (pt V) F)
  let P : MvPolynomial ι (ZMod 6) :=
    ∑ i, C (e.symm (label {i} - label ∅)) * X i
  have he (V : Finset ι) : e (eval (pt V) P) = label V - label ∅ := by
    have hs : eval (pt V) P = ∑ i ∈ V, e.symm (label {i} - label ∅) := by
      simp only [P, pt_eq, map_sum, eval_mul, eval_C, eval_X, mul_ite, mul_one, mul_zero,
        ← sum_filter]
      simp
    rw [hs, map_sum]
    simp only [RingEquiv.apply_symm_apply]
    ext
    · simp only [label, Prod.fst_sum, Prod.fst_sub]
      rw [eval_affine hq V, add_sub_cancel_left]
    · simp only [label, Prod.snd_sum, Prod.snd_sub]
      rw [eval_affine hf V, add_sub_cancel_left]
  have hw : WeaklyRepresentsOR P := by
    intro V hv heq
    rw [← pt_eq, ← pt_empty] at heq
    have hV := he V
    rw [heq, he ∅, sub_self, eq_comm, sub_eq_zero] at hV
    have hh := h V hv
    rw [← pt_eq, ← pt_empty, ← pt_eq, ← pt_empty] at hh
    exact hh.elim (fun hn => hn (congrArg Prod.fst hV)) (fun hn => hn (congrArg Prod.snd hV))
  have hd : P.totalDegree ≤ 1 := by
    unfold P
    total_degree
  have hb := card_le_of_weakOR_mod6 P hd hw
  omega

/-- Changes in the two next-to-leading profile coefficients determine
a single nonzero shift in {1,...,5} on every nonempty tag. -/
theorem card_le_of_crt_profile_shifts [Fintype ι] (s : Finset ι → ℕ)
    (h0 : s ∅ = 0) (hs : ∀ V : Finset ι, V.Nonempty → 1 ≤ s V ∧ s V ≤ 5)
    (q : MvPolynomial ι (ZMod 2)) (F : MvPolynomial ι (ZMod 3))
    (hq : q.totalDegree ≤ 1) (hf : F.totalDegree ≤ 1)
    (h2 : ∀ V : Finset ι, eval (fun i => if i ∈ V then 1 else 0) q = (s V : ZMod 2))
    (h3 : ∀ V : Finset ι, eval (fun i => if i ∈ V then 1 else 0) F = 2 * (s V : ZMod 3)) :
    Fintype.card ι ≤ 5 := by
  apply card_le_of_affine_crt_detection q F hq hf
  intro V hv
  have ha : eval (fun _ => 0) q = 0 := by simpa [h0] using h2 ∅
  have hb : eval (fun _ => 0) F = 0 := by simpa [h0] using h3 ∅
  rw [ha, hb, h2, h3]
  have ht : ∀ j : Fin 6, 1 ≤ j.val →
      (j.val : ZMod 2) ≠ 0 ∨ 2 * (j.val : ZMod 3) ≠ 0 := by decide +kernel
  obtain ⟨hlo, hhi⟩ := hs V (nonempty_of_ne_empty hv)
  exact ht ⟨s V, by omega⟩ hlo

end Cslib.Circuits.Boolean.Mod6
