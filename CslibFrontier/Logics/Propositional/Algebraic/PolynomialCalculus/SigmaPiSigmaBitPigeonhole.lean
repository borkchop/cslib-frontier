/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import Mathlib.Analysis.SpecialFunctions.Exp
public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaSize
public import CslibFrontier.Logics.Propositional.Pigeonhole.Bit
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Logics.Propositional.Algebraic.BitPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Annihilator
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Size of semantic `ΣΠΣ` refutations of the bit pigeonhole principle

**Theorem 3.2** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. For `ℓ ≥ 12` and
`k = ⌊2 ^ ℓ / (192 ℓ)⌋`, every semantic `ΣΠΣ` refutation of the bit pigeonhole formula has more
than `exp (k ^ 2 / m) / 4` distinct non-zero product terms
(`exp_div_four_lt_ncard_productTerms_bitPigeonhole`). The report states the same bound as
`2 ^ Ω(n ^ 2 / (m ℓ ^ 2))` and, once `k ≥ n / (384 ℓ)`, as
`(1 / 4) exp(n ^ 2 / (384 ^ 2 m ℓ ^ 2))`. This file states the bound the proof gives. `ℓ ≥ 12` is
exactly the range in which `k ≥ 1`, that is `192 ℓ ≤ 2 ^ ℓ`. For `m ≤ 2 ^ ℓ` the formula is
satisfiable, so the existence of a refutation already forces `m > 2 ^ ℓ`.

If there were fewer product terms, Lemma 3.6 would supply a non-zero pigeon-linear `p` of degree at
most `k` annihilating every product term of rank greater than `3 ℓ (k + 1)`. Polynomial calculus on
the cube then derives `p` in degree `3 D`, with `D = 4 ℓ (k + 1)`. A maximum-degree monomial of `p`
names `t ≤ k` pigeons. Sending those pigeons to holes outside the quadrant of addresses whose first
two bits are `0`, and every other pigeon into that quadrant, leaves a copy of `BPHP` on `m - t`
pigeons and `2 ^ (ℓ - 2)` holes. Summing the pulled-back derivations cancels every monomial of `p`
except that maximum one. The constant `1` is therefore cube-derivable in degree `3 D`, so
`2 ^ (ℓ - 2) ≤ 6 D`, which the choice of `k` forbids. The size counts distinct non-zero product-term
functions, and each unordered pair of pigeons occurs once. A semantic line may also be the whole
cube.

## Main results

* `Cslib.Logic.PL.SemanticPC.exp_div_four_lt_ncard_productTerms_bitPigeonhole`: Theorem 3.2.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  Theorem 3.2 and its proof (pp. 20–23).
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Finsupp Module Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC

/-! ### Arithmetic -/

private theorem lt_pow_192 {ℓ : ℕ} (hℓ : 12 ≤ ℓ) : 192 * ℓ < 2 ^ ℓ := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h192 : 192 ≤ 2 ^ n := Nat.le_trans (by norm_num : 192 ≤ 2 ^ 12)
      (Nat.pow_le_pow_right (by decide) hn)
    calc
      192 * (n + 1) = 192 * n + 192 := by ring
      _ < 2 ^ n + 2 ^ n := Nat.add_lt_add_of_lt_of_le ih h192
      _ = 2 ^ (n + 1) := by rw [← two_mul, pow_succ, mul_comm]

private theorem six_mul_degree_lt {ℓ : ℕ} (hℓ : 12 ≤ ℓ) :
    let k := 2 ^ ℓ / (192 * ℓ)
    6 * (4 * ℓ * (k + 1)) < 2 ^ (ℓ - 2) := by
  intro k
  have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hhalf : 96 * ℓ * k ≤ 2 ^ (ℓ - 1) :=
    Nat.le_of_mul_le_mul_left (by
      calc
        2 * (96 * ℓ * k) = k * (192 * ℓ) := by ring
        _ ≤ 2 ^ ℓ := Nat.div_mul_le_self _ _
        _ = 2 * 2 ^ (ℓ - 1) := hpow) (by decide)
  have htail : 96 * ℓ < 2 ^ (ℓ - 1) :=
    Nat.lt_of_mul_lt_mul_left (by
      calc
        2 * (96 * ℓ) = 192 * ℓ := by ring
        _ < 2 ^ ℓ := lt_pow_192 hℓ
        _ = 2 * 2 ^ (ℓ - 1) := hpow)
  have hsum : 96 * ℓ * (k + 1) < 2 ^ ℓ := by
    calc
      96 * ℓ * (k + 1) = 96 * ℓ * k + 96 * ℓ := by ring
      _ < 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) := Nat.add_lt_add_of_le_of_lt hhalf htail
      _ = 2 ^ ℓ := by rw [← two_mul, ← hpow]
  have h4 : 4 * 2 ^ (ℓ - 2) = 2 ^ ℓ := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega
  have h24 : 24 * ℓ * (k + 1) < 2 ^ (ℓ - 2) :=
    Nat.lt_of_mul_lt_mul_left (by
      calc
        4 * (24 * ℓ * (k + 1)) = 96 * ℓ * (k + 1) := by ring
        _ < 2 ^ ℓ := hsum
        _ = 4 * 2 ^ (ℓ - 2) := h4.symm)
  simpa [show 6 * (4 * ℓ * (k + 1)) = 24 * ℓ * (k + 1) by ring] using h24

private theorem two_mul_k_le_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    2 * (2 ^ ℓ / (192 * ℓ)) ≤ 2 ^ (ℓ - 2) := by
  set k := 2 ^ ℓ / (192 * ℓ)
  have hmul : k * (192 * ℓ) ≤ 2 ^ ℓ := Nat.div_mul_le_self _ _
  have h8 : 8 * k ≤ k * (192 * ℓ) := by
    rw [mul_comm k]
    exact Nat.mul_le_mul_right _ (by omega)
  have hdiv : 2 ^ ℓ / 4 = 2 ^ (ℓ - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
  have : 2 * k ≤ 2 ^ ℓ / 4 := (Nat.le_div_iff_mul_le (by decide)).2 <| by
    have : (2 * k) * 4 = 8 * k := by ring
    rw [this]
    exact h8.trans hmul
  simpa [hdiv] using this

private theorem rank_le_degree {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) :
    k + 3 * ℓ * (k + 1) ≤ 4 * ℓ * (k + 1) := by
  have hk : k ≤ ℓ * (k + 1) := (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ hℓ)
  calc
    k + 3 * ℓ * (k + 1) ≤ ℓ * (k + 1) + 3 * ℓ * (k + 1) := Nat.add_le_add_right hk _
    _ = 4 * ℓ * (k + 1) := by ring

/-! ### Pigeon-linear expansion -/

private theorem eq_sum_monomial_of_mem_pigeonLinear {m ℓ k : ℕ}
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2} (hp : p ∈ pigeonLinear m ℓ k) :
    ∃ s : Finset (Finset (Fin m × Fin ℓ)),
      (∀ S ∈ s, IsPigeonSet k S) ∧ p = ∑ S ∈ s, monomial (ZMod 2) S := by
  classical
  obtain ⟨l, hl, hcomb⟩ := (mem_span_image_iff_linearCombination (R := ZMod 2)
    (v := fun S : Finset (Fin m × Fin ℓ) => monomial (ZMod 2) S)
    (s := {S | IsPigeonSet k S})).1 hp
  rw [linearCombination_apply] at hcomb
  refine ⟨l.support, fun S hS => ?_, ?_⟩
  · rw [Finsupp.mem_supported] at hl
    exact hl hS
  · rw [← hcomb, sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [eq_one_of_ne_zero _ (mem_support_iff.mp hS), one_smul]

/-! ### Hole labels outside the quadrant -/

private def partner {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : Fin ℓ :=
  if a.val = 0 then ⟨1, hℓ⟩ else ⟨0, by omega⟩

private theorem partner_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : partner hℓ a ≠ a := by
  intro h
  by_cases h0 : a.val = 0
  · have hv := congrArg Fin.val h
    simp only [partner, h0, ite_true] at hv
    exact absurd hv (by decide)
  · simp only [partner, h0] at h
    exact h0 (congrArg Fin.val h).symm

private theorem partner_blocks {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) {f : Fin ℓ → Bool}
    (hf : f (partner hℓ a) = true) :
    ¬ (f ⟨0, by omega⟩ = false ∧ f ⟨1, by omega⟩ = false) := by
  intro h
  unfold partner at hf
  split at hf <;> simp [hf] at h

private def quadrantBit {ℓ : ℕ} (extra : Fin (ℓ - 2) → Bool) (s : Fin ℓ) : Bool :=
  if h : s.val < 2 then false else extra ⟨s.val - 2, by have := s.isLt; omega⟩

private theorem quadrantBit_lt {ℓ : ℕ} (extra : Fin (ℓ - 2) → Bool) {s : Fin ℓ}
    (hs : s.val < 2) : quadrantBit extra s = false := by
  simp [quadrantBit, hs]

private theorem quadrantBit_blocks {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (extra : Fin (ℓ - 2) → Bool) :
    quadrantBit extra ⟨0, by omega⟩ = false ∧ quadrantBit extra ⟨1, by omega⟩ = false := by
  constructor <;> simp [quadrantBit]

private theorem open_filter {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ)
    (s : Fin ℓ → Finset Bool) (hs : s = Function.update (fun _ => univ) a {false}) :
    (univ.filter fun f : Fin ℓ → Bool => f a = false ∧ f (partner hℓ a) = true) =
      (Fintype.piFinset s).filter fun f => f (partner hℓ a) = true := by
  classical
  ext f
  constructor
  · intro hf
    rw [mem_filter] at hf
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hf.2.2⟩
    intro j
    by_cases hj : j = a
    · simp [hs, hj, Function.update_self, hf.2.1]
    · simp [hs, Function.update_of_ne hj]
  · intro hf
    rw [mem_filter] at hf
    have ha := Fintype.mem_piFinset.mp hf.1 a
    simp only [hs, Function.update_self, mem_singleton] at ha
    exact mem_filter.mpr ⟨mem_univ _, ha, hf.2⟩

private theorem open_prod {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ)
    (s : Fin ℓ → Finset Bool) (hs : s = Function.update (fun _ => univ) a {false}) :
    ∏ j ∈ univ.erase (partner hℓ a), #(s j) = 2 ^ (ℓ - 2) := by
  classical
  have hne : partner hℓ a ≠ a := partner_ne hℓ a
  have ha : a ∈ univ.erase (partner hℓ a) := mem_erase.2 ⟨hne.symm, mem_univ _⟩
  rw [← insert_erase ha, Finset.prod_insert (notMem_erase _ _)]
  have hone : #(s a) = 1 := by simp [hs, Function.update_self]
  have htwo : ∀ j ∈ (univ.erase (partner hℓ a)).erase a, #(s j) = 2 := by
    intro j hj
    simp only [hs, Function.update_of_ne (mem_erase.mp hj).1, card_univ, Fintype.card_bool]
  have hcard : #((univ.erase (partner hℓ a)).erase a) = ℓ - 2 := by
    rw [card_erase_of_mem ha, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  rw [hone, Finset.prod_congr rfl htwo, Finset.prod_const, hcard, one_mul]

private theorem card_openAt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) :
    #{f : Fin ℓ → Bool | f a = false ∧ f (partner hℓ a) = true} = 2 ^ (ℓ - 2) := by
  classical
  let s : Fin ℓ → Finset Bool := Function.update (fun _ => univ) a {false}
  have htrue : true ∈ s (partner hℓ a) := by simp [s, Function.update_of_ne (partner_ne hℓ a)]
  rw [open_filter hℓ a s rfl, Fintype.card_filter_piFinset_eq_of_mem s _ htrue,
    open_prod hℓ a s rfl]

private theorem extend_clash {m ℓ : ℕ} (r : Fin m × Fin ℓ)
    {M : Finset (Fin m × Fin ℓ)} (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (f : Fin ℓ → Bool) {used : Finset (Fin ℓ → Bool)}
    (hused : used = (univ : Finset ({p // p ∈ M} × Bool)).image fun x => addr x.1 x.2)
    (hfresh : ∀ b, Function.update f r.2 b ∉ used)
    (addr' : {p // p ∈ insert r M} → Bool → Fin ℓ → Bool)
    (haddr : ∀ p b, addr' p b = if h : p.val = r then Function.update f r.2 b
      else addr ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩ b)
    {p q : {x // x ∈ insert r M}} (hp : p.val = r) (hq : q.val ≠ r) (b c : Bool)
    (hEq : addr' p b = addr' q c) : False := by
  apply hfresh b
  have hqu : addr' q c ∈ used := by
    rw [haddr, hused]
    simp only [hq]
    exact mem_image.mpr ⟨(⟨q.val, mem_of_mem_insert_of_ne q.property hq⟩, c), mem_univ _, rfl⟩
  rw [← hEq] at hqu
  simpa [haddr, hp, dite_eq_left] using hqu

private theorem extend_inj {m ℓ : ℕ} (r : Fin m × Fin ℓ)
    {M : Finset (Fin m × Fin ℓ)} (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (hinj : ∀ p b q c, addr p b = addr q c → p = q ∧ b = c)
    (f : Fin ℓ → Bool) (used : Finset (Fin ℓ → Bool))
    (hused : used = (univ : Finset ({p // p ∈ M} × Bool)).image fun x => addr x.1 x.2)
    (hfresh : ∀ b, Function.update f r.2 b ∉ used)
    (addr' : {p // p ∈ insert r M} → Bool → Fin ℓ → Bool)
    (haddr : ∀ p b, addr' p b = if h : p.val = r then Function.update f r.2 b
      else addr ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩ b) :
    ∀ p b q c, addr' p b = addr' q c → p = q ∧ b = c := by
  intro p b q c hEq
  by_cases hp : p.val = r <;> by_cases hq : q.val = r
  · have hb : b = c := by
      have := congrFun hEq r.2
      simp only [haddr, hp, hq, dite_eq_left, Function.update_self] at this
      exact this
    exact ⟨Subtype.ext (hp.trans hq.symm), hb⟩
  · exact (extend_clash r addr f hused hfresh addr' haddr hp hq b c hEq).elim
  · exact (extend_clash r addr f hused hfresh addr' haddr hq hp c b hEq.symm).elim
  · have hold := hinj ⟨p.val, mem_of_mem_insert_of_ne p.property hp⟩ b
      ⟨q.val, mem_of_mem_insert_of_ne q.property hq⟩ c (by simpa [haddr, hp, hq] using hEq)
    exact ⟨Subtype.ext (by simpa using congrArg Subtype.val hold.1), hold.2⟩

private theorem open_has_room {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ)
    {used : Finset (Fin ℓ → Bool)} {n : ℕ} (hused : #used ≤ 2 * n)
    (hc : 2 * n + 2 ≤ 2 ^ (ℓ - 2)) :
    #(used.image fun u => Function.update u a false) <
      #(univ.filter fun g : Fin ℓ → Bool => g a = false ∧ g (partner hℓ a) = true) := by
  classical
  let openAt := univ.filter fun g : Fin ℓ → Bool => g a = false ∧ g (partner hℓ a) = true
  have hcard : #openAt = 2 ^ (ℓ - 2) := by simpa [openAt] using card_openAt hℓ a
  have hlt : 2 * n < 2 ^ (ℓ - 2) :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hc
  calc
    #(used.image fun u => Function.update u a false) ≤ #used := card_image_le
    _ ≤ 2 * n := hused
    _ < #openAt := by rw [hcard]; exact hlt

private theorem update_not_used {ℓ : ℕ} {r : Fin ℓ} {f : Fin ℓ → Bool}
    {used : Finset (Fin ℓ → Bool)} (hfA : f r = false)
    (hbad : f ∉ used.image fun u => Function.update u r false) (b : Bool) :
    Function.update f r b ∉ used := by
  intro hmem
  apply hbad
  have hback : Function.update (Function.update f r b) r false = f := by
    ext s
    by_cases hs : s = r <;> simp [hs, hfA]
  rw [← hback]
  exact mem_image.mpr ⟨_, hmem, rfl⟩

private theorem extend_addr {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r : Fin m × Fin ℓ)
    {M : Finset (Fin m × Fin ℓ)} (hr : r ∉ M)
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (hbit : ∀ p b, addr p b p.val.2 = b)
    (htrue : ∀ p b, addr p b (partner hℓ p.val.2) = true)
    (hstable : ∀ p b s, s ≠ p.val.2 → addr p b s = addr p false s)
    (hinj : ∀ p b q c, addr p b = addr q c → p = q ∧ b = c)
    (hc : 2 * #(insert r M) ≤ 2 ^ (ℓ - 2)) :
    ∃ addr' : {p // p ∈ insert r M} → Bool → Fin ℓ → Bool,
      (∀ p b, addr' p b p.val.2 = b) ∧
      (∀ p b, addr' p b (partner hℓ p.val.2) = true) ∧
      (∀ p b s, s ≠ p.val.2 → addr' p b s = addr' p false s) ∧
      (∀ p b q c, addr' p b = addr' q c → p = q ∧ b = c) := by
  classical
  let used : Finset (Fin ℓ → Bool) :=
    (univ : Finset ({p // p ∈ M} × Bool)).image fun x => addr x.1 x.2
  have hused : #used ≤ 2 * #M := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    omega
  let openAt := univ.filter fun g : Fin ℓ → Bool =>
    g r.2 = false ∧ g (partner hℓ r.2) = true
  let bad := used.image fun u => Function.update u r.2 false
  have hroom : #bad < #openAt := by
    have hadd : 2 * #M + 2 ≤ 2 ^ (ℓ - 2) := by
      rw [card_insert_of_notMem hr, Nat.mul_succ] at hc
      omega
    simpa [openAt, bad] using open_has_room hℓ r.2 hused hadd
  have hpos : 0 < #(openAt \ bad) := by
    rw [card_sdiff]
    exact Nat.sub_pos_of_lt (lt_of_le_of_lt (card_le_card inter_subset_left) hroom)
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  have hfA : f r.2 = false ∧ f (partner hℓ r.2) = true := (mem_filter.mp (mem_sdiff.mp hf).1).2
  have hfresh (b) : Function.update f r.2 b ∉ used :=
    update_not_used hfA.1 (mem_sdiff.mp hf).2 b
  let addr' : {p // p ∈ insert r M} → Bool → Fin ℓ → Bool := fun p b =>
    if h : p.val = r then Function.update f r.2 b
    else addr ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩ b
  refine ⟨addr', ?_, ?_, ?_, ?_⟩
  · intro p b
    by_cases h : p.val = r
    · simp [addr', h, Function.update_self]
    · simpa [addr', h] using hbit ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩ b
  · intro p b
    by_cases h : p.val = r
    · have hne := partner_ne hℓ r.2
      simp [addr', h, Function.update_of_ne hne, hfA.2]
    · simpa [addr', h] using htrue ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩ b
  · intro p b s hs
    by_cases h : p.val = r
    · have hs' : s ≠ r.2 := by simpa [h] using hs
      simp only [addr', h, dite_eq_left]
      rw [Function.update_of_ne hs', Function.update_of_ne hs']
    · simpa [addr', h] using hstable ⟨p.val, mem_of_mem_insert_of_ne p.property h⟩ b s hs
  · exact extend_inj r addr hinj f used rfl hfresh addr' fun p b => by
      by_cases h : p.val = r <;> simp [addr', h]

private theorem exists_addr {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ))) (hc : 2 * #M ≤ 2 ^ (ℓ - 2)) :
    ∃ addr : {p // p ∈ M} → Bool → Fin ℓ → Bool,
      (∀ p b, addr p b p.val.2 = b) ∧
      (∀ p b, addr p b (partner hℓ p.val.2) = true) ∧
      (∀ p b s, s ≠ p.val.2 → addr p b s = addr p false s) ∧
      (∀ p b q c, addr p b = addr q c → p = q ∧ b = c) := by
  classical
  induction M using Finset.induction with
  | empty =>
    exact ⟨fun p => (notMem_empty _ p.property).elim,
      fun p => (notMem_empty _ p.property).elim,
      fun p => (notMem_empty _ p.property).elim,
      fun p => (notMem_empty _ p.property).elim,
      fun p => (notMem_empty _ p.property).elim⟩
  | @insert r M hr ih =>
    have hM' : Set.InjOn Prod.fst (M : Set _) := fun a ha b hb heq =>
      hM (mem_insert_of_mem ha) (mem_insert_of_mem hb) heq
    have hc' : 2 * #M ≤ 2 ^ (ℓ - 2) := by rw [card_insert_of_notMem hr] at hc; omega
    obtain ⟨addr, hbit, htrue, hstable, hinj⟩ := ih hM' hc'
    exact extend_addr hℓ r hr addr hbit htrue hstable hinj hc

/-! ### The quadrant embedding -/

private theorem unique_hit {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (↑M : Set (Fin m × Fin ℓ))) {i : Fin m}
    (h : ∃ p ∈ M, p.1 = i) :
    ∃! p, p ∈ M ∧ p.1 = i := by
  obtain ⟨p, hp, hp1⟩ := h
  refine ⟨p, ⟨hp, hp1⟩, ?_⟩
  rintro q ⟨hq, hq1⟩
  exact hM hq hp (hq1.trans hp1.symm)

private noncomputable def quadrantEmbed {m ℓ : ℕ} (M : Finset (Fin m × Fin ℓ))
    (hM : Set.InjOn Prod.fst (↑M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) (v : Fin m × Fin ℓ) : Bool :=
  if h : ∃ p ∈ M, p.1 = v.1 then
    let q := M.choose (fun p => p.1 = v.1) (unique_hit hM h)
    addr ⟨q, M.choose_mem _ _⟩ (β ⟨q, M.choose_mem _ _⟩) v.2
  else
    let queried := M.image Prod.fst
    let free := (queriedᶜ).orderIsoOfFin (by rw [card_compl, Fintype.card_fin])
    quadrantBit (fun u => σ (free.symm ⟨v.1, mem_compl.2 (by
      simpa [queried, mem_image] using h)⟩, u)) v.2

private theorem embed_queried {m ℓ : ℕ} (M : Finset (Fin m × Fin ℓ))
    (hM : Set.InjOn Prod.fst (↑M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (σ) {i : Fin m} (h : ∃ p ∈ M, p.1 = i) (s : Fin ℓ) :
    quadrantEmbed M hM addr β σ (i, s) =
      addr ⟨M.choose (fun p => p.1 = i) (unique_hit hM h), M.choose_mem _ _⟩
        (β ⟨M.choose (fun p => p.1 = i) (unique_hit hM h), M.choose_mem _ _⟩) s := by
  simp [quadrantEmbed, h]

private theorem embed_free {m ℓ : ℕ} (M : Finset (Fin m × Fin ℓ))
    (hM : Set.InjOn Prod.fst (↑M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (σ) {i : Fin m} (h : ∀ p ∈ M, p.1 ≠ i) (s : Fin ℓ) :
    quadrantEmbed M hM addr β σ (i, s) =
      quadrantBit (fun u => σ ((((M.image Prod.fst)ᶜ).orderIsoOfFin
        (by rw [card_compl, Fintype.card_fin])).symm ⟨i,
          mem_compl.2 (by
            intro hmem
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
            exact h p hp rfl)⟩, u)) s := by
  have hnot : ¬ ∃ p ∈ M, p.1 = i := by
    intro ⟨p, hp, hp1⟩
    exact h p hp hp1
  simp [quadrantEmbed, hnot]

private theorem sum_prod_bit_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ β : ι → Bool, ∏ i, bitVal (ZMod 2) (β i) = 1 := by
  classical
  let f : (ι → Bool) → ZMod 2 := fun β => ∏ i, bitVal (ZMod 2) (β i)
  suffices ∑ β, f β = f (fun _ => true) by simpa [f, bitVal] using this
  refine Finset.sum_eq_single (fun _ => true) (fun β _ hβ => ?_)
    (fun h => absurd (mem_univ _) h)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
  simp only [f]
  rw [Finset.prod_eq_zero (mem_univ i)]
  cases hβi : β i <;> simp [bitVal, hβi] at hi ⊢

private noncomputable def bitAxioms (m ℓ : ℕ) : Set ((Fin m × Fin ℓ → Bool) → ZMod 2) :=
  evalCubeHom (Fin m × Fin ℓ) (ZMod 2) '' {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}

private theorem bitAxioms_degree {m ℓ : ℕ} {f : (Fin m × Fin ℓ → Bool) → ZMod 2}
    (hf : f ∈ bitAxioms m ℓ) : f ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) (2 * ℓ) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  rw [lowDegree_eq_map_restrictTotalDegree]
  refine ⟨c.toBoolPoly (ZMod 2), (MvPolynomial.mem_restrictTotalDegree _ _ _).2 ?_, rfl⟩
  obtain ⟨i, i', a, -, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
  exact (Clause.totalDegree_toBoolPoly_le _).trans (by simp [CNF.length_bitHoleClause])

private theorem degree_clock_le {ℓ D k : ℕ} (hD : k + 3 * ℓ * (k + 1) ≤ D) :
    3 * (k + max (2 * ℓ) (3 * ℓ * (k + 1))) ≤ 3 * D := by
  have hd0 : 2 * ℓ ≤ 3 * ℓ * (k + 1) := by
    calc
      2 * ℓ ≤ 3 * ℓ := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 3 * ℓ * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  rw [max_eq_right hd0]
  exact Nat.mul_le_mul_left _ hD

private theorem cube_of_refutation {m ℓ D k : ℕ}
    (hD : k + 3 * ℓ * (k + 1) ≤ D) {t : ℕ}
    {π : Fin t → SigmaPiSigma (Fin m × Fin ℓ)}
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' bitAxioms m ℓ)
      (fun j => {x | (π j).eval x = 0}))
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) k)
    (hann : ∀ j, ∀ T ∈ π j, 3 * ℓ * (k + 1) < T.rank → T.eval * p = 0) :
    p ∈ cubeDerivable (bitAxioms m ℓ) (3 * D) := by
  let P : Fin t → (Fin m × Fin ℓ → Bool) → ZMod 2 := fun j => (π j).eval
  let Q : Fin t → (Fin m × Fin ℓ → Bool) → ZMod 2 := fun j => p * P j
  have hQ (j) : Q j ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) (k + 3 * ℓ * (k + 1)) :=
    mul_eval_mem_lowDegree hp (π j) fun T hT hr => hann j T hT hr
  have hπ' := hπ.preimage (Subtype.val : ↥(Set.univ : Set (Fin m × Fin ℓ → Bool)) → _)
  rw [Set.image_image] at hπ'
  have hmul := mem_cubeDerivableModulo_of_mul_lines (I := ⊥) (Ω := Set.univ)
    (fun _ _ => Set.mem_univ _) (d₀ := 2 * ℓ) (d := 3 * ℓ * (k + 1))
    (fun g hg => ⟨g, bitAxioms_degree hg, by simp⟩) hp
    (fun j => ⟨lowDegree_mono (by omega) (hQ j), by simp [Q, P]⟩) hπ'
  exact cubeDerivable_mono subset_rfl (degree_clock_le hD) (by simpa using hmul)

private theorem embed_trichotomy {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool) (v : Fin m × Fin ℓ) :
    (fun σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool =>
        bitVal (ZMod 2) (quadrantEmbed M hM addr β σ v)) = 0 ∨
      (fun σ => bitVal (ZMod 2) (quadrantEmbed M hM addr β σ v)) = 1 ∨
      ∃ u, ∀ σ, bitVal (ZMod 2) (quadrantEmbed M hM addr β σ v) = bitVal (ZMod 2) (σ u) := by
  classical
  by_cases h : ∃ p ∈ M, p.1 = v.1
  · let q := M.choose (fun p => p.1 = v.1) (unique_hit hM h)
    have hconst σ : quadrantEmbed M hM addr β σ v =
        addr ⟨q, M.choose_mem _ _⟩ (β ⟨q, M.choose_mem _ _⟩) v.2 := by
      simpa [q] using embed_queried M hM addr β σ h v.2
    cases hbit : addr ⟨q, M.choose_mem _ _⟩ (β ⟨q, M.choose_mem _ _⟩) v.2
    · left
      funext σ
      rw [hconst σ, hbit, bitVal_false]
      rfl
    · right; left
      funext σ
      rw [hconst σ, hbit, bitVal_true]
      rfl
  · by_cases hs : v.2.val < 2
    · left
      funext σ
      rw [embed_free M hM addr β σ (fun p hp hp1 => h ⟨p, hp, hp1⟩) v.2, quadrantBit_lt _ hs,
        bitVal_false]
      rfl
    · right; right
      let queried := M.image Prod.fst
      let free := (queriedᶜ).orderIsoOfFin (by rw [card_compl, Fintype.card_fin])
      refine ⟨(free.symm ⟨v.1, mem_compl.2 ?_⟩, ⟨v.2.val - 2, by have := v.2.isLt; omega⟩), ?_⟩
      · intro hmem
        obtain ⟨p, hp, hp1⟩ := mem_image.mp hmem
        exact h ⟨p, hp, hp1⟩
      · intro σ
        rw [embed_free M hM addr β σ (fun p hp hp1 => h ⟨p, hp, hp1⟩) v.2]
        simp [quadrantBit, hs, free, queried]

private theorem pull_bit {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (v : Fin m × Fin ℓ) :
    (fun σ => bitVal (ZMod 2) (quadrantEmbed M hM addr β σ v)) ∈
      lowDegree (ZMod 2) (Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2)) 1 := by
  classical
  rcases embed_trichotomy hℓ hM addr β v with h0 | h1 | ⟨u, hu⟩
  · simp [h0]
  · simpa [h1] using one_mem_lowDegree 1
  · simpa [show (fun σ => bitVal (ZMod 2) (quadrantEmbed M hM addr β σ v)) =
      fun σ => bitVal (ZMod 2) (σ u) from funext hu] using bitVal_mem_lowDegree u

private theorem pull_axiom {m ℓ E : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (haxiom : ∀ f ∈ bitAxioms m ℓ,
      (fun σ => f (quadrantEmbed M hM addr β σ)) = 0 ∨
        (fun σ => f (quadrantEmbed M hM addr β σ)) ∈
          bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2))
    (hbit : ∀ v, (fun σ => bitVal (ZMod 2) (quadrantEmbed M hM addr β σ v)) ∈
      lowDegree (ZMod 2) (Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2)) 1)
    (f : (Fin m × Fin ℓ → Bool) → ZMod 2) (hf : f ∈ bitAxioms m ℓ)
    (hd : f ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) E) :
    f ∈ (cubeDerivable (bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2)) E).comap
      (LinearMap.funLeft (ZMod 2) (ZMod 2) (quadrantEmbed M hM addr β)) := by
  classical
  let φ := quadrantEmbed M hM addr β
  simp only [Submodule.mem_comap]
  rcases haxiom f hf with h0 | hmem
  · have h0' : f ∘ φ = 0 := by ext σ; exact congrFun h0 σ
    rw [show LinearMap.funLeft (ZMod 2) (ZMod 2) φ f = 0 by simpa [φ, LinearMap.funLeft] using h0']
    exact Submodule.zero_mem _
  · exact mem_cubeDerivable_of_mem hmem (comp_mem_lowDegree hbit hd)

private theorem pull_var {m ℓ E : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (hbit : ∀ v, (fun σ => bitVal (ZMod 2) (quadrantEmbed M hM addr β σ v)) ∈
      lowDegree (ZMod 2) (Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2)) 1)
    (v : Fin m × Fin ℓ) (q : (Fin m × Fin ℓ → Bool) → ZMod 2)
    (hq : q ∈ (cubeDerivable (bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2)) E).comap
      (LinearMap.funLeft (ZMod 2) (ZMod 2) (quadrantEmbed M hM addr β)))
    (hd : (fun x => bitVal (ZMod 2) (x v)) * q ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) E) :
    (fun x => bitVal (ZMod 2) (x v)) * q ∈
      (cubeDerivable (bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2)) E).comap
        (LinearMap.funLeft (ZMod 2) (ZMod 2) (quadrantEmbed M hM addr β)) := by
  classical
  let φ := quadrantEmbed M hM addr β
  simp only [Submodule.mem_comap]
  rcases embed_trichotomy hℓ hM addr β v with h0 | h1 | ⟨u, hu⟩
  · have : LinearMap.funLeft (ZMod 2) (ZMod 2) φ ((fun x => bitVal (ZMod 2) (x v)) * q) = 0 := by
      funext σ; simp [φ, LinearMap.funLeft, congrFun h0 σ]
    rw [this]; exact Submodule.zero_mem _
  · have : LinearMap.funLeft (ZMod 2) (ZMod 2) φ ((fun x => bitVal (ZMod 2) (x v)) * q) =
        LinearMap.funLeft (ZMod 2) (ZMod 2) φ q := by
      funext σ; simp [φ, LinearMap.funLeft, congrFun h1 σ]
    rw [this]
    simpa using hq
  · have hfun : LinearMap.funLeft (ZMod 2) (ZMod 2) φ ((fun x => bitVal (ZMod 2) (x v)) * q) =
        (fun σ => bitVal (ZMod 2) (σ u)) * LinearMap.funLeft (ZMod 2) (ZMod 2) φ q := by
      funext σ; simp [φ, hu, LinearMap.funLeft, Pi.mul_apply]
    rw [hfun]
    exact bitVal_mul_mem_cubeDerivable hq (by rw [← hfun]; exact comp_mem_lowDegree hbit hd)

private theorem pullback_embed {m ℓ E : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (haxiom : ∀ f ∈ bitAxioms m ℓ,
      (fun σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool =>
          f (quadrantEmbed M hM addr β σ)) = 0 ∨
        (fun σ => f (quadrantEmbed M hM addr β σ)) ∈
          bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2))
    {g : (Fin m × Fin ℓ → Bool) → ZMod 2}
    (hg : g ∈ cubeDerivable (bitAxioms m ℓ) E) :
    (fun σ => g (quadrantEmbed M hM addr β σ)) ∈
      cubeDerivable (bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2)) E := by
  classical
  let φ := quadrantEmbed M hM addr β
  let small := bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2)
  have hbit := pull_bit hℓ hM addr β
  exact cubeDerivable_le (F := bitAxioms m ℓ) (k := E)
    (M := (cubeDerivable small E).comap (LinearMap.funLeft (ZMod 2) (ZMod 2) φ))
    (fun f hf hd => pull_axiom hM addr β haxiom hbit f hf hd)
    (fun v q hq hd => pull_var hℓ hM addr β hbit v q hq hd) hg

private theorem eval_hole {m ℓ : ℕ} (i i' : Fin m) (a : Fin ℓ → Bool)
    (x : Fin m × Fin ℓ → Bool) :
    evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) x =
      if (fun t => x (i, t)) = a ∧ (fun t => x (i', t)) = a then 1 else 0 := by
  rw [evalCubeHom_apply, Clause.eval_toBoolPoly]
  by_cases h : (fun t => x (i, t)) = a ∧ (fun t => x (i', t)) = a
  · have he : (CNF.bitHoleClause i i' a).eval x = false := by
      rw [← Bool.not_eq_true]
      intro ht
      rw [CNF.eval_bitHoleClause] at ht
      exact ht.elim (fun hne => hne h.1) (fun hne => hne h.2)
    simp [he, h]
  · have he : (CNF.bitHoleClause i i' a).eval x = true := by
      rw [CNF.eval_bitHoleClause]
      exact not_and_or.mp h
    simp [he, h]

private theorem embed_not_quadrant {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (htrue : ∀ p b, addr p b (partner hℓ p.val.2) = true)
    (β : {p // p ∈ M} → Bool) (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool)
    {i : Fin m} (hi : ∃ p ∈ M, p.1 = i) :
    ¬ ((fun s => quadrantEmbed M hM addr β σ (i, s)) ⟨0, by omega⟩ = false ∧
        (fun s => quadrantEmbed M hM addr β σ (i, s)) ⟨1, by omega⟩ = false) := by
  classical
  let q := M.choose (fun p => p.1 = i) (unique_hit hM hi)
  have hmem := M.choose_mem (fun p => p.1 = i) (unique_hit hM hi)
  have haddr : (fun s => quadrantEmbed M hM addr β σ (i, s)) =
      addr ⟨q, hmem⟩ (β ⟨q, hmem⟩) := by
    funext s
    exact embed_queried M hM addr β σ hi s
  rw [haddr]
  exact partner_blocks hℓ q.2 (htrue ⟨q, hmem⟩ (β ⟨q, hmem⟩))

private theorem embed_is_quadrant {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) {i : Fin m}
    (hi : ∀ p ∈ M, p.1 ≠ i) :
    (fun s => quadrantEmbed M hM addr β σ (i, s)) ⟨0, by omega⟩ = false ∧
      (fun s => quadrantEmbed M hM addr β σ (i, s)) ⟨1, by omega⟩ = false := by
  constructor
  · change quadrantEmbed M hM addr β σ (i, ⟨0, by omega⟩) = false
    rw [embed_free M hM addr β σ hi]
    exact (quadrantBit_blocks hℓ _).1
  · change quadrantEmbed M hM addr β σ (i, ⟨1, by omega⟩) = false
    rw [embed_free M hM addr β σ hi]
    exact (quadrantBit_blocks hℓ _).2

private theorem queried_pair_zero {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (hinjA : ∀ p b q c, addr p b = addr q c → p = q ∧ b = c) (β : {p // p ∈ M} → Bool)
    {i i' : Fin m} (hlt : i < i') (hi : ∃ p ∈ M, p.1 = i) (hi' : ∃ p ∈ M, p.1 = i')
    (a : Fin ℓ → Bool) :
    (fun σ => evalCubeHom _ _ ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
        (quadrantEmbed M hM addr β σ)) = 0 := by
  classical
  funext σ
  rw [eval_hole]; apply ite_eq_right_iff.mpr; intro hboth; exfalso
  let qi := M.choose (fun p => p.1 = i) (unique_hit hM hi)
  let qi' := M.choose (fun p => p.1 = i') (unique_hit hM hi')
  have heq : addr ⟨qi, M.choose_mem _ _⟩ (β ⟨qi, M.choose_mem _ _⟩) =
      addr ⟨qi', M.choose_mem _ _⟩ (β ⟨qi', M.choose_mem _ _⟩) := by
    funext s
    rw [← embed_queried M hM addr β σ hi s, ← embed_queried M hM addr β σ hi' s]
    exact congrFun (hboth.1.trans hboth.2.symm) s
  have hs := congrArg Prod.fst (congrArg Subtype.val (hinjA _ _ _ _ heq).1)
  exact hlt.ne (((M.choose_spec (fun p => p.1 = i) _).2).symm.trans
    (hs.trans (M.choose_spec (fun p => p.1 = i') _).2))

private theorem bit_of_tail {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (σ) {i : Fin m} (hi : ¬ ∃ p ∈ M, p.1 = i) {a : Fin ℓ → Bool}
    (h0 : a ⟨0, by omega⟩ = false) (h1 : a ⟨1, by omega⟩ = false)
    {tail : Fin (ℓ - 2) → Bool} {j : Fin (m - #(M.image Prod.fst))}
    (hsig : ∀ u, σ (j, u) = tail u)
    (htail : ∀ u, tail u = a ⟨u.val + 2, by have := u.isLt; omega⟩)
    (hidx : ∀ u, σ (j, u) =
      σ ((((M.image Prod.fst)ᶜ).orderIsoOfFin (by rw [card_compl, Fintype.card_fin])).symm
        ⟨i, by
          rw [mem_compl]
          intro hmem
          obtain ⟨p, hp, hp1⟩ := mem_image.mp hmem
          exact hi ⟨p, hp, hp1⟩⟩, u))
    (s : Fin ℓ) : quadrantEmbed M hM addr β σ (i, s) = a s := by
  by_cases hs : s.val < 2
  · rw [embed_free M hM addr β σ (fun p hp hp1 => hi ⟨p, hp, hp1⟩), quadrantBit_lt _ hs]
    rcases s with ⟨n, hn⟩
    interval_cases n <;> simp [h0, h1]
  · have hu : s.val - 2 < ℓ - 2 := by omega
    have hback : (⟨s.val - 2, hu⟩ : Fin (ℓ - 2)).val + 2 = s.val := by
      rw [Fin.val_mk]; exact Nat.sub_add_cancel (not_lt.mp hs)
    rw [embed_free M hM addr β σ (fun p hp hp1 => hi ⟨p, hp, hp1⟩), quadrantBit,
      dite_eq_right hs, ← hidx, hsig, htail]
    exact congrArg a (Fin.ext hback)

private theorem outside_zero {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    (i i' : Fin m) (hi : ¬ ∃ p ∈ M, p.1 = i) (a : Fin ℓ → Bool)
    (ha : ¬ (a ⟨0, by omega⟩ = false ∧ a ⟨1, by omega⟩ = false)) :
    (fun σ => evalCubeHom _ _ ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
        (quadrantEmbed M hM addr β σ)) = 0 := by
  funext σ
  rw [eval_hole]
  apply ite_eq_right_iff.mpr
  intro hboth
  exfalso
  have hq := embed_is_quadrant hℓ hM addr β σ (fun p hp hp1 => hi ⟨p, hp, hp1⟩)
  apply ha
  constructor
  · rw [← hboth.1]; exact hq.1
  · rw [← hboth.1]; exact hq.2

private theorem free_or {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (β : {p // p ∈ M} → Bool)
    {i i' : Fin m} (hi : ¬ ∃ p ∈ M, p.1 = i) (hi' : ¬ ∃ p ∈ M, p.1 = i')
    (hlt : i < i') (a : Fin ℓ → Bool) :
    (fun σ => evalCubeHom (Fin m × Fin ℓ) (ZMod 2)
        ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) (quadrantEmbed M hM addr β σ)) = 0 ∨
      (fun σ => evalCubeHom (Fin m × Fin ℓ) (ZMod 2)
        ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) (quadrantEmbed M hM addr β σ)) ∈
        bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2) := by
  have ⟨hz, ho⟩ : 0 < ℓ ∧ 1 < ℓ := by omega
  by_cases ha : a ⟨0, hz⟩ = false ∧ a ⟨1, ho⟩ = false
  case pos =>
    right
    let queried := M.image Prod.fst
    let free := (queriedᶜ).orderIsoOfFin (by rw [card_compl, Fintype.card_fin])
    have hci : i ∈ queriedᶜ := by
      rw [mem_compl]
      intro hmem
      obtain ⟨p, hp, hp1⟩ := mem_image.mp hmem
      exact hi ⟨p, hp, hp1⟩
    have hci' : i' ∈ queriedᶜ := by
      rw [mem_compl]
      intro hmem
      obtain ⟨p, hp, hp1⟩ := mem_image.mp hmem
      exact hi' ⟨p, hp, hp1⟩
    let j : Fin (m - #queried) := free.symm ⟨i, hci⟩
    let j' : Fin (m - #queried) := free.symm ⟨i', hci'⟩
    have hlt' : j < j' :=
      free.symm.lt_iff_lt.2 (show (⟨i, hci⟩ : {x // x ∈ queriedᶜ}) < ⟨i', hci'⟩ from hlt)
    let tail : Fin (ℓ - 2) → Bool := fun u => a ⟨u.val + 2, by omega⟩
    refine ⟨(CNF.bitHoleClause j j' tail).toBoolPoly (ZMod 2), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨_, CNF.mem_bitPigeonhole.2 ⟨j, j', tail, hlt', rfl⟩, rfl⟩
    · funext σ
      rw [eval_hole, eval_hole]
      congr 1
      apply propext
      constructor
      · intro hsmall
        constructor
        · funext s
          exact bit_of_tail hℓ hM addr β σ hi ha.1 ha.2 (congrFun hsmall.1)
            (by intro u; rfl) (fun u => rfl) s
        · funext s
          exact bit_of_tail hℓ hM addr β σ hi' ha.1 ha.2 (congrFun hsmall.2)
            (by intro u; rfl) (fun u => rfl) s
      · intro hbig
        constructor
        · funext u
          have hu : u.val + 2 < ℓ := by have := u.isLt; omega
          have hbit := congrFun hbig.1 ⟨u.val + 2, hu⟩
          rw [embed_free M hM addr β σ (fun p hp hp1 => hi ⟨p, hp, hp1⟩)] at hbit
          rw [quadrantBit, dite_eq_right (by omega : ¬ u.val + 2 < 2)] at hbit
          simpa [tail, j, free, queried] using hbit
        · funext u
          have hu : u.val + 2 < ℓ := by have := u.isLt; omega
          have hbit := congrFun hbig.2 ⟨u.val + 2, hu⟩
          rw [embed_free M hM addr β σ (fun p hp hp1 => hi' ⟨p, hp, hp1⟩)] at hbit
          rw [quadrantBit, dite_eq_right (by omega : ¬ u.val + 2 < 2)] at hbit
          simpa [tail, j', free, queried] using hbit
  case neg => exact Or.inl (outside_zero hℓ hM addr β i i' hi a ha)


private theorem mixed_left {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (htrue : ∀ p b, addr p b (partner hℓ p.val.2) = true) (β : {p // p ∈ M} → Bool)
    (i i' : Fin m) (a : Fin ℓ → Bool) (hi : ∃ p ∈ M, p.1 = i) (hi' : ¬ ∃ p ∈ M, p.1 = i') :
    (fun σ => evalCubeHom _ _ ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
        (quadrantEmbed M hM addr β σ)) = 0 := by
  funext σ
  rw [eval_hole]
  apply ite_eq_right_iff.mpr
  intro hboth
  exfalso
  have hq := embed_is_quadrant hℓ hM addr β σ (fun p hp hp1 => hi' ⟨p, hp, hp1⟩)
  apply embed_not_quadrant hℓ hM addr htrue β σ hi
  constructor
  · rw [hboth.1, ← hboth.2]; exact hq.1
  · rw [hboth.1, ← hboth.2]; exact hq.2

private theorem mixed_right {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (htrue : ∀ p b, addr p b (partner hℓ p.val.2) = true) (β : {p // p ∈ M} → Bool)
    (i i' : Fin m) (a : Fin ℓ → Bool) (hi : ¬ ∃ p ∈ M, p.1 = i) (hi' : ∃ p ∈ M, p.1 = i') :
    (fun σ => evalCubeHom _ _ ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
        (quadrantEmbed M hM addr β σ)) = 0 := by
  funext σ
  rw [eval_hole]
  apply ite_eq_right_iff.mpr
  intro hboth
  exfalso
  have hq := embed_is_quadrant hℓ hM addr β σ (fun p hp hp1 => hi ⟨p, hp, hp1⟩)
  apply embed_not_quadrant hℓ hM addr htrue β σ hi'
  constructor
  · rw [hboth.2, ← hboth.1]; exact hq.1
  · rw [hboth.2, ← hboth.1]; exact hq.2

private theorem axiom_embed {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (htrue : ∀ p b, addr p b (partner hℓ p.val.2) = true)
    (hinjA : ∀ p b q c, addr p b = addr q c → p = q ∧ b = c) (β : {p // p ∈ M} → Bool)
    {f : (Fin m × Fin ℓ → Bool) → ZMod 2} (hf : f ∈ bitAxioms m ℓ) :
    (fun σ => f (quadrantEmbed M hM addr β σ)) = 0 ∨
      (fun σ => f (quadrantEmbed M hM addr β σ)) ∈
        bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2) := by
  classical
  obtain ⟨poly, hpoly, rfl⟩ := hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hpoly
  obtain ⟨i, i', a, hlt, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
  by_cases hi : ∃ p ∈ M, p.1 = i <;> by_cases hi' : ∃ p ∈ M, p.1 = i'
  · exact Or.inl (queried_pair_zero hM addr hinjA β hlt hi hi' a)
  · exact Or.inl (mixed_left hℓ hM addr htrue β i i' a hi hi')
  · exact Or.inl (mixed_right hℓ hM addr htrue β i i' a hi hi')
  · exact free_or hℓ hM addr β hi hi' hlt a

private theorem monomial_agrees {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (hstable : ∀ p b s, s ≠ p.val.2 → addr p b s = addr p false s)
    {S : Finset (Fin m × Fin ℓ)} {q : Fin m × Fin ℓ} (hq : q ∈ M) (hqS : q ∉ S)
    (β : {p // p ∈ M} → Bool)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    monomial (ZMod 2) S
        (quadrantEmbed M hM addr (Function.update β ⟨q, hq⟩ (!β ⟨q, hq⟩)) σ) =
      monomial (ZMod 2) S (quadrantEmbed M hM addr β σ) := by
  classical
  simp only [monomial]
  refine Finset.prod_congr rfl fun i hi => ?_
  by_cases hhit : ∃ p ∈ M, p.1 = i.1
  · have huniq := unique_hit hM hhit
    have hchoose := M.choose_mem (fun p => p.1 = i.1) huniq
    have hspec := (M.choose_spec (fun p => p.1 = i.1) huniq).2
    rw [embed_queried M hM addr (Function.update β ⟨q, hq⟩ (!β ⟨q, hq⟩)) σ hhit i.2,
      embed_queried M hM addr β σ hhit i.2]
    by_cases hqfst : q.1 = i.1
    · have hqeq : M.choose (fun p => p.1 = i.1) huniq = q :=
        huniq.unique ⟨hchoose, hspec⟩ ⟨hq, hqfst⟩
      have hsub : (⟨M.choose (fun p => p.1 = i.1) huniq, hchoose⟩ : {p // p ∈ M}) = ⟨q, hq⟩ :=
        Subtype.ext hqeq
      have hbitne : i.2 ≠ q.2 := by
        intro hs
        exact hqS (show q ∈ S from (Prod.ext hqfst.symm hs) ▸ hi)
      rw [hsub, Function.update_self]
      rw [hstable ⟨q, hq⟩ (!β ⟨q, hq⟩) i.2 hbitne,
        hstable ⟨q, hq⟩ (β ⟨q, hq⟩) i.2 hbitne]
    · have hne : (⟨M.choose (fun p => p.1 = i.1) huniq, hchoose⟩ : {p // p ∈ M}) ≠ ⟨q, hq⟩ := by
        intro h
        exact hqfst ((congrArg Prod.fst (congrArg Subtype.val h)).symm.trans hspec)
      simp [Function.update_of_ne hne]
  · rw [embed_free M hM addr _ σ (fun p hp hp1 => hhit ⟨p, hp, hp1⟩) i.2,
      embed_free M hM addr β σ (fun p hp hp1 => hhit ⟨p, hp, hp1⟩) i.2]

private theorem monomial_max {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (hbit : ∀ p b, addr p b p.val.2 = b)
    (β : {p // p ∈ M} → Bool)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    monomial (ZMod 2) M (quadrantEmbed M hM addr β σ) =
      ∏ p : {x // x ∈ M}, bitVal (ZMod 2) (β p) := by
  classical
  rw [monomial, ← Finset.prod_attach, ← Finset.univ_eq_attach]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hhit : ∃ q ∈ M, q.1 = p.val.1 := ⟨p.val, p.property, rfl⟩
  rw [embed_queried M hM addr β σ hhit p.val.2]
  have huniq := unique_hit hM hhit
  have hch : M.choose (fun q => q.1 = p.val.1) huniq = p.val :=
    huniq.unique ⟨M.choose_mem _ huniq, (M.choose_spec _ huniq).2⟩ ⟨p.property, rfl⟩
  simp [show (⟨M.choose _ huniq, M.choose_mem _ huniq⟩ : {x // x ∈ M}) = p from Subtype.ext hch,
    hbit]

private theorem sum_cancel {α : Type*} [Fintype α] (f : α → ZMod 2) (g : α → α)
    (h2 : ∀ a, g (g a) = a) (hne : ∀ a, g a ≠ a) (heq : ∀ a, f (g a) = f a) : ∑ a, f a = 0 := by
  classical
  exact Finset.sum_involution (s := univ) (g := fun a _ => g a)
    (fun a _ => by rw [heq]; exact CharTwo.add_self_eq_zero _)
    (fun a _ _ => hne a) (fun _ _ => mem_univ _) (fun a _ => h2 a)

private theorem orbit_zero {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool)
    (hstable : ∀ p b s, s ≠ p.val.2 → addr p b s = addr p false s)
    {S : Finset (Fin m × Fin ℓ)} (hmax : #S ≤ #M) (hSM : S ≠ M)
    (σ : Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) :
    ∑ β : {x // x ∈ M} → Bool, monomial (ZMod 2) S (quadrantEmbed M hM addr β σ) = 0 := by
  classical
  have hmiss : ∃ q ∈ M, q ∉ S := by
    by_contra h
    push Not at h
    exact hSM (eq_of_subset_of_card_le (fun x hx => h x hx) hmax).symm
  obtain ⟨q, hq, hqS⟩ := hmiss
  let g : ({x // x ∈ M} → Bool) → ({x // x ∈ M} → Bool) :=
    fun β => Function.update β ⟨q, hq⟩ (!β ⟨q, hq⟩)
  refine sum_cancel _ g (fun β => by
    ext x
    by_cases hx : x = ⟨q, hq⟩
    · simp [g, hx, Bool.not_not]
    · simp [g, Function.update_of_ne hx]) (fun β => ?_) (fun β => ?_)
  · intro h
    have := congrFun h ⟨q, hq⟩
    simp [g, Function.update_self] at this
  · rw [monomial_agrees hM addr hstable hq hqS]

private theorem sum_embed_eq_one {m ℓ : ℕ} {M : Finset (Fin m × Fin ℓ)}
    (hM : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)))
    (addr : {p // p ∈ M} → Bool → Fin ℓ → Bool) (hbit : ∀ p b, addr p b p.val.2 = b)
    (hstable : ∀ p b s, s ≠ p.val.2 → addr p b s = addr p false s)
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2}
    {support : Finset (Finset (Fin m × Fin ℓ))}
    (hsump : p = ∑ S ∈ support, monomial (ZMod 2) S)
    (hMmem : M ∈ support)
    (hmax : ∀ S ∈ support, #S ≤ #M) :
    ∑ β : {x // x ∈ M} → Bool,
        (fun σ => p (quadrantEmbed M hM addr β σ)) = 1 := by
  classical
  funext σ
  rw [hsump]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  have hmaxterm : ∑ β : {x // x ∈ M} → Bool,
      monomial (ZMod 2) M (quadrantEmbed M hM addr β σ) = 1 := by
    simp only [monomial_max hM addr hbit]
    simpa using sum_prod_bit_eq_one (ι := {x // x ∈ M})
  rw [Finset.sum_eq_single M (fun S hS hSM => orbit_zero hM addr hstable (hmax S hS) hSM σ)
    (fun h => absurd hMmem h)]
  exact hmaxterm

private theorem contradict_clock {ℓ D : ℕ} (hℓ : 12 ≤ ℓ)
    (hD : D = 4 * ℓ * (2 ^ ℓ / (192 * ℓ) + 1)) (hbound : 2 ^ (ℓ - 2) ≤ 2 * (3 * D)) : False := by
  have hsix : 6 * D < 2 ^ (ℓ - 2) := by simpa [hD] using six_mul_degree_lt hℓ
  have hle : 2 ^ (ℓ - 2) ≤ 6 * D := by
    have : 2 * (3 * D) = 6 * D := by ring
    simpa [this] using hbound
  omega

private theorem small_clock_le {ℓ k : ℕ} :
    2 * (ℓ - 2) ≤ 3 * (4 * ℓ * (k + 1)) := by
  have h2 : 2 * (ℓ - 2) ≤ 2 * ℓ := by omega
  have h4 : 2 * ℓ ≤ 4 * ℓ := Nat.mul_le_mul_right _ (by decide)
  have h12 : 4 * ℓ ≤ 12 * ℓ := Nat.mul_le_mul_right _ (by decide)
  have htail : 12 * ℓ ≤ 12 * ℓ * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hassoc : 12 * ℓ * (k + 1) = 3 * (4 * ℓ * (k + 1)) := by ring
  exact h2.trans (h4.trans (h12.trans (by simpa [hassoc] using htail)))

/-- **Theorem 3.2**, in the explicit form proved in the report. For `ℓ ≥ 12` and
`k = ⌊2 ^ ℓ / (192 ℓ)⌋`, every semantic `ΣΠΣ` refutation of the bit pigeonhole formula has more
than `exp (k ^ 2 / m) / 4` distinct non-zero product terms. `m ≤ 2 ^ ℓ` is impossible: the formula
is then satisfiable. -/
theorem exp_div_four_lt_ncard_productTerms_bitPigeonhole {m ℓ : ℕ} (hℓ : 12 ≤ ℓ) {len : ℕ}
    {π : Fin len → SigmaPiSigma (Fin m × Fin ℓ)}
    (hπ : IsSemanticRefutation
        ((fun g => {x | g x = 0}) ''
          (evalCubeHom (Fin m × Fin ℓ) (ZMod 2) ''
            {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}))
        (fun j => {x | (π j).eval x = 0})) :
    Real.exp (((2 ^ ℓ / (192 * ℓ) : ℕ) : ℝ) ^ 2 / m) / 4 < (productTerms π).ncard := by
  by_contra hle
  classical
  set k := 2 ^ ℓ / (192 * ℓ)
  set D := 4 * ℓ * (k + 1)
  let S := (finite_productTerms π).toFinset.filter fun g =>
    ∃ T : PiSigma (Fin m × Fin ℓ), T.eval = g ∧ 3 * ℓ * (k + 1) < T.rank
  have hw (g : {x // x ∈ S}) :
      ∃ T : PiSigma (Fin m × Fin ℓ), T.eval = ↑g ∧ 3 * ℓ * (k + 1) < T.rank :=
    (mem_filter.mp g.property).2
  let circuits := S.attach.image fun g => Classical.choose (hw g)
  have hrank : ∀ f ∈ circuits, 3 * ℓ * (k + 1) < f.rank := by
    intro f hf
    obtain ⟨g, -, rfl⟩ := mem_image.mp hf
    exact (Classical.choose_spec (hw g)).2
  have hcard : (#circuits : ℝ) ≤ Real.exp ((k : ℝ) ^ 2 / m) / 4 := by
    have hN : #circuits ≤ (productTerms π).ncard := by
      have hS : #S ≤ #((finite_productTerms π).toFinset) := card_filter_le _ _
      have hattach : #circuits ≤ #S := by
        simpa [card_attach] using (card_image_le : #circuits ≤ #S.attach)
      rw [Set.ncard_eq_toFinset_card _ (finite_productTerms π)]
      exact hattach.trans hS
    exact (Nat.cast_le.mpr hN).trans (not_lt.mp hle)
  obtain ⟨p, hp, hp0, hann⟩ := exists_pigeonLinear_annihilator circuits hrank hcard
  have hder := cube_of_refutation (rank_le_degree (by omega))
    (by simpa [bitAxioms] using hπ) (pigeonLinear_le_lowDegree m ℓ k hp) fun j T hT hbig => by
      have hmem : T.eval ∈ S := mem_filter.mpr
        ⟨(finite_productTerms π).mem_toFinset.mpr ⟨fun h0 => by
            rw [PiSigma.rank, ite_eq_left h0] at hbig
            omega, j, T, hT, rfl⟩, T, rfl, hbig⟩
      have hspec := Classical.choose_spec (hw ⟨T.eval, hmem⟩)
      have heval : (Classical.choose (hw ⟨T.eval, hmem⟩)).eval = T.eval := by
        simpa using hspec.1
      rw [← heval]
      exact hann _ (mem_image.mpr ⟨⟨T.eval, hmem⟩, mem_attach _ _, rfl⟩)
  obtain ⟨support, hset, hsump⟩ := eq_sum_monomial_of_mem_pigeonLinear hp
  have hne : support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hp0 (by simpa [hempty] using hsump)
  obtain ⟨M, hMmem, hmax⟩ := support.exists_max_image (fun S => #S) hne
  have hinj : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ)) := (hset M hMmem).1
  have htwo : 2 * #M ≤ 2 ^ (ℓ - 2) :=
    (Nat.mul_le_mul_left 2 (hset M hMmem).2).trans (two_mul_k_le_pow (by omega))
  obtain ⟨addr, hbit, htrue, hstable, hinjA⟩ := exists_addr (by omega) hinj htwo
  have haxiom (β) (f) (hf : f ∈ bitAxioms m ℓ) :
      (fun σ => f (quadrantEmbed M hinj addr β σ)) = 0 ∨
        (fun σ => f (quadrantEmbed M hinj addr β σ)) ∈
          bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2) :=
    axiom_embed (by omega) hinj addr htrue hinjA β hf
  have hpull (β) := pullback_embed (by omega) hinj addr β (haxiom β) hder
  have hone : (1 : (Fin (m - #(M.image Prod.fst)) × Fin (ℓ - 2) → Bool) → ZMod 2) ∈
      cubeDerivable (bitAxioms (m - #(M.image Prod.fst)) (ℓ - 2)) (3 * D) := by
    have hsum := sum_embed_eq_one hinj addr hbit hstable hsump hMmem hmax
    rw [← hsum]
    exact Submodule.sum_mem _ fun β _ => hpull β
  have hbound := two_pow_le_two_mul_of_one_mem_cubeDerivable_bitPigeonhole
    (m := m - #(M.image Prod.fst)) (ℓ := ℓ - 2) (e := 3 * D)
    (by omega) (by simpa [D] using small_clock_le) (by simpa [bitAxioms] using hone)
  exact contradict_clock hℓ (by simp [D, k]) hbound

end Cslib.Logic.PL.SemanticPC
