/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.BitPigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Annihilator
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaSize
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Size of semantic `ΣΠΣ` refutations of the bit pigeonhole principle

**Theorem 3.2** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]. For `ℓ ≥ 12`, `n = 2 ^ ℓ`
and every `m > n`, a semantic `ΣΠΣ` refutation of the bit pigeonhole formula has more than
`exp (k ^ 2 / m) / 4` distinct non-zero product terms, where `k = ⌊n / (192 ℓ)⌋`
(`exp_div_four_lt_ncard_productTerms_bitPigeonhole`). The report states the same bound as
`2 ^ Ω(n ^ 2 / (m ℓ ^ 2))`, and for large `ℓ` rearranges it to
`(1 / 4) exp(n ^ 2 / (384 ^ 2 m ℓ ^ 2))`. This file states the bound the proof gives, with `ℓ ≥ 12`
in place of "sufficiently large": that is the range in which `4 ℓ (k + 1) < n / 24`. The size is
the number of distinct non-zero product terms, and each unordered pair of pigeons occurs once.

The argument is the report's. If there were fewer product terms, Lemma 3.6 would supply a non-zero
pigeon-linear `p` of degree at most `k` annihilating every product term of rank greater than
`3 ℓ (k + 1)`. Multiplying the refutation by `p` is a semantic derivation of `p` in which every
line has degree at most `4 ℓ (k + 1)`. A maximum-degree monomial of `p` names `t ≤ k` pigeons.
Assigning those pigeons to holes outside the quadrant `H` of addresses with first two bits `0`, and
sending every other pigeon into `H`, leaves a copy of `BPHP` on `m - t` pigeons and `n / 4` holes.
Summing the restricted derivations over the `2 ^ t` choices cancels every monomial of `p` except
that maximum one, and yields the constant `1`. The resulting semantic refutation has degree at most
`4 ℓ (k + 1) < (n / 4) / 6`, which Theorem 3.7 forbids.

## Main results

* `Cslib.Logic.PL.SemanticPC.exp_div_four_lt_ncard_productTerms_bitPigeonhole`: Theorem 3.2.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard Instances for
  Strong Semantic Proof Systems*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
  Theorem 3.2 and its proof (pp. 20–23).
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Module Cslib.BitString Cslib.Logic.PL

/-! ### The numerical bounds -/

private theorem ninetySix_mul_lt_pow {ℓ : ℕ} (hℓ : 12 ≤ ℓ) : 96 * ℓ < 2 ^ (ℓ - 1) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h96 : 96 ≤ 2 ^ (n - 1) := by
      have h11 : 11 ≤ n - 1 := by omega
      calc
        96 ≤ 2 ^ 11 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) h11
    have hpow : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
      rw [← two_mul, mul_comm, ← pow_succ]
      congr 1
      omega
    calc
      96 * (n + 1) = 96 * n + 96 := by ring
      _ < 2 ^ (n - 1) + 2 ^ (n - 1) := Nat.add_lt_add_of_lt_of_le ih h96
      _ = 2 ^ n := hpow

private theorem degreeBound_le {ℓ : ℕ} (hℓ : 12 ≤ ℓ) :
    let k := 2 ^ ℓ / (192 * ℓ)
    6 * (4 * ℓ * (k + 1)) ≤ 2 ^ (ℓ - 2) := by
  intro k
  have hk : k * (192 * ℓ) ≤ 2 ^ ℓ := Nat.div_mul_le_self _ _
  have hhalf : 96 * ℓ * k ≤ 2 ^ (ℓ - 1) :=
    Nat.le_of_mul_le_mul_left (c := 2) (by
      calc
        2 * (96 * ℓ * k) = k * (192 * ℓ) := by ring
        _ ≤ 2 ^ ℓ := hk
        _ = 2 * 2 ^ (ℓ - 1) := by
          rw [mul_comm, ← pow_succ]
          congr 1
          omega) (by decide)
  have hstrict : 96 * ℓ * k + 96 * ℓ < 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) :=
    Nat.add_lt_add_of_le_of_lt hhalf (ninetySix_mul_lt_pow hℓ)
  have hpow : 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) = 2 ^ ℓ := by
    rw [← two_mul, mul_comm, ← pow_succ]
    congr 1
    omega
  have h4 : 4 * 2 ^ (ℓ - 2) = 2 ^ ℓ := by
    calc
      4 * 2 ^ (ℓ - 2) = 2 ^ 2 * 2 ^ (ℓ - 2) := by norm_num
      _ = 2 ^ (2 + (ℓ - 2)) := (Nat.pow_add _ _ _).symm
      _ = 2 ^ ℓ := by congr 1; omega
  have hmul : 4 * (24 * ℓ * (k + 1)) = 96 * ℓ * (k + 1) := by ring
  have hlt : 24 * ℓ * (k + 1) < 2 ^ (ℓ - 2) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4)
    rw [hmul, h4]
    calc
      96 * ℓ * (k + 1) = 96 * ℓ * k + 96 * ℓ := by ring
      _ < 2 ^ ℓ := hpow ▸ hstrict
  have hsix : 6 * (4 * ℓ * (k + 1)) = 24 * ℓ * (k + 1) := by ring
  exact hsix ▸ le_of_lt hlt

private theorem two_mul_k_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    2 * (2 ^ ℓ / (192 * ℓ)) ≤ 2 ^ (ℓ - 2) := by
  set k := 2 ^ ℓ / (192 * ℓ)
  have h8 : 8 * k ≤ 2 ^ ℓ := by
    have hd : 8 ≤ 192 * ℓ := by omega
    calc
      8 * k = 8 * (2 ^ ℓ / (192 * ℓ)) := rfl
      _ ≤ (192 * ℓ) * (2 ^ ℓ / (192 * ℓ)) := Nat.mul_le_mul_right _ hd
      _ ≤ 2 ^ ℓ := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hdiv : 2 ^ ℓ / 4 = 2 ^ (ℓ - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.pow_div (by omega) (by decide)]
  have : 2 * k ≤ 2 ^ ℓ / 4 := (Nat.le_div_iff_mul_le (by decide)).2 <| by
    simpa [show (2 * k) * 4 = 8 * k by ring] using h8
  simpa [hdiv] using this

private theorem rankDegree_le {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) :
    k + (3 * ℓ * (k + 1) + 1) ≤ 4 * ℓ * (k + 1) := by
  have hmul : k + 1 ≤ ℓ * (k + 1) := Nat.le_mul_of_pos_left (k + 1) hℓ
  calc
    k + (3 * ℓ * (k + 1) + 1) = (k + 1) + 3 * ℓ * (k + 1) := by ring
    _ ≤ ℓ * (k + 1) + 3 * ℓ * (k + 1) := Nat.add_le_add_right hmul _
    _ = 4 * ℓ * (k + 1) := by ring

/-! ### Hole labels outside the quadrant `H` -/

private noncomputable def eraseIso {ℓ : ℕ} (a : Fin ℓ) (_hℓ : 1 ≤ ℓ) :
    Fin (ℓ - 1) ≃o {x // x ∈ Finset.univ.erase a} :=
  (Finset.univ.erase a).orderIsoOfFin <| by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

private noncomputable def eraseMin {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : Fin ℓ :=
  eraseIso a (by omega) ⟨0, by omega⟩

private theorem eraseMin_mem {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) :
    eraseMin hℓ a ∈ Finset.univ.erase a :=
  (eraseIso a (by omega) ⟨0, by omega⟩).property

private theorem eraseMin_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : eraseMin hℓ a ≠ a :=
  (Finset.mem_erase.1 (eraseMin_mem hℓ a)).1

private theorem eraseMin_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) {x : Fin ℓ}
    (hx : x ∈ Finset.univ.erase a) : eraseMin hℓ a ≤ x := by
  have : NeZero (ℓ - 1) := ⟨by omega⟩
  obtain ⟨i, hi⟩ := (eraseIso a (by omega)).surjective ⟨x, hx⟩
  have hle : eraseIso a (by omega) ⟨0, by omega⟩ ≤ eraseIso a (by omega) i :=
    (eraseIso a (by omega)).monotone (Fin.zero_le i)
  have hcoe : (eraseIso a (by omega) ⟨0, by omega⟩ : Fin ℓ) ≤ (eraseIso a (by omega) i : Fin ℓ) :=
    Subtype.coe_le_coe.mpr hle
  simpa [eraseMin, hi] using hcoe

private theorem eraseMin_eq_zero_or_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) :
    (eraseMin hℓ a).val = 0 ∨ (eraseMin hℓ a).val = 1 := by
  have hone : ((⟨1, hℓ⟩ : Fin ℓ) : ℕ) = 1 := rfl
  have hzero : ((⟨0, by omega⟩ : Fin ℓ) : ℕ) = 0 := rfl
  by_cases ha : a.val = 0
  · have h1 : (⟨1, hℓ⟩ : Fin ℓ) ∈ Finset.univ.erase a :=
      Finset.mem_erase.2 ⟨fun h => by
        have := congrArg (fun z : Fin ℓ => (z : ℕ)) h
        rw [hone, ha] at this
        simp at this, Finset.mem_univ _⟩
    have hle := eraseMin_le hℓ a h1
    rw [Fin.le_iff_val_le_val, hone] at hle
    have hpos : (eraseMin hℓ a).val ≠ 0 := fun h0 =>
      eraseMin_ne hℓ a (Fin.ext (h0.trans ha.symm))
    omega
  · have h0mem : (⟨0, by omega⟩ : Fin ℓ) ∈ Finset.univ.erase a :=
      Finset.mem_erase.2 ⟨fun h => ha (congrArg Fin.val h).symm, Finset.mem_univ _⟩
    have hle := eraseMin_le hℓ a h0mem
    rw [Fin.le_iff_val_le_val, hzero] at hle
    omega

/-- An address that differs from its partner only at bit `a`, and that lies outside the quadrant
of addresses whose first two bits are `0`. `extra` fills the remaining `ℓ - 2` bits. -/
private noncomputable def holeAddress {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ)
    (extra : Fin (ℓ - 2) → Bool) (b : Bool) (s : Fin ℓ) : Bool :=
  if hs : s = a then b
  else
    let i := (eraseIso a (by omega)).symm
      ⟨s, Finset.mem_erase.2 ⟨hs, Finset.mem_univ s⟩⟩
    if h0 : (i : ℕ) = 0 then true
    else extra ⟨i.val - 1, by
      have hi := i.isLt
      have : 1 ≤ i.val := Nat.pos_of_ne_zero h0
      omega⟩

private theorem holeAddress_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ)
    (extra : Fin (ℓ - 2) → Bool) (b : Bool) : holeAddress hℓ a extra b a = b := by
  simp [holeAddress]

private theorem holeAddress_eq_of_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ)
    (extra : Fin (ℓ - 2) → Bool) {s : Fin ℓ} (hs : s ≠ a) (b₁ b₂ : Bool) :
    holeAddress hℓ a extra b₁ s = holeAddress hℓ a extra b₂ s := by
  simp [holeAddress, hs]

private theorem holeAddress_eraseMin {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ)
    (extra : Fin (ℓ - 2) → Bool) (b : Bool) :
    holeAddress hℓ a extra b (eraseMin hℓ a) = true := by
  have hs : eraseMin hℓ a ≠ a := eraseMin_ne hℓ a
  have hmem : eraseMin hℓ a ∈ Finset.univ.erase a := eraseMin_mem hℓ a
  have hidx : (eraseIso a (by omega)).symm ⟨eraseMin hℓ a, hmem⟩ = ⟨0, by omega⟩ := by
    apply_fun eraseIso a (by omega)
    simp [eraseMin]
  simp [holeAddress, hs, hidx]

private theorem not_both_false_holeAddress {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ)
    (extra : Fin (ℓ - 2) → Bool) (b : Bool) :
    ¬ (holeAddress hℓ a extra b ⟨0, by omega⟩ = false ∧
        holeAddress hℓ a extra b ⟨1, by omega⟩ = false) := by
  rcases eraseMin_eq_zero_or_one hℓ a with h0 | h1
  · intro h
    have := holeAddress_eraseMin hℓ a extra b
    rw [show eraseMin hℓ a = ⟨0, by omega⟩ from Fin.ext h0] at this
    exact Bool.false_ne_true (h.1.symm.trans this)
  · intro h
    have := holeAddress_eraseMin hℓ a extra b
    rw [show eraseMin hℓ a = ⟨1, by omega⟩ from Fin.ext h1] at this
    exact Bool.false_ne_true (h.2.symm.trans this)

private theorem holeAddress_injective {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ)
    {extra₁ extra₂ : Fin (ℓ - 2) → Bool} {b₁ b₂ : Bool}
    (h : holeAddress hℓ a extra₁ b₁ = holeAddress hℓ a extra₂ b₂) :
    extra₁ = extra₂ ∧ b₁ = b₂ := by
  have : NeZero (ℓ - 1) := ⟨by omega⟩
  have hb : b₁ = b₂ := by
    have := congrFun h a
    simpa [holeAddress_self] using this
  subst hb
  refine ⟨?_, rfl⟩
  funext u
  let i : Fin (ℓ - 1) := ⟨u.val + 1, by have := u.isLt; omega⟩
  have hmem : (eraseIso a (by omega) i : Fin ℓ) ∈ Finset.univ.erase a :=
    (eraseIso a (by omega) i).property
  let s : Fin ℓ := eraseIso a (by omega) i
  have hs : s ≠ a := (Finset.mem_erase.1 hmem).1
  have hidx : (eraseIso a (by omega)).symm ⟨s, hmem⟩ = i :=
    (eraseIso a (by omega)).symm_apply_apply i
  have hval := congrFun h s
  have hi0 : (i : ℕ) ≠ 0 := by simp [i]
  simp only [holeAddress, hs, hidx, hi0] at hval
  have hu : (⟨i.val - 1, by have := i.isLt; have := Nat.pos_of_ne_zero hi0; omega⟩ :
      Fin (ℓ - 2)) = u := Fin.ext (by simp [i])
  simpa [hu] using hval

private theorem exists_extra_avoiding {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ)
    (used : Finset (Fin ℓ → Bool)) (hused : #used < 2 ^ (ℓ - 2)) :
    ∃ extra : Fin (ℓ - 2) → Bool, ∀ b, holeAddress hℓ a extra b ∉ used := by
  classical
  let all : Finset (Fin (ℓ - 2) → Bool) := univ
  let bad := all.filter fun extra => ∃ b, holeAddress hℓ a extra b ∈ used
  let addr : {extra // extra ∈ bad} → {f // f ∈ used} := fun e =>
    ⟨holeAddress hℓ a e.val (Classical.choose (mem_filter.1 e.property).2),
      Classical.choose_spec (mem_filter.1 e.property).2⟩
  have hinj : Function.Injective addr := by
    intro e₁ e₂ h
    have hfun : holeAddress hℓ a e₁.val (Classical.choose (mem_filter.1 e₁.property).2) =
        holeAddress hℓ a e₂.val (Classical.choose (mem_filter.1 e₂.property).2) :=
      congrArg Subtype.val h
    exact Subtype.ext (holeAddress_injective hℓ a hfun).1
  have hcard : #bad ≤ #used := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective addr hinj
  have hpos : 0 < #(all \ bad) := by
    rw [card_sdiff]
    have hall : #all = 2 ^ (ℓ - 2) := by
      simp only [all, card_univ]
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have hinter : #(bad ∩ all) = #bad := by
      rw [Finset.inter_eq_left.2 (filter_subset _ _)]
    omega
  obtain ⟨extra, hextra⟩ := Finset.card_pos.mp hpos
  have hnot : extra ∉ bad := (mem_sdiff.1 hextra).2
  exact ⟨extra, fun b hb => hnot (mem_filter.2 ⟨mem_univ _, ⟨b, hb⟩⟩)⟩

private theorem exists_holeFamily_succ {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin (t + 1) → Fin ℓ)
    (extra : Fin t → Fin (ℓ - 2) → Bool)
    (hinj : ∀ j b j' b',
      holeAddress hℓ (a j.castSucc) (extra j) b = holeAddress hℓ (a j'.castSucc) (extra j') b' →
        j = j' ∧ b = b')
    (ht : 2 * (t + 1) ≤ 2 ^ (ℓ - 2)) :
    ∃ extra' : Fin (t + 1) → Fin (ℓ - 2) → Bool,
      ∀ j b j' b', holeAddress hℓ (a j) (extra' j) b = holeAddress hℓ (a j') (extra' j') b' →
        j = j' ∧ b = b' := by
  classical
  let used : Finset (Fin ℓ → Bool) := univ.image fun p : Fin t × Bool =>
    holeAddress hℓ (a p.1.castSucc) (extra p.1) p.2
  have hcard : #used ≤ 2 * t := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  have hlt : #used < 2 ^ (ℓ - 2) := lt_of_le_of_lt hcard (by omega)
  obtain ⟨ex, hex⟩ := exists_extra_avoiding hℓ (a (Fin.last t)) used hlt
  let extra' : Fin (t + 1) → Fin (ℓ - 2) → Bool := fun j =>
    if h : j.val < t then extra ⟨j.val, h⟩ else ex
  refine ⟨extra', fun j b j' b' hfun => ?_⟩
  by_cases hj : j.val < t <;> by_cases hj' : j'.val < t
  · let j0 : Fin t := ⟨j.val, hj⟩
    let j0' : Fin t := ⟨j'.val, hj'⟩
    have hexj : extra' j = extra j0 := dite_eq_left hj
    have hexj' : extra' j' = extra j0' := dite_eq_left hj'
    have hjc : j = j0.castSucc := Fin.ext rfl
    have hjc' : j' = j0'.castSucc := Fin.ext rfl
    have hEq : holeAddress hℓ (a j0.castSucc) (extra j0) b =
        holeAddress hℓ (a j0'.castSucc) (extra j0') b' := by
      rw [← hexj, ← hexj', ← hjc, ← hjc']
      exact hfun
    obtain ⟨hj0, hb⟩ := hinj j0 b j0' b' hEq
    exact ⟨Fin.ext (by simpa [j0, j0'] using congrArg Fin.val hj0), hb⟩
  · let j0 : Fin t := ⟨j.val, hj⟩
    have hexj : extra' j = extra j0 := dite_eq_left hj
    have hjc : j = j0.castSucc := Fin.ext rfl
    have hmem : holeAddress hℓ (a j) (extra' j) b ∈ used := by
      rw [hexj, hjc]
      exact mem_image_of_mem _ (mem_univ (j0, b))
    have hexj' : extra' j' = ex := dite_eq_right (by omega : ¬ j'.val < t)
    have hv' : j'.val = t := by have := j'.isLt; omega
    have hlast : j' = Fin.last t := Fin.ext (hv'.trans (Fin.val_last t).symm)
    rw [hfun, show holeAddress hℓ (a j') (extra' j') b' =
        holeAddress hℓ (a (Fin.last t)) ex b' by rw [hexj', hlast]] at hmem
    exact (hex b' hmem).elim
  · let j0' : Fin t := ⟨j'.val, hj'⟩
    have hexj' : extra' j' = extra j0' := dite_eq_left hj'
    have hjc' : j' = j0'.castSucc := Fin.ext rfl
    have hmem : holeAddress hℓ (a j') (extra' j') b' ∈ used := by
      rw [hexj', hjc']
      exact mem_image_of_mem _ (mem_univ (j0', b'))
    have hexj : extra' j = ex := dite_eq_right (by omega : ¬ j.val < t)
    have hv : j.val = t := by have := j.isLt; omega
    have hlast : j = Fin.last t := Fin.ext (hv.trans (Fin.val_last t).symm)
    rw [← hfun, show holeAddress hℓ (a j) (extra' j) b =
        holeAddress hℓ (a (Fin.last t)) ex b by rw [hexj, hlast]] at hmem
    exact (hex b hmem).elim
  · have hjEq : j = j' := Fin.ext (by omega)
    subst hjEq
    have hexj : extra' j = ex := dite_eq_right (by omega : ¬ j.val < t)
    exact ⟨rfl, (holeAddress_injective hℓ (a j) (by rwa [hexj] at hfun)).2⟩

/-- `2 t` addresses, two per pigeon, outside the quadrant `H`. The address of pigeon `j` for bit
`b` equals `b` at position `a j`, and distinct pairs `(j, b)` give distinct addresses. -/
private theorem exists_holeFamily {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin t → Fin ℓ)
    (ht : 2 * t ≤ 2 ^ (ℓ - 2)) :
    ∃ extra : Fin t → (Fin (ℓ - 2) → Bool),
      ∀ j b j' b', holeAddress hℓ (a j) (extra j) b = holeAddress hℓ (a j') (extra j') b' →
        j = j' ∧ b = b' := by
  induction t with
  | zero =>
    exact ⟨fun j => j.elim0, fun j => j.elim0⟩
  | succ t ih =>
    have ht' : 2 * t ≤ 2 ^ (ℓ - 2) := by omega
    obtain ⟨extra, hinj⟩ := ih (fun j => a j.castSucc) ht'
    exact exists_holeFamily_succ hℓ a extra hinj ht

/-! ### Low-degree semantic derivations -/

private noncomputable def bitAxioms (m ℓ : ℕ) : Set ((Fin m × Fin ℓ → Bool) → ZMod 2) :=
  evalCubeHom (Fin m × Fin ℓ) (ZMod 2) '' {p | p ∈ (CNF.bitPigeonhole m ℓ).toBoolPolys (ZMod 2)}

private def Derives {V : Type*} (init : Set ((V → Bool) → ZMod 2)) (d : ℕ)
    (g : (V → Bool) → ZMod 2) : Prop :=
  ∃ (n : ℕ) (L : Fin n → (V → Bool) → ZMod 2),
    (∀ j, L j ∈ lowDegree (ZMod 2) V d) ∧
    IsSemanticDerivation ((fun f => {x | f x = 0}) '' init) (fun j => {x | L j x = 0}) ∧
    ∃ j, L j = g

private theorem derives_mem_lowDegree {V : Type*} {init : Set ((V → Bool) → ZMod 2)} {d : ℕ}
    {g : (V → Bool) → ZMod 2} (h : Derives init d g) : g ∈ lowDegree (ZMod 2) V d := by
  obtain ⟨_, L, hdeg, _, j, hj⟩ := h
  simpa [hj] using hdeg j

private theorem derives_zero {V : Type*} (init : Set ((V → Bool) → ZMod 2)) (d : ℕ) :
    Derives init d (0 : (V → Bool) → ZMod 2) := by
  refine ⟨1, fun _ => 0, fun _ => Submodule.zero_mem _, ?_, 0, rfl⟩
  intro j
  have : j = 0 := Subsingleton.elim j 0
  subst this
  exact Or.inr (Or.inl (by ext x; simp))

private theorem derives_of_mem {V : Type*} {init : Set ((V → Bool) → ZMod 2)} {d : ℕ}
    {f : (V → Bool) → ZMod 2} (hf : f ∈ init) (hd : f ∈ lowDegree (ZMod 2) V d) :
    Derives init d f := by
  refine ⟨1, fun _ => f, fun _ => hd, ?_, 0, rfl⟩
  intro j
  have : j = 0 := Subsingleton.elim j 0
  subst this
  exact Or.inl ⟨f, hf, rfl⟩

private def append₃ {n₁ n₂ : ℕ} {α : Type*} (L₁ : Fin n₁ → α) (L₂ : Fin n₂ → α) (a : α) :
    Fin (n₁ + n₂ + 1) → α := fun j =>
  if h₁ : j.val < n₁ then L₁ ⟨j.val, h₁⟩
  else if h₂ : j.val < n₁ + n₂ then L₂ ⟨j.val - n₁, by omega⟩
  else a

private theorem append₃_last {V : Type*} {n₁ n₂ : ℕ}
    {L₁ : Fin n₁ → (V → Bool) → ZMod 2} {L₂ : Fin n₂ → (V → Bool) → ZMod 2}
    {g₁ g₂ g : (V → Bool) → ZMod 2} {j₁ : Fin n₁} {j₂ : Fin n₂}
    (hj₁ : L₁ j₁ = g₁) (hj₂ : L₂ j₂ = g₂)
    (hvanish : ∀ x, g₁ x = 0 → g₂ x = 0 → g x = 0) (j : Fin (n₁ + n₂ + 1))
    (hj : ¬ j.val < n₁) (hj' : ¬ j.val < n₁ + n₂) (x : V → Bool)
    (hx₁ : append₃ L₁ L₂ g ⟨j₁.val, by omega⟩ x = 0)
    (hx₂ : append₃ L₁ L₂ g ⟨n₁ + j₂.val, by omega⟩ x = 0) :
    append₃ L₁ L₂ g j x = 0 := by
  have hjv : j.val = n₁ + n₂ := by have := j.isLt; omega
  have hx₁' : g₁ x = 0 := by
    simpa [append₃, hj₁, show j₁.val < n₁ from j₁.isLt] using hx₁
  have hx₂' : g₂ x = 0 := by
    simpa [append₃, show ¬ n₁ + j₂.val < n₁ by omega,
      show n₁ + j₂.val < n₁ + n₂ by omega, hj₂] using hx₂
  rw [show append₃ L₁ L₂ g j = g by simp [append₃, hjv]]
  exact hvanish x hx₁' hx₂'

private theorem derives_of_two {V : Type*} {init : Set ((V → Bool) → ZMod 2)} {d : ℕ}
    {g₁ g₂ g : (V → Bool) → ZMod 2} (h₁ : Derives init d g₁) (h₂ : Derives init d g₂)
    (hg : g ∈ lowDegree (ZMod 2) V d)
    (hvanish : ∀ x, g₁ x = 0 → g₂ x = 0 → g x = 0) : Derives init d g := by
  obtain ⟨n₁, L₁, hdeg₁, hder₁, j₁, hj₁⟩ := h₁
  obtain ⟨n₂, L₂, hdeg₂, hder₂, j₂, hj₂⟩ := h₂
  let L := append₃ L₁ L₂ g
  refine ⟨n₁ + n₂ + 1, L, ?_, ?_, ⟨n₁ + n₂, by omega⟩, ?_⟩
  · intro j
    by_cases h₁ : j.val < n₁
    · simpa [L, append₃, h₁] using hdeg₁ ⟨j.val, h₁⟩
    · by_cases h₂ : j.val < n₁ + n₂
      · simpa [L, append₃, h₁, h₂] using hdeg₂ ⟨j.val - n₁, by omega⟩
      · have : j.val = n₁ + n₂ := by have := j.isLt; omega
        simpa [L, append₃, h₁, h₂, this] using hg
  · intro j
    by_cases hj : j.val < n₁
    · rcases hder₁ ⟨j.val, hj⟩ with ⟨f, hf, hfZ⟩ | huniv | ⟨i₁, i₂, hi₁, hi₂, hsub⟩
      · exact Or.inl ⟨f, hf, by simpa [L, append₃, hj] using hfZ⟩
      · exact Or.inr (Or.inl (by simpa [L, append₃, hj] using huniv))
      · exact Or.inr (Or.inr ⟨⟨i₁.val, by omega⟩, ⟨i₂.val, by omega⟩,
          by rw [Fin.lt_def] at hi₁ ⊢; exact hi₁,
          by rw [Fin.lt_def] at hi₂ ⊢; exact hi₂, by
            intro x hx
            have h1 : L₁ i₁ x = 0 := by simpa [L, append₃, show i₁.val < n₁ from i₁.isLt] using hx.1
            have h2 : L₁ i₂ x = 0 := by simpa [L, append₃, show i₂.val < n₁ from i₂.isLt] using hx.2
            simpa [L, append₃, hj] using hsub ⟨h1, h2⟩⟩)
    · by_cases hj' : j.val < n₁ + n₂
      · let j' : Fin n₂ := ⟨j.val - n₁, by omega⟩
        rcases hder₂ j' with ⟨f, hf, hfZ⟩ | huniv | ⟨i₁, i₂, hi₁, hi₂, hsub⟩
        · exact Or.inl ⟨f, hf, by simpa [L, append₃, hj, hj'] using hfZ⟩
        · exact Or.inr (Or.inl (by simpa [L, append₃, hj, hj'] using huniv))
        · have hlt₁ : n₁ + (i₁ : ℕ) < j.val := by
            have hi := (Fin.lt_def).1 hi₁
            have hj' : (j' : ℕ) = j.val - n₁ := by simp [j']
            omega
          have hlt₂ : n₁ + (i₂ : ℕ) < j.val := by
            have hi := (Fin.lt_def).1 hi₂
            have hj' : (j' : ℕ) = j.val - n₁ := by simp [j']
            omega
          exact Or.inr (Or.inr ⟨⟨n₁ + i₁.val, by omega⟩, ⟨n₁ + i₂.val, by omega⟩,
            (Fin.lt_def).2 hlt₁, (Fin.lt_def).2 hlt₂, by
              intro x hx
              have shift (i : Fin n₂) (hx0 : L ⟨n₁ + i.val, by omega⟩ x = 0) : L₂ i x = 0 := by
                simpa [L, append₃, show ¬ n₁ + i.val < n₁ by omega,
                  show n₁ + i.val < n₁ + n₂ by omega] using hx0
              simpa [L, append₃, hj, hj'] using hsub ⟨shift i₁ hx.1, shift i₂ hx.2⟩⟩)
      · have hjv : j.val = n₁ + n₂ := by have := j.isLt; omega
        have hlt₁ : (j₁ : ℕ) < j.val := by have := j₁.isLt; omega
        have hlt₂ : n₁ + (j₂ : ℕ) < j.val := by have := j₂.isLt; omega
        refine Or.inr (Or.inr ⟨⟨j₁.val, by omega⟩, ⟨n₁ + j₂.val, by omega⟩,
          (Fin.lt_def).2 hlt₁, (Fin.lt_def).2 hlt₂, fun x hx => ?_⟩)
        change L j x = 0
        exact append₃_last hj₁ hj₂ hvanish j hj hj' x hx.1 hx.2
  · simp [L, append₃, show ¬ n₁ + n₂ < n₁ by omega]

private theorem derives_sum {V ι : Type*}
    {init : Set ((V → Bool) → ZMod 2)} {d : ℕ} {g : ι → (V → Bool) → ZMod 2}
    (s : Finset ι) (h : ∀ i ∈ s, Derives init d (g i)) :
    Derives init d (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using derives_zero init d
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact derives_of_two (h i (mem_insert_self i s))
      (ih fun j hj => h j (mem_insert_of_mem hj))
      (Submodule.add_mem _ (derives_mem_lowDegree (h i (mem_insert_self i s)))
        (derives_mem_lowDegree (ih fun j hj => h j (mem_insert_of_mem hj))))
      fun x hx hy => by simp [Pi.add_apply, hx, hy]

private theorem derives_comp {V κ : Type*} {init : Set ((V → Bool) → ZMod 2)} {d : ℕ}
    {g : (V → Bool) → ZMod 2} {φ : (κ → Bool) → V → Bool}
    (hφ : ∀ i, (fun y => bitVal (ZMod 2) (φ y i)) ∈ lowDegree (ZMod 2) κ 1)
    (h : Derives init d g) :
    Derives (Set.image (fun f : (V → Bool) → ZMod 2 => f ∘ φ) init) d (fun y => g (φ y)) := by
  obtain ⟨n, L, hdeg, hder, j, hj⟩ := h
  refine ⟨n, fun k y => L k (φ y), fun k => comp_mem_lowDegree hφ (hdeg k), ?_, j, by simp [hj]⟩
  have hpre := hder.preimage φ
  convert hpre using 1
  · ext S
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨{x | f x = 0}, ⟨f, hf, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f ∘ φ, ⟨f, hf, rfl⟩, rfl⟩
  · funext k
    ext y
    simp

private theorem derives_of_zero_or_mem {V : Type*} {init init' : Set ((V → Bool) → ZMod 2)}
    {d : ℕ} {g : (V → Bool) → ZMod 2}
    (hsub : ∀ f ∈ init, f = 0 ∨ f ∈ init') (h : Derives init d g) : Derives init' d g := by
  obtain ⟨n, L, hdeg, hder, j, hj⟩ := h
  refine ⟨n, L, hdeg, ?_, j, hj⟩
  intro k
  rcases hder k with ⟨f, hf, hfZ⟩ | huniv | hinf
  · rcases hsub f hf with rfl | hf'
    · exact Or.inr (Or.inl (by simpa using hfZ.symm))
    · exact Or.inl ⟨f, hf', hfZ⟩
  · exact Or.inr (Or.inl huniv)
  · exact Or.inr (Or.inr hinf)

private theorem refutable_of_derives_one {V : Type*} {init : Set ((V → Bool) → ZMod 2)} {d : ℕ}
    (h : Derives init d (1 : (V → Bool) → ZMod 2)) : RefutableInDegree init d := by
  obtain ⟨n, L, hdeg, hder, j, hj⟩ := h
  refine ⟨n, L, hdeg, hder, j, ?_⟩
  change {x | L j x = 0} = ∅
  rw [hj]
  ext x
  simp

private theorem bitAxioms_mem_lowDegree {m ℓ : ℕ} {f : (Fin m × Fin ℓ → Bool) → ZMod 2}
    (hf : f ∈ bitAxioms m ℓ) : f ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) (2 * ℓ) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  rw [lowDegree_eq_map_restrictTotalDegree]
  refine ⟨c.toBoolPoly (ZMod 2), (MvPolynomial.mem_restrictTotalDegree _ _ _).2 ?_, rfl⟩
  obtain ⟨i, i', a, -, rfl⟩ := CNF.mem_bitPigeonhole.1 hc
  calc
    ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)).totalDegree ≤
        (CNF.bitHoleClause i i' a).length := Clause.totalDegree_toBoolPoly_le _
    _ = 2 * ℓ := CNF.length_bitHoleClause i i' a

private theorem eq_sum_monomial_of_mem_pigeonLinear {m ℓ k : ℕ}
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2} (hp : p ∈ pigeonLinear m ℓ k) :
    ∃ s : Finset {S : Finset (Fin m × Fin ℓ) // IsPigeonSet k S},
      p = ∑ S ∈ s, monomial (ZMod 2) S.val := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let v : {S : Finset (Fin m × Fin ℓ) // IsPigeonSet k S} →
      (Fin m × Fin ℓ → Bool) → ZMod 2 := fun S => monomial (ZMod 2) S.val
  have hli : LinearIndependent (ZMod 2) v :=
    (linearIndependent_monomial (K := ZMod 2) (ι := Fin m × Fin ℓ)).comp
      (fun S : {S // IsPigeonSet k S} => S.val) Subtype.val_injective
  let b := Module.Basis.span hli
  have hgen : Set.range v = monomial (ZMod 2) '' {S | IsPigeonSet k S} := by
    ext f
    constructor
    · rintro ⟨S, rfl⟩
      exact ⟨S.val, S.property, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨⟨S, hS⟩, rfl⟩
  have hp' : p ∈ Submodule.span (ZMod 2) (Set.range v) := by
    rw [pigeonLinear, ← hgen] at hp
    exact hp
  have hcomb := b.linearCombination_repr ⟨p, hp'⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hcomb
  apply_fun Subtype.val at hcomb
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hcomb
  have hb (S) : (b S : (Fin m × Fin ℓ → Bool) → ZMod 2) = monomial (ZMod 2) S.val :=
    Module.Basis.coe_span_apply hli S
  simp only [hb] at hcomb
  have hcoeff : ∑ S ∈ (b.repr ⟨p, hp'⟩).support, monomial (ZMod 2) S.val =
      ∑ S ∈ (b.repr ⟨p, hp'⟩).support, b.repr ⟨p, hp'⟩ S • monomial (ZMod 2) S.val := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [eq_one_of_ne_zero _ (Finsupp.mem_support_iff.mp hS), one_smul]
  exact ⟨(b.repr ⟨p, hp'⟩).support, by rw [hcoeff]; exact hcomb.symm⟩

private theorem derives_from_sigmaPiSigma {m ℓ D k : ℕ} (hAx : 2 * ℓ ≤ D)
    (hr : k + (3 * ℓ * (k + 1) + 1) ≤ D) {t : ℕ}
    {π : Fin t → SigmaPiSigma (Fin m × Fin ℓ)}
    (hπ : IsSemanticRefutation ((fun g => {x | g x = 0}) '' bitAxioms m ℓ)
      (fun j => {x | (π j).eval x = 0}))
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2}
    (hpdeg : p ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) k)
    (hann : ∀ j, ∀ T ∈ π j, 3 * ℓ * (k + 1) < T.rank → T.eval * p = 0) :
    Derives (bitAxioms m ℓ) D p := by
  have hQ (j : Fin t) : p * (π j).eval ∈ lowDegree (ZMod 2) (Fin m × Fin ℓ) D :=
    lowDegree_mono hr (mul_eval_mem_lowDegree hpdeg (π j) fun T hT hrank =>
      hann j T hT (by omega))
  have hline : ∀ j, Derives (bitAxioms m ℓ) D (p * (π j).eval) := by
    intro j
    induction j using WellFoundedLT.induction with | _ j ih =>
    rcases hπ.1 j with ⟨f, hf, hfZ⟩ | huniv | ⟨i₁, i₂, h₁, h₂, hsub⟩
    · obtain rfl := injective_setOf_eq_zero hfZ
      exact derives_of_two (derives_of_mem hf (lowDegree_mono hAx (bitAxioms_mem_lowDegree hf)))
        (derives_of_mem hf (lowDegree_mono hAx (bitAxioms_mem_lowDegree hf))) (hQ j)
        fun x hx _ => by rw [Pi.mul_apply, hx, mul_zero]
    · have hzero : (π j).eval = 0 := injective_setOf_eq_zero <| by
        simpa using huniv
      rw [hzero, mul_zero]
      exact derives_zero _ _
    · exact derives_of_two (ih i₁ h₁) (ih i₂ h₂) (hQ j) fun x hx₁ hx₂ => by
        rw [Pi.mul_apply] at hx₁ hx₂ ⊢
        rcases eq_or_ne (p x) 0 with hp0 | hp0
        · rw [hp0, zero_mul]
        · have hP₁ : (π i₁).eval x = 0 := (mul_eq_zero.mp hx₁).resolve_left hp0
          have hP₂ : (π i₂).eval x = 0 := (mul_eq_zero.mp hx₂).resolve_left hp0
          have hP : (π j).eval x = 0 := by simpa using hsub ⟨hP₁, hP₂⟩
          rw [hP, mul_zero]
  obtain ⟨j₀, hj₀⟩ := hπ.2
  have hone : (π j₀).eval = 1 := by
    funext x
    exact eq_one_of_ne_zero _ fun h => by
      have : x ∈ (∅ : Set _) := by rw [← hj₀]; exact h
      simp at this
  have := hline j₀
  rwa [hone, mul_one] at this

private theorem sum_prod_bitVal_eq_one {t : ℕ} :
    ∑ β : Fin t → Bool, ∏ j : Fin t, bitVal (ZMod 2) (β j) = 1 := by
  classical
  let f : (Fin t → Bool) → ZMod 2 := fun β => ∏ j : Fin t, bitVal (ZMod 2) (β j)
  suffices ∑ β, f β = f (fun _ => true) by simpa [f, bitVal] using this
  refine Finset.sum_eq_single (fun _ => true) (fun β _ hβ => ?_) (fun h => absurd (mem_univ _) h)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hβ
  simp only [f]
  rw [Finset.prod_eq_zero (mem_univ j)]
  cases hβj : β j <;> simp [bitVal, hβj] at hj ⊢

/-! ### The quadrant restriction -/

private theorem eval_bitHole_cube {m ℓ : ℕ} (i i' : Fin m) (a : Fin ℓ → Bool)
    (x : Fin m × Fin ℓ → Bool) :
    evalCubeHom (Fin m × Fin ℓ) (ZMod 2)
        ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2)) x =
      if (fun s => x (i, s)) = a ∧ (fun s => x (i', s)) = a then 1 else 0 := by
  rw [evalCubeHom_apply, Clause.eval_toBoolPoly]
  by_cases h : (fun s => x (i, s)) = a ∧ (fun s => x (i', s)) = a
  · have : (CNF.bitHoleClause i i' a).eval x = false := by
      cases hcl : (CNF.bitHoleClause i i' a).eval x
      · rfl
      · rw [CNF.eval_bitHoleClause] at hcl
        rcases hcl with h1 | h2
        · exact absurd h.1 h1
        · exact absurd h.2 h2
    simp [this, h]
  · have hne : (fun s => x (i, s)) ≠ a ∨ (fun s => x (i', s)) ≠ a := not_and_or.mp h
    have : (CNF.bitHoleClause i i' a).eval x = true := by
      rw [CNF.eval_bitHoleClause]
      exact hne
    simp [this, h]

private def inQuadrant {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ → Bool) : Prop :=
  a ⟨0, by omega⟩ = false ∧ a ⟨1, by omega⟩ = false

private def tailIndex {ℓ : ℕ} {s : Fin ℓ} (hs : ¬ s.val < 2) : Fin (ℓ - 2) :=
  ⟨s.val - 2, by have := s.isLt; omega⟩

private def quadrantAddress {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) (extra : Fin (ℓ - 2) → Bool)
    (s : Fin ℓ) : Bool :=
  if h : s.val < 2 then false else extra (tailIndex h)

private theorem quadrantAddress_of_lt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (extra : Fin (ℓ - 2) → Bool)
    {s : Fin ℓ} (hs : s.val < 2) : quadrantAddress hℓ extra s = false := by
  simp [quadrantAddress, hs]

private theorem quadrantAddress_of_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (extra : Fin (ℓ - 2) → Bool)
    {s : Fin ℓ} (hs : ¬ s.val < 2) :
    quadrantAddress hℓ extra s = extra (tailIndex hs) := by
  simp [quadrantAddress, hs]

private theorem inQuadrant_quadrantAddress {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (extra : Fin (ℓ - 2) → Bool) : inQuadrant hℓ (quadrantAddress hℓ extra) := by
  constructor <;> simp [quadrantAddress]

private theorem not_inQuadrant_holeAddress {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a : Fin ℓ)
    (extra : Fin (ℓ - 2) → Bool) (b : Bool) :
    ¬ inQuadrant hℓ (holeAddress hℓ a extra b) :=
  not_both_false_holeAddress hℓ a extra b

private theorem quadrantAddress_injective {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {extra₁ extra₂ : Fin (ℓ - 2) → Bool}
    (h : quadrantAddress hℓ extra₁ = quadrantAddress hℓ extra₂) : extra₁ = extra₂ := by
  funext u
  have hs : ¬ (⟨u.val + 2, by have := u.isLt; omega⟩ : Fin ℓ).val < 2 := by simp
  have := congrFun h ⟨u.val + 2, by have := u.isLt; omega⟩
  simpa [quadrantAddress_of_ge hℓ, hs, tailIndex] using this

private theorem eq_quadrantAddress_of_inQuadrant {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a : Fin ℓ → Bool}
    (ha : inQuadrant hℓ a) :
    a = quadrantAddress hℓ fun u => a ⟨u.val + 2, by have := u.isLt; omega⟩ := by
  funext s
  by_cases hs : s.val < 2
  · rw [quadrantAddress_of_lt hℓ _ hs]
    have h01 : s.val = 0 ∨ s.val = 1 := by omega
    rcases h01 with h0 | h1
    · have : s = ⟨0, by omega⟩ := Fin.ext h0
      simpa [inQuadrant, this] using ha.1
    · have : s = ⟨1, by omega⟩ := Fin.ext h1
      simpa [inQuadrant, this] using ha.2
  · rw [quadrantAddress_of_ge hℓ _ hs]
    congr 1
    exact Fin.ext (Nat.sub_add_cancel (by omega : 2 ≤ (s : ℕ))).symm

private theorem card_compl_queried {m t : ℕ} {queried : Finset (Fin m)} (h : #queried = t) :
    #queriedᶜ = m - t := by
  rw [Finset.card_compl, Fintype.card_fin, h]

private noncomputable def queriedIndex {m t : ℕ} (queried : Finset (Fin m))
    (hcard : #queried = t) {i : Fin m} (hi : i ∈ queried) : Fin t :=
  (queried.orderIsoOfFin hcard).symm ⟨i, hi⟩

private noncomputable def freeIndex {m t : ℕ} (queried : Finset (Fin m))
    (hcard : #queried = t) {i : Fin m} (hi : i ∉ queried) : Fin (m - t) :=
  ((queriedᶜ).orderIsoOfFin (card_compl_queried hcard)).symm ⟨i, Finset.mem_compl.2 hi⟩

private noncomputable def quadrantEmbed {m ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (queried : Finset (Fin m))
    (hcard : #queried = t) (bit : Fin t → Fin ℓ) (extra : Fin t → Fin (ℓ - 2) → Bool)
    (β : Fin t → Bool) (σ : Fin (m - t) × Fin (ℓ - 2) → Bool) (v : Fin m × Fin ℓ) : Bool :=
  if h : v.1 ∈ queried then
    holeAddress hℓ (bit (queriedIndex queried hcard h)) (extra (queriedIndex queried hcard h))
      (β (queriedIndex queried hcard h)) v.2
  else
    quadrantAddress hℓ (fun u => σ (freeIndex queried hcard h, u)) v.2

private theorem quadrantEmbed_of_mem {m ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (queried : Finset (Fin m))
    (hcard : #queried = t) (bit : Fin t → Fin ℓ) (extra : Fin t → Fin (ℓ - 2) → Bool)
    (β : Fin t → Bool) (σ : Fin (m - t) × Fin (ℓ - 2) → Bool) {i : Fin m} (hi : i ∈ queried)
    (s : Fin ℓ) :
    quadrantEmbed hℓ queried hcard bit extra β σ (i, s) =
      holeAddress hℓ (bit (queriedIndex queried hcard hi))
        (extra (queriedIndex queried hcard hi)) (β (queriedIndex queried hcard hi)) s := by
  simp [quadrantEmbed, hi]

private theorem quadrantEmbed_of_notMem {m ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (queried : Finset (Fin m))
    (hcard : #queried = t) (bit : Fin t → Fin ℓ) (extra : Fin t → Fin (ℓ - 2) → Bool)
    (β : Fin t → Bool) (σ : Fin (m - t) × Fin (ℓ - 2) → Bool) {i : Fin m} (hi : i ∉ queried)
    (s : Fin ℓ) :
    quadrantEmbed hℓ queried hcard bit extra β σ (i, s) =
      quadrantAddress hℓ (fun u => σ (freeIndex queried hcard hi, u)) s := by
  simp [quadrantEmbed, hi]

private theorem embed_bit_mem_lowDegree {m ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (queried : Finset (Fin m))
    (hcard : #queried = t) (bit : Fin t → Fin ℓ) (extra : Fin t → Fin (ℓ - 2) → Bool)
    (β : Fin t → Bool) (v : Fin m × Fin ℓ) :
    (fun σ : Fin (m - t) × Fin (ℓ - 2) → Bool =>
        bitVal (ZMod 2) (quadrantEmbed hℓ queried hcard bit extra β σ v)) ∈
      lowDegree (ZMod 2) (Fin (m - t) × Fin (ℓ - 2)) 1 := by
  by_cases hi : v.1 ∈ queried
  · rw [show (fun σ => bitVal (ZMod 2) (quadrantEmbed hℓ queried hcard bit extra β σ v)) =
        fun _ => bitVal (ZMod 2) (holeAddress hℓ (bit (queriedIndex queried hcard hi))
          (extra (queriedIndex queried hcard hi)) (β (queriedIndex queried hcard hi)) v.2)
        from funext fun σ => by rw [quadrantEmbed_of_mem hℓ queried hcard bit extra β σ hi v.2]]
    exact const_mem_lowDegree 1 _
  · by_cases hs : v.2.val < 2
    · rw [show (fun σ => bitVal (ZMod 2) (quadrantEmbed hℓ queried hcard bit extra β σ v)) =
          fun _ => bitVal (ZMod 2) false from funext fun σ => by
        rw [quadrantEmbed_of_notMem hℓ queried hcard bit extra β σ hi v.2,
          quadrantAddress_of_lt hℓ _ hs]]
      exact const_mem_lowDegree 1 _
    · rw [show (fun σ => bitVal (ZMod 2) (quadrantEmbed hℓ queried hcard bit extra β σ v)) =
          fun σ => bitVal (ZMod 2) (σ (freeIndex queried hcard hi, tailIndex hs)) from
        funext fun σ => by
          rw [quadrantEmbed_of_notMem hℓ queried hcard bit extra β σ hi v.2,
            quadrantAddress_of_ge hℓ _ hs]]
      exact bitVal_mem_lowDegree _

private theorem queriedIndex_orderIso {m t : ℕ} (queried : Finset (Fin m))
    (hcard : #queried = t) (j : Fin t) :
    queriedIndex queried hcard (queried.orderIsoOfFin hcard j).property = j :=
  (queried.orderIsoOfFin hcard).symm_apply_apply j

private theorem freeIndex_lt {m t : ℕ} (queried : Finset (Fin m)) (hcard : #queried = t)
    {i i' : Fin m} (hi : i ∉ queried) (hi' : i' ∉ queried) (hlt : i < i') :
    freeIndex queried hcard hi < freeIndex queried hcard hi' := by
  unfold freeIndex
  exact ((queriedᶜ).orderIsoOfFin (card_compl_queried hcard)).symm.lt_iff_lt.mpr
    (Subtype.coe_lt_coe.mp hlt)

private theorem both_queried_eq_zero {m ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (queried : Finset (Fin m))
    (hcard : #queried = t) (bit : Fin t → Fin ℓ) (extra : Fin t → Fin (ℓ - 2) → Bool)
    (hfam : ∀ j b j' b', holeAddress hℓ (bit j) (extra j) b =
      holeAddress hℓ (bit j') (extra j') b' → j = j' ∧ b = b')
    (β : Fin t → Bool) {i i' : Fin m} (hi : i ∈ queried) (hi' : i' ∈ queried) (hlt : i < i')
    (a : Fin ℓ → Bool) :
    (fun σ : Fin (m - t) × Fin (ℓ - 2) → Bool =>
        evalCubeHom (Fin m × Fin ℓ) (ZMod 2)
          ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
          (quadrantEmbed hℓ queried hcard bit extra β σ)) = 0 := by
  let emb := quadrantEmbed hℓ queried hcard bit extra β
  funext σ
  rw [eval_bitHole_cube]
  have hnot : ¬ ((fun s => emb σ (i, s)) = a ∧ (fun s => emb σ (i', s)) = a) := by
    intro h
    have heq := h.1.trans h.2.symm
    have hidx : queriedIndex queried hcard hi ≠ queriedIndex queried hcard hi' := by
      intro hidx
      apply hlt.ne
      simpa only [queriedIndex, OrderIso.apply_symm_apply] using
        congrArg (fun j : Fin t => (queried.orderIsoOfFin hcard j).val) hidx
    have hholes : holeAddress hℓ (bit (queriedIndex queried hcard hi))
          (extra (queriedIndex queried hcard hi)) (β (queriedIndex queried hcard hi)) =
        holeAddress hℓ (bit (queriedIndex queried hcard hi'))
          (extra (queriedIndex queried hcard hi')) (β (queriedIndex queried hcard hi')) := by
      funext s
      have hs := congrFun heq s
      dsimp [emb] at hs
      rwa [quadrantEmbed_of_mem hℓ queried hcard bit extra β σ hi s,
        quadrantEmbed_of_mem hℓ queried hcard bit extra β σ hi' s] at hs
    exact hidx (hfam _ _ _ _ hholes).1
  exact ite_eq_right hnot

private theorem free_collision_mem {m ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (queried : Finset (Fin m))
    (hcard : #queried = t) (bit : Fin t → Fin ℓ) (extra : Fin t → Fin (ℓ - 2) → Bool)
    (β : Fin t → Bool) {i i' : Fin m} (hi : i ∉ queried) (hi' : i' ∉ queried) (hlt : i < i')
    {a : Fin ℓ → Bool} (ha : inQuadrant hℓ a) :
    (fun σ : Fin (m - t) × Fin (ℓ - 2) → Bool =>
        evalCubeHom (Fin m × Fin ℓ) (ZMod 2)
          ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
          (quadrantEmbed hℓ queried hcard bit extra β σ)) ∈ bitAxioms (m - t) (ℓ - 2) := by
  let emb := quadrantEmbed hℓ queried hcard bit extra β
  let e : Fin (ℓ - 2) → Bool := fun u => a ⟨u.val + 2, by have := u.isLt; omega⟩
  have haeq : a = quadrantAddress hℓ e := eq_quadrantAddress_of_inQuadrant hℓ ha
  have hidx : freeIndex queried hcard hi < freeIndex queried hcard hi' :=
    freeIndex_lt queried hcard hi hi' hlt
  rw [bitAxioms]
  refine (Set.mem_image _ _ _).mpr ⟨(CNF.bitHoleClause (freeIndex queried hcard hi)
      (freeIndex queried hcard hi') e).toBoolPoly (ZMod 2), ?_, ?_⟩
  · simp only [CNF.toBoolPolys, List.mem_map]
    exact ⟨CNF.bitHoleClause (freeIndex queried hcard hi) (freeIndex queried hcard hi') e,
      CNF.mem_bitPigeonhole.mpr ⟨_, _, e, hidx, rfl⟩, rfl⟩
  · funext σ
    rw [eval_bitHole_cube, eval_bitHole_cube]
    have haddr (j : Fin m) (hj : j ∉ queried) :
        (fun s => emb σ (j, s)) =
          quadrantAddress hℓ fun u => σ (freeIndex queried hcard hj, u) :=
      funext fun s => quadrantEmbed_of_notMem hℓ queried hcard bit extra β σ hj s
    by_cases hsmall : (fun u => σ (freeIndex queried hcard hi, u)) = e ∧
        (fun u => σ (freeIndex queried hcard hi', u)) = e
    · have hbig : (fun s => emb σ (i, s)) = a ∧ (fun s => emb σ (i', s)) = a := by
        constructor
        · rw [haddr i hi, hsmall.1, haeq]
        · rw [haddr i' hi', hsmall.2, haeq]
      rw [ite_eq_left hbig, ite_eq_left hsmall]
    · have hbig : ¬ ((fun s => emb σ (i, s)) = a ∧ (fun s => emb σ (i', s)) = a) := by
        intro h
        apply hsmall
        constructor
        · exact quadrantAddress_injective hℓ (by rw [← haddr i hi, h.1, haeq])
        · exact quadrantAddress_injective hℓ (by rw [← haddr i' hi', h.2, haeq])
      rw [ite_eq_right hbig, ite_eq_right hsmall]

/-- A collision clause, read after the quadrant embedding, is either identically zero or a
collision clause of the pigeons left in the quadrant. -/
private theorem collision_comp_zero_or_mem {m ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (queried : Finset (Fin m))
    (hcard : #queried = t) (bit : Fin t → Fin ℓ) (extra : Fin t → Fin (ℓ - 2) → Bool)
    (hfam : ∀ j b j' b', holeAddress hℓ (bit j) (extra j) b =
      holeAddress hℓ (bit j') (extra j') b' → j = j' ∧ b = b')
    (β : Fin t → Bool) {i i' : Fin m} (hlt : i < i') (a : Fin ℓ → Bool) :
    (fun σ : Fin (m - t) × Fin (ℓ - 2) → Bool =>
        evalCubeHom (Fin m × Fin ℓ) (ZMod 2)
          ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
          (quadrantEmbed hℓ queried hcard bit extra β σ)) = 0 ∨
      (fun σ => evalCubeHom (Fin m × Fin ℓ) (ZMod 2)
          ((CNF.bitHoleClause i i' a).toBoolPoly (ZMod 2))
          (quadrantEmbed hℓ queried hcard bit extra β σ)) ∈ bitAxioms (m - t) (ℓ - 2) := by
  classical
  let emb := quadrantEmbed hℓ queried hcard bit extra β
  by_cases hi : i ∈ queried <;> by_cases hi' : i' ∈ queried
  · exact Or.inl (both_queried_eq_zero hℓ queried hcard bit extra hfam β hi hi' hlt a)
  · refine Or.inl (funext fun σ => ?_)
    rw [eval_bitHole_cube]
    have hnot : ¬ ((fun s => emb σ (i, s)) = a ∧ (fun s => emb σ (i', s)) = a) := by
      intro h
      have hQ : ¬ inQuadrant hℓ fun s => emb σ (i, s) := by
        rw [show (fun s => emb σ (i, s)) = holeAddress hℓ (bit (queriedIndex queried hcard hi))
            (extra (queriedIndex queried hcard hi)) (β (queriedIndex queried hcard hi)) from
          funext fun s => quadrantEmbed_of_mem hℓ queried hcard bit extra β σ hi s]
        exact not_inQuadrant_holeAddress hℓ _ _ _
      have hF : inQuadrant hℓ fun s => emb σ (i', s) := by
        rw [show (fun s => emb σ (i', s)) = quadrantAddress hℓ
            (fun u => σ (freeIndex queried hcard hi', u)) from
          funext fun s => quadrantEmbed_of_notMem hℓ queried hcard bit extra β σ hi' s]
        exact inQuadrant_quadrantAddress hℓ _
      exact hQ (by rw [h.1, ← h.2]; exact hF)
    exact ite_eq_right hnot
  · refine Or.inl (funext fun σ => ?_)
    rw [eval_bitHole_cube]
    have hnot : ¬ ((fun s => emb σ (i, s)) = a ∧ (fun s => emb σ (i', s)) = a) := by
      intro h
      have hF : inQuadrant hℓ fun s => emb σ (i, s) := by
        rw [show (fun s => emb σ (i, s)) = quadrantAddress hℓ
            (fun u => σ (freeIndex queried hcard hi, u)) from
          funext fun s => quadrantEmbed_of_notMem hℓ queried hcard bit extra β σ hi s]
        exact inQuadrant_quadrantAddress hℓ _
      have hQ : ¬ inQuadrant hℓ fun s => emb σ (i', s) := by
        rw [show (fun s => emb σ (i', s)) = holeAddress hℓ (bit (queriedIndex queried hcard hi'))
            (extra (queriedIndex queried hcard hi')) (β (queriedIndex queried hcard hi')) from
          funext fun s => quadrantEmbed_of_mem hℓ queried hcard bit extra β σ hi' s]
        exact not_inQuadrant_holeAddress hℓ _ _ _
      exact hQ (by rw [h.2, ← h.1]; exact hF)
    exact ite_eq_right hnot
  · by_cases ha : inQuadrant hℓ a
    · exact Or.inr (free_collision_mem hℓ queried hcard bit extra β hi hi' hlt ha)
    · refine Or.inl (funext fun σ => ?_)
      rw [eval_bitHole_cube]
      have hnot : ¬ ((fun s => emb σ (i, s)) = a ∧ (fun s => emb σ (i', s)) = a) := by
        intro h
        have hF : inQuadrant hℓ fun s => emb σ (i, s) := by
          rw [show (fun s => emb σ (i, s)) = quadrantAddress hℓ
              (fun u => σ (freeIndex queried hcard hi, u)) from
            funext fun s => quadrantEmbed_of_notMem hℓ queried hcard bit extra β σ hi s]
          exact inQuadrant_quadrantAddress hℓ _
        exact ha (by rw [← h.1]; exact hF)
      exact ite_eq_right hnot

private def flipBit {t : ℕ} (j : Fin t) (β : Fin t → Bool) : Fin t → Bool :=
  fun i => if i = j then !(β i) else β i

private theorem embed_eq_of_not_distinguished {m ℓ t : ℕ} (hℓ : 2 ≤ ℓ)
    (queried : Finset (Fin m)) (hcard : #queried = t) (bit : Fin t → Fin ℓ)
    (extra : Fin t → Fin (ℓ - 2) → Bool) {S : Finset (Fin m × Fin ℓ)} {j : Fin t}
    (hnot : ((queried.orderIsoOfFin hcard j).val, bit j) ∉ S) {p : Fin m × Fin ℓ} (hp : p ∈ S)
    (β : Fin t → Bool) (σ : Fin (m - t) × Fin (ℓ - 2) → Bool) :
    quadrantEmbed hℓ queried hcard bit extra β σ p =
      quadrantEmbed hℓ queried hcard bit extra (flipBit j β) σ p := by
  by_cases hmem : p.1 ∈ queried
  · by_cases hj : queriedIndex queried hcard hmem = j
    · have hp1 : p.1 = (queried.orderIsoOfFin hcard j).val := by
        have := congrArg (fun k : Fin t => (queried.orderIsoOfFin hcard k).val) hj
        simpa [queriedIndex] using this
      have hs : p.2 ≠ bit j := by
        intro hs
        apply hnot
        rw [← hp1, ← hs]
        exact hp
      rw [quadrantEmbed_of_mem hℓ queried hcard bit extra β σ hmem p.2,
        quadrantEmbed_of_mem hℓ queried hcard bit extra (flipBit j β) σ hmem p.2, hj]
      exact holeAddress_eq_of_ne hℓ (bit j) (extra j) hs _ _
    · rw [quadrantEmbed_of_mem hℓ queried hcard bit extra β σ hmem p.2,
        quadrantEmbed_of_mem hℓ queried hcard bit extra (flipBit j β) σ hmem p.2]
      have : β (queriedIndex queried hcard hmem) =
          flipBit j β (queriedIndex queried hcard hmem) := by
        simp [flipBit, hj]
      rw [this]
  · rw [quadrantEmbed_of_notMem hℓ queried hcard bit extra β σ hmem p.2,
      quadrantEmbed_of_notMem hℓ queried hcard bit extra (flipBit j β) σ hmem p.2]

private theorem exists_undistinguished {m ℓ t : ℕ} (queried : Finset (Fin m))
    (hcard : #queried = t) (bit : Fin t → Fin ℓ) {M S : Finset (Fin m × Fin ℓ)}
    (hM : M = univ.image fun j => ((queried.orderIsoOfFin hcard j).val, bit j))
    (hne : S ≠ M) (hle : #S ≤ #M) :
    ∃ j, ((queried.orderIsoOfFin hcard j).val, bit j) ∉ S := by
  by_contra h
  push Not at h
  have hsub : M ⊆ S := by
    intro p hp
    rw [hM] at hp
    obtain ⟨j, -, rfl⟩ := mem_image.mp hp
    exact h j
  exact hne (eq_of_subset_of_card_le hsub hle).symm

private theorem add_self_eq_zero : ∀ a : ZMod 2, a + a = 0 := by decide

private theorem sum_monomial_max_embed {m ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (queried : Finset (Fin m))
    (hcard : #queried = t) (bit : Fin t → Fin ℓ) (extra : Fin t → Fin (ℓ - 2) → Bool)
    {M : Finset (Fin m × Fin ℓ)}
    (hM : M = univ.image fun j => ((queried.orderIsoOfFin hcard j).val, bit j)) :
    ∑ β : Fin t → Bool, (fun σ => monomial (ZMod 2) M
      (quadrantEmbed hℓ queried hcard bit extra β σ)) = 1 := by
  have hinj : Set.InjOn (fun j : Fin t => ((queried.orderIsoOfFin hcard j).val, bit j))
      (univ : Finset (Fin t)) := by
    intro j _ j' _ h
    exact (queried.orderIsoOfFin hcard).injective (Subtype.ext (congrArg Prod.fst h))
  funext σ
  simp only [Finset.sum_apply, Pi.one_apply]
  have hprod (β : Fin t → Bool) :
      monomial (ZMod 2) M (quadrantEmbed hℓ queried hcard bit extra β σ) =
        ∏ j : Fin t, bitVal (ZMod 2) (β j) := by
    simp only [monomial]
    rw [hM, prod_image hinj]
    refine prod_congr rfl fun j _ => ?_
    rw [quadrantEmbed_of_mem hℓ queried hcard bit extra β σ
        (queried.orderIsoOfFin hcard j).property (bit j), queriedIndex_orderIso, holeAddress_self]
  simp only [hprod]
  exact sum_prod_bitVal_eq_one

private theorem sum_monomial_ne_embed {m ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (queried : Finset (Fin m))
    (hcard : #queried = t) (bit : Fin t → Fin ℓ) (extra : Fin t → Fin (ℓ - 2) → Bool)
    {M S : Finset (Fin m × Fin ℓ)}
    (hM : M = univ.image fun j => ((queried.orderIsoOfFin hcard j).val, bit j))
    (hne : S ≠ M) (hle : #S ≤ #M) :
    ∑ β : Fin t → Bool, (fun σ => monomial (ZMod 2) S
      (quadrantEmbed hℓ queried hcard bit extra β σ)) = 0 := by
  obtain ⟨j, hj⟩ := exists_undistinguished queried hcard bit hM hne hle
  funext σ
  simp only [Finset.sum_apply, Pi.zero_apply]
  refine Finset.sum_involution (fun β _ => flipBit j β)
      (fun β _ => ?_) (fun β _ _ => ?_) (fun _ _ => mem_univ _) (fun β _ => ?_)
  · rw [show monomial (ZMod 2) S (quadrantEmbed hℓ queried hcard bit extra β σ) =
        monomial (ZMod 2) S (quadrantEmbed hℓ queried hcard bit extra (flipBit j β) σ) from by
      simp only [monomial]
      refine prod_congr rfl fun p hp => ?_
      rw [embed_eq_of_not_distinguished hℓ queried hcard bit extra hj hp]]
    exact add_self_eq_zero _
  · intro hβ
    have := congrFun hβ j
    simp [flipBit] at this
  · funext i
    by_cases hi : i = j <;> simp [flipBit, hi]

private theorem isPigeonSet_eq_image {m ℓ t : ℕ} (queried : Finset (Fin m))
    (hcard : #queried = t) {M : Finset (Fin m × Fin ℓ)}
    (hinj : Set.InjOn Prod.fst (M : Set (Fin m × Fin ℓ))) (himage : queried = M.image Prod.fst) :
    ∃ bit : Fin t → Fin ℓ,
      M = univ.image fun j => ((queried.orderIsoOfFin hcard j).val, bit j) := by
  classical
  have hpick (j : Fin t) : ∃ s : Fin ℓ, ((queried.orderIsoOfFin hcard j).val, s) ∈ M := by
    obtain ⟨q, hq, hq1⟩ := mem_image.mp (by
      rw [← himage]
      exact (queried.orderIsoOfFin hcard j).property)
    refine ⟨q.2, ?_⟩
    have hq' : q = ((queried.orderIsoOfFin hcard j).val, q.2) := Prod.ext hq1 rfl
    rwa [hq'] at hq
  let bit : Fin t → Fin ℓ := fun j => Classical.choose (hpick j)
  have hbit (j : Fin t) : ((queried.orderIsoOfFin hcard j).val, bit j) ∈ M :=
    Classical.choose_spec (hpick j)
  refine ⟨bit, ?_⟩
  ext q
  constructor
  · intro hq
    have hq1 : q.1 ∈ queried := by rw [himage]; exact mem_image.mpr ⟨q, hq, rfl⟩
    refine mem_image.mpr ⟨queriedIndex queried hcard hq1, mem_univ _, ?_⟩
    have hval : (queried.orderIsoOfFin hcard (queriedIndex queried hcard hq1)).val = q.1 := by
      simp [queriedIndex]
    have hsnd : bit (queriedIndex queried hcard hq1) = q.2 := by
      have hpair := hbit (queriedIndex queried hcard hq1)
      have : ((queried.orderIsoOfFin hcard (queriedIndex queried hcard hq1)).val, q.2) ∈ M := by
        rw [hval]
        exact hq
      exact congrArg Prod.snd (hinj hpair this rfl)
    exact Prod.ext hval hsnd
  · intro hq
    obtain ⟨j, -, rfl⟩ := mem_image.mp hq
    exact hbit j

private theorem false_of_derives_bitAxioms {m ℓ : ℕ} (hℓ : 12 ≤ ℓ) (_hm : 2 ^ ℓ < m)
    {p : (Fin m × Fin ℓ → Bool) → ZMod 2}
    (hp : p ∈ pigeonLinear m ℓ (2 ^ ℓ / (192 * ℓ))) (hp0 : p ≠ 0)
    (hder : Derives (bitAxioms m ℓ) (4 * ℓ * ((2 ^ ℓ / (192 * ℓ)) + 1)) p) : False := by
  classical
  set k := 2 ^ ℓ / (192 * ℓ)
  set D := 4 * ℓ * (k + 1)
  obtain ⟨support, hsupport⟩ := eq_sum_monomial_of_mem_pigeonLinear hp
  have hne : support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hp0 (by simpa [hempty] using hsupport)
  obtain ⟨M, hMmem, hmax⟩ := support.exists_max_image (fun S => #S.val) hne
  set t := #M.val
  have ht : t ≤ k := M.property.2
  have ht2 : 2 * t ≤ 2 ^ (ℓ - 2) :=
    (Nat.mul_le_mul_left 2 ht).trans (two_mul_k_le (by omega))
  let queried := M.val.image Prod.fst
  have hinj : Set.InjOn Prod.fst (M.val : Set (Fin m × Fin ℓ)) := M.property.1
  have hcard : #queried = t := card_image_of_injOn hinj
  obtain ⟨bit, hcover⟩ := isPigeonSet_eq_image queried hcard hinj rfl
  obtain ⟨extra, hfam⟩ := exists_holeFamily (by omega) bit ht2
  have hβ (β : Fin t → Bool) : Derives (bitAxioms (m - t) (ℓ - 2)) D
      (fun σ => p (quadrantEmbed (by omega : 2 ≤ ℓ) queried hcard bit extra β σ)) := by
    refine derives_of_zero_or_mem ?_ (derives_comp
      (embed_bit_mem_lowDegree (by omega) queried hcard bit extra β) hder)
    intro f hf
    obtain ⟨g, hg, rfl⟩ := (Set.mem_image _ _ _).mp hf
    obtain ⟨poly, hpoly, rfl⟩ := hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hpoly
    obtain ⟨i, i', a, hlt, rfl⟩ := CNF.mem_bitPigeonhole.mp hc
    exact collision_comp_zero_or_mem (by omega) queried hcard bit extra hfam β hlt a
  have hsumD := derives_sum (univ : Finset (Fin t → Bool)) fun β _ => hβ β
  have hone : ∑ β : Fin t → Bool, (fun σ =>
      p (quadrantEmbed (by omega : 2 ≤ ℓ) queried hcard bit extra β σ)) = 1 := by
    have hline (β : Fin t → Bool) :
        (fun σ => p (quadrantEmbed (by omega) queried hcard bit extra β σ)) =
          ∑ S ∈ support, fun σ => monomial (ZMod 2) S.val
            (quadrantEmbed (by omega) queried hcard bit extra β σ) := by
      funext σ
      rw [hsupport]
      simp [Finset.sum_apply]
    rw [Finset.sum_congr rfl fun β _ => hline β, Finset.sum_comm]
    suffices ∑ S ∈ support, ∑ β : Fin t → Bool, (fun σ => monomial (ZMod 2) S.val
        (quadrantEmbed (by omega) queried hcard bit extra β σ)) =
        ∑ β : Fin t → Bool, fun σ => monomial (ZMod 2) M.val
          (quadrantEmbed (by omega) queried hcard bit extra β σ) by
      rw [this]
      exact sum_monomial_max_embed (by omega) queried hcard bit extra hcover
    refine Finset.sum_eq_single M ?_ (fun h => absurd hMmem h)
    intro S hS hneS
    exact sum_monomial_ne_embed (by omega) queried hcard bit extra hcover
      (fun h => hneS (Subtype.ext h)) (hmax S hS)
  rw [hone] at hsumD
  have hbound : 6 * D ≤ 2 ^ (ℓ - 2) := by simpa [D, k] using degreeBound_le hℓ
  exact absurd (two_pow_lt_six_mul_of_refutableInDegree_bitPigeonhole (by omega)
    (refutable_of_derives_one hsumD)) (not_lt.mpr hbound)

/-- **Theorem 3.2**, in the explicit form proved in the report. For `ℓ ≥ 12`, `n = 2 ^ ℓ` and
`m > n`, with `k = ⌊n / (192 ℓ)⌋`, every semantic `ΣΠΣ` refutation of the bit pigeonhole formula
has more than `exp (k ^ 2 / m) / 4` distinct non-zero product terms. -/
theorem exp_div_four_lt_ncard_productTerms_bitPigeonhole {m ℓ : ℕ} (hℓ : 12 ≤ ℓ)
    (hm : 2 ^ ℓ < m) {len : ℕ} {π : Fin len → SigmaPiSigma (Fin m × Fin ℓ)}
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
  have hle' : ((productTerms π).ncard : ℝ) ≤ Real.exp ((k : ℝ) ^ 2 / m) / 4 := not_lt.mp hle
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
        simpa [Finset.card_attach] using (card_image_le : #circuits ≤ #S.attach)
      rw [Set.ncard_eq_toFinset_card _ (finite_productTerms π)]
      exact hattach.trans hS
    exact (Nat.cast_le.mpr hN).trans hle'
  obtain ⟨p, hp, hp0, hann⟩ := exists_pigeonLinear_annihilator circuits hrank hcard
  have hder : Derives (bitAxioms m ℓ) D p :=
    derives_from_sigmaPiSigma
      (by
        have h2 : 2 * ℓ ≤ 4 * ℓ := Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)
        have h4 : 4 * ℓ ≤ 4 * ℓ * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        simpa [D] using h2.trans h4)
      (rankDegree_le (by omega : 1 ≤ ℓ))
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
  exact false_of_derives_bitAxioms hℓ hm hp hp0 hder

end Cslib.Logic.PL.SemanticPC
