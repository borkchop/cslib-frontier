/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Complexity
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Computability.Circuit.Boolean.Comparison
import CslibFrontier.Computability.Circuit.Boolean.Equality
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Complexity.Composition
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Sorted-list membership by binary search

Lexicographic order on bit strings, with index `0` most significant, and the circuit cost of
testing membership in a monotone table by binary search. The table is addressed by the binary
digits of its index. One step reads the candidate row once and compares it with the query, so `b`
steps on a table of length `2 ^ b` cost `b` row-reads plus a linear comparison, not one read per
table entry.

This is the circuit half of the warm-up magnification argument in
[Atserias and Müller, Theorem 12][AtseriasMuller2025]: a small circuit for the bits of a
lex-sorted list yields a small circuit for membership, by binary search. The source counts
`⌈log t⌉ · n` calls to the bit circuit. Here the index is the string number in a power-of-two
table (sentinel rows fill the unused addresses), which is the same search with the index wired
from the comparison bits.

## Main definitions

* `Cslib.Circuits.Boolean.lexLE`: lexicographic order, index `0` most significant.
* `Cslib.Circuits.Boolean.bitVal`, `Cslib.Circuits.Boolean.ofNatBits`: the unsigned value of an
  index, least significant bit first, and its inverse.
* `Cslib.Circuits.Boolean.lexMono`: a table is sorted by the unsigned index.
* `Cslib.Circuits.Boolean.search`: binary search on a monotone table.
* `Cslib.Circuits.Boolean.sortedMem`: the bit that says the query equals the row found.
* `Cslib.Circuits.Boolean.augment`: a real string with a leading `false`, below the sentinel.
* `Cslib.Circuits.Boolean.paddingEntry`: a power-of-two monotone extension of a finite set,
  real strings first and a strict sentinel after them.
* `Cslib.Circuits.Boolean.rowCost`: the gate cost of one binary-search step.

## Main results

* `Cslib.Circuits.Boolean.lexLE_iff`: `lexLE` is lexicographic order with index `0` most
  significant. `lexLE_refl`, `lexLE_trans`, `lexLE_total` and `lexLE_antisymm` say it is a total
  order.
* `Cslib.Circuits.Boolean.complexity_lexLE_le`: one comparison costs `5 n + 1` gates.
* `Cslib.Circuits.Boolean.search_mem_iff`: binary search finds a row if and only if the query
  occurs.
* `Cslib.Circuits.Boolean.sortedMem_iff`: the membership bit is that same fact.
* `Cslib.Circuits.Boolean.complexity_sortedMem_le`: membership costs
  `(b + 2) * (complexity(entry) + 10 w + 8)` gates.
* `Cslib.Circuits.Boolean.paddingEntry_mono`, `Cslib.Circuits.Boolean.paddingEntry_mem_iff`:
  the padded table is monotone and its rows are the augmented members of the set.
* The interface of the definitions above: `bitVal_lt`, `bitVal_injective`, `testBit_bitVal`,
  `bitVal_ofNatBits`, `augment_zero`, `augment_succ`, `paddingEntry_of_lt`,
  `paddingEntry_of_ge` and `rowCost_mono`.

## References

* [A. Atserias, M. Müller, *Simple general magnification of circuit lower bounds*,
  Theorem 12][AtseriasMuller2025]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

variable {b n w : ℕ}

/-! ### Lexicographic order -/

/-- Reverse the bit order. `BitString.equivFin` reads index `0` as least significant, so the
reverse reads index `0` as most significant. -/
private def reverse {n : ℕ} (x : BitString n) : BitString n :=
  fun i => x (Fin.rev i)

/-- The lexicographic key: index `0` is the most significant bit. -/
private def lexKey {n : ℕ} (x : BitString n) : ℕ :=
  BitString.equivFin n (reverse x)

/-- Lexicographic order on bit strings, index `0` most significant. -/
def lexLE {n : ℕ} (x y : BitString n) : Prop :=
  lexKey x ≤ lexKey y

@[no_expose] instance (n : ℕ) : DecidableRel (lexLE (n := n)) :=
  fun x y => inferInstanceAs (Decidable (lexKey x ≤ lexKey y))

private lemma reverse_reverse {n : ℕ} (x : BitString n) : reverse (reverse x) = x := by
  funext i
  simp [reverse, Fin.rev_rev]

private lemma lexKey_injective {n : ℕ} : Function.Injective (lexKey (n := n)) := by
  intro x y h
  have hrev : reverse x = reverse y := (BitString.equivFin n).injective (Fin.ext h)
  simpa [reverse_reverse] using congrArg reverse hrev

private lemma lexKey_lt {n : ℕ} (x : BitString n) : lexKey x < 2 ^ n :=
  (BitString.equivFin n (reverse x)).isLt

private lemma lexKey_cons {n : ℕ} (a : Bool) (x : BitString n) :
    lexKey (Fin.cons a x : BitString (n + 1)) = a.toNat * 2 ^ n + lexKey x := by
  have hinit : Fin.init (reverse (Fin.cons a x : BitString (n + 1))) = reverse x := by
    funext i
    simp [Fin.init, reverse, Fin.rev_castSucc]
  simp [lexKey, BitString.val_equivFin_succ, hinit, reverse, add_comm]

/-- `lexLE` is lexicographic order on `n`-bit strings with index `0` most significant. -/
theorem lexLE_iff {n : ℕ} {x y : BitString n} :
    lexLE x y ↔ x = y ∨ ∃ i : Fin n, (∀ j < i, x j = y j) ∧ x i = false ∧ y i = true := by
  induction n with
  | zero => simp [lexLE, Subsingleton.elim x y]
  | succ n ih =>
    obtain ⟨a, x, rfl⟩ : ∃ (a : Bool) (x' : BitString n), x = Fin.cons a x' :=
      ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    obtain ⟨b, y, rfl⟩ : ∃ (b : Bool) (y' : BitString n), y = Fin.cons b y' :=
      ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
    have hx := lexKey_lt x
    have hy := lexKey_lt y
    simp only [lexLE, lexKey_cons] at ih ⊢
    cases a <;> cases b <;>
      simp [ih, Fin.exists_fin_succ, Fin.forall_fin_succ, Fin.succ_lt_succ_iff, Fin.cons_inj] <;>
      omega

/-- Lexicographic order is reflexive. -/
lemma lexLE_refl {n : ℕ} (x : BitString n) : lexLE x x :=
  le_rfl

/-- Lexicographic order is transitive. -/
lemma lexLE_trans {n : ℕ} {x y z : BitString n} (hxy : lexLE x y) (hyz : lexLE y z) : lexLE x z :=
  le_trans hxy hyz

/-- Lexicographic order is total. -/
lemma lexLE_total {n : ℕ} (x y : BitString n) : lexLE x y ∨ lexLE y x :=
  le_total (lexKey x) (lexKey y)

/-- Lexicographic order is antisymmetric. -/
lemma lexLE_antisymm {n : ℕ} {x y : BitString n} (hxy : lexLE x y) (hyx : lexLE y x) : x = y :=
  lexKey_injective (le_antisymm hxy hyx)

instance (n : ℕ) : IsTrans (BitString n) lexLE :=
  ⟨fun _ _ _ => lexLE_trans⟩

instance (n : ℕ) : Std.Antisymm (lexLE (n := n)) :=
  ⟨fun _ _ => lexLE_antisymm⟩

instance (n : ℕ) : Std.Total (lexLE (n := n)) :=
  ⟨lexLE_total⟩

/-- Unsigned value of an index, least significant bit first, matching `BitString.equivFin`. -/
def bitVal {b : ℕ} (j : BitString b) : ℕ :=
  BitString.equivFin b j

/-- An unsigned index of `b` bits is below `2 ^ b`. -/
lemma bitVal_lt {b : ℕ} (j : BitString b) : bitVal j < 2 ^ b :=
  (BitString.equivFin b j).isLt

/-- Bit `i` of the unsigned value is the `i`-th entry. -/
lemma testBit_bitVal {b : ℕ} (j : BitString b) (i : Fin b) : (bitVal j).testBit (i : ℕ) = j i := by
  rw [bitVal]
  exact BitString.testBit_equivFin j i

/-- Distinct indices have distinct unsigned values. -/
lemma bitVal_injective {b : ℕ} : Function.Injective (bitVal (b := b)) :=
  fun _ _ h => (BitString.equivFin b).injective (Fin.ext h)

@[simp] private lemma bitVal_zero {b : ℕ} : bitVal (fun _ : Fin b => false) = 0 := by
  simp [bitVal, BitString.val_equivFin_false]

/-- The unique index with unsigned value `v`. -/
def ofNatBits {b : ℕ} (v : ℕ) (hv : v < 2 ^ b) : BitString b :=
  (BitString.equivFin b).symm ⟨v, hv⟩

/-- `ofNatBits` realizes the requested unsigned value. -/
@[simp] lemma bitVal_ofNatBits {b : ℕ} {v : ℕ} (hv : v < 2 ^ b) : bitVal (ofNatBits v hv) = v := by
  simp [bitVal, ofNatBits]

private lemma bitVal_update_true {b : ℕ} {j : BitString b} {k : Fin b} (hj : j k = false) :
    bitVal (Function.update j k true) = bitVal j + 2 ^ (k : ℕ) := by
  simp only [bitVal, BitString.val_equivFin_eq_sum]
  have hterm (i : Fin b) : (Function.update j k true i).toNat * 2 ^ (i : ℕ) =
      (j i).toNat * 2 ^ (i : ℕ) + if i = k then 2 ^ (k : ℕ) else 0 := by
    by_cases hi : i = k
    · subst hi
      simp [hj]
    · simp [hi]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- A real string, with a leading `false` so that it precedes the all-`true` sentinel. -/
def augment {n : ℕ} (x : BitString n) : BitString (n + 1) :=
  fun i => if h : i.val = 0 then false else
    x ⟨i.val - 1, by have hi := i.isLt; omega⟩

/-- The leading bit of an augmented string is `false`. -/
lemma augment_zero {n : ℕ} (x : BitString n) : augment x 0 = false := by
  simp [augment]

/-- The remaining bits of an augmented string are the original string. -/
lemma augment_succ {n : ℕ} (x : BitString n) (i : Fin n) :
    augment x i.succ = x i := by
  have hne : (i.succ : ℕ) ≠ 0 := by
    rw [Fin.val_succ]
    exact Nat.succ_ne_zero _
  simp only [augment]
  rw [dite_eq_right hne]
  apply congrArg x
  apply Fin.ext
  simp [Fin.val_succ]

private lemma init_reverse_augment {n : ℕ} (x : BitString n) :
    Fin.init (reverse (augment x)) = reverse x := by
  funext i
  have hi : (i : ℕ) < n := i.isLt
  have hL : ((Fin.rev (i.castSucc : Fin (n + 1))) : ℕ) = n - (i : ℕ) := by
    simp [Fin.val_rev, Fin.val_castSucc]
  have hpos : 0 < n - (i : ℕ) := Nat.sub_pos_of_lt hi
  have hne : ((Fin.rev (i.castSucc : Fin (n + 1))) : ℕ) ≠ 0 := by
    rw [hL]
    omega
  have hR : ((Fin.rev i) : ℕ) = n - ((i : ℕ) + 1) := by
    simp [Fin.val_rev]
  simp only [Fin.init, reverse, augment]
  split_ifs with hcond
  · exact absurd hcond hne
  · apply congrArg x
    apply Fin.ext
    change (Fin.rev (i.castSucc : Fin (n + 1))).val - 1 = (Fin.rev i).val
    rw [hL, hR]
    omega

private lemma reverse_augment_last {n : ℕ} (x : BitString n) :
    reverse (augment x) (Fin.last n) = false := by
  have hrev : Fin.rev (Fin.last n) = (0 : Fin (n + 1)) := by
    apply Fin.ext
    simp [Fin.rev, Fin.val_last]
  simp [reverse, augment, hrev]

private lemma lexKey_augment {n : ℕ} (x : BitString n) : lexKey (augment x) = lexKey x := by
  unfold lexKey
  rw [BitString.val_equivFin_succ, reverse_augment_last, Bool.toNat_false, zero_mul, add_zero,
    init_reverse_augment]

private lemma lexLE_augment {n : ℕ} {x y : BitString n} :
    lexLE (augment x) (augment y) ↔ lexLE x y := by
  simp [lexLE, lexKey_augment]

private lemma augment_injective {n : ℕ} : Function.Injective (augment (n := n)) := by
  intro x y h
  funext i
  have := congrFun h i.succ
  simpa [augment_succ] using this

private lemma augment_ne_sentinel {n : ℕ} (x : BitString n) : augment x ≠ fun _ => true := by
  intro h
  have := congrFun h 0
  simp [augment_zero] at this

/-- The all-`true` sentinel is strictly above every augmented real string. -/
private lemma lexLT_augment_sentinel {n : ℕ} (x : BitString n) :
    lexKey (augment x) < lexKey (fun _ : Fin (n + 1) => true) := by
  have hreal : lexKey (augment x) < 2 ^ n := by
    rw [lexKey_augment]
    exact (BitString.equivFin n (reverse x)).isLt
  have hsent : 2 ^ n ≤ lexKey (fun _ : Fin (n + 1) => true) := by
    unfold lexKey
    rw [BitString.val_equivFin_succ]
    have hlast : reverse (fun _ : Fin (n + 1) => true) (Fin.last n) = true := by
      simp [reverse]
    simp [hlast]
  omega

/-! ### Comparison circuits -/

/-- Feed `leCircuit` the bit-reversal of each half, so its numeric order is lexicographic order. -/
private def lexSelect (n : ℕ) : Fin (n + n) → Fin (n + n) :=
  Fin.append (fun i => Fin.castAdd n (Fin.rev i)) (fun i => Fin.natAdd n (Fin.rev i))

private lemma append_comp_lexSelect {n : ℕ} (x y : BitString n) :
    Fin.append x y ∘ lexSelect n = Fin.append (reverse x) (reverse y) := by
  funext i
  by_cases h : i.val < n
  · have hi : i = Fin.castAdd n ⟨i.val, h⟩ := Fin.ext (by simp)
    rw [hi]
    simp only [Function.comp_apply, lexSelect, Fin.append_left, reverse]
  · have hi' : i.val - n < n := by
      have := i.isLt
      omega
    have hi : i = Fin.natAdd n ⟨i.val - n, hi'⟩ := by
      apply Fin.ext
      have hnat : (Fin.natAdd n ⟨i.val - n, hi'⟩ : ℕ) = n + (i.val - n) := by
        simpa [Fin.val_mk] using Fin.val_natAdd n ⟨i.val - n, hi'⟩
      rw [hnat]
      omega
    rw [hi]
    simp only [Function.comp_apply, lexSelect, Fin.append_right, reverse]

/-- One lexicographic comparison of two `n`-bit strings. -/
private def lexLeCircuit (n : ℕ) : Circuit signature (n + n) 1 :=
  (leCircuit n).comp (Circuit.wiring signature (lexSelect n))

@[simp] private theorem size_lexLeCircuit (n : ℕ) : (lexLeCircuit n).size = 5 * n + 1 := by
  simp [lexLeCircuit, size_leCircuit]

private theorem eval_lexLeCircuit {n : ℕ} (x y : BitString n) :
    (lexLeCircuit n).eval interpretation (Fin.append x y) =
      fun _ => decide (lexLE x y) := by
  simp only [lexLeCircuit, circuit_simps, append_comp_lexSelect, eval_leCircuit]
  funext i
  simp [lexLE, lexKey]

/-- Comparing the two halves of a `2 n`-bit input, lexicographically, costs `5 n + 1` gates. -/
theorem complexity_lexLE_le (n : ℕ) :
    complexity interpretation (single fun xy : BitString (n + n) =>
      decide (lexLE (BitString.fstBits xy) (BitString.sndBits xy))) ≤ 5 * n + 1 := by
  have hcomp : (lexLeCircuit n).Computes interpretation
      (single fun xy : BitString (n + n) =>
        decide (lexLE (BitString.fstBits xy) (BitString.sndBits xy))) := by
    rw [Circuit.computes_single_iff]
    intro xy
    have h := eval_lexLeCircuit (BitString.fstBits xy) (BitString.sndBits xy)
    simpa [BitString.append_fstBits_sndBits] using congrFun h 0
  exact (complexity_le_of_computes _ hcomp).trans (by simp [size_lexLeCircuit])

/-- `6 n + 1` gates test whether the two halves of a `2 n`-bit input are equal. -/
private lemma complexity_eqBits_le (n : ℕ) :
    complexity interpretation (single fun xy : BitString (n + n) =>
      decide (BitString.fstBits xy = BitString.sndBits xy)) ≤ 6 * n + 1 := by
  refine (complexity_le_of_computes
    (Formula.equalBits (Fin.castAdd n) (Fin.natAdd n)).toCircuit ?_).trans (by simp)
  rw [Circuit.computes_single_iff]
  intro xy
  rw [Formula.eval_toCircuit, Bool.eq_iff_iff, Formula.eval_equalBits_iff, decide_eq_true_iff]
  rfl

/-! ### Binary search on a monotone table -/

/-- A table is monotone when a larger unsigned index holds a lexicographically larger row. -/
@[expose] def lexMono {b w : ℕ} (entry : BitString b → BitString w) : Prop :=
  ∀ j j' : BitString b, bitVal j ≤ bitVal j' → lexLE (entry j) (entry j')

/-- A multiple of `2 ^ (k + 1)` has bit `k` clear. -/
private lemma bit_false_of_mul_pow {b : ℕ} {idx : BitString b} {k q : ℕ} (hk : k < b)
    (h : bitVal idx = q * 2 ^ (k + 1)) : idx ⟨k, hk⟩ = false := by
  have hmod : bitVal idx % 2 ^ (k + 1) = 0 := by
    rw [h]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)
  have htest : (bitVal idx).testBit k = false := by
    have ht := Nat.testBit_mod_two_pow (bitVal idx) (k + 1) k
    rw [hmod] at ht
    have hlt : k < k + 1 := Nat.lt_succ_self k
    rw [Nat.zero_testBit, decide_eq_true hlt, Bool.true_and] at ht
    exact ht.symm
  simp only [bitVal] at htest
  rw [BitString.testBit_equivFin idx ⟨k, hk⟩] at htest
  exact htest

/-- Unsigned indices whose row is lexicographically at most the query. -/
private def feasible {b w : ℕ} (entry : BitString b → BitString w) (x : BitString w) : Finset ℕ :=
  (Finset.univ.filter fun j : BitString b => lexLE (entry j) x).image bitVal

private lemma mem_feasible {b w : ℕ} {entry : BitString b → BitString w} {x : BitString w}
    {j : BitString b} : bitVal j ∈ feasible entry x ↔ lexLE (entry j) x := by
  constructor
  · intro h
    obtain ⟨j', hj', hval⟩ := Finset.mem_image.mp h
    have hle : lexLE (entry j') x := (Finset.mem_filter.mp hj').2
    simpa [bitVal_injective hval] using hle
  · intro h
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

private lemma exists_of_feasible {b w : ℕ} {entry : BitString b → BitString w} {x : BitString w}
    {v : ℕ} (hv : v ∈ feasible entry x) :
    ∃ j : BitString b, bitVal j = v ∧ lexLE (entry j) x := by
  obtain ⟨j, hj, hval⟩ := Finset.mem_image.mp hv
  exact ⟨j, hval, (Finset.mem_filter.mp hj).2⟩

/-- Greatest feasible index, or `0` when no row is at most the query. -/
private noncomputable def searchTarget {b w : ℕ} (entry : BitString b → BitString w)
    (x : BitString w) : ℕ :=
  (feasible entry x).max.unbotD 0

private lemma searchTarget_empty {b w : ℕ} {entry : BitString b → BitString w} {x : BitString w}
    (h : feasible entry x = ∅) : searchTarget entry x = 0 := by
  simp [searchTarget, h, Finset.max_empty, WithBot.unbotD_bot]

private lemma searchTarget_mem {b w : ℕ} {entry : BitString b → BitString w} {x : BitString w}
    (h : (feasible entry x).Nonempty) : searchTarget entry x ∈ feasible entry x := by
  obtain ⟨a, ha⟩ := Finset.max_of_nonempty h
  have hT : searchTarget entry x = a := by
    simp [searchTarget, ha, WithBot.unbotD_coe]
  simpa [hT] using Finset.mem_of_max ha

private lemma le_searchTarget {b w : ℕ} {entry : BitString b → BitString w} {x : BitString w}
    {v : ℕ} (hv : v ∈ feasible entry x) : v ≤ searchTarget entry x := by
  have hne : (feasible entry x).Nonempty := ⟨v, hv⟩
  obtain ⟨a, ha⟩ := Finset.max_of_nonempty hne
  have hvle : v ≤ a := Finset.le_max_of_eq hv ha
  have hT : searchTarget entry x = a := by
    simp [searchTarget, ha, WithBot.unbotD_coe]
  simpa [hT] using hvle

private lemma searchTarget_lt {b w : ℕ} (entry : BitString b → BitString w) (x : BitString w) :
    searchTarget entry x < 2 ^ b := by
  by_cases h : (feasible entry x).Nonempty
  · obtain ⟨j, hj, -⟩ := exists_of_feasible (searchTarget_mem h)
    rw [← hj]
    exact bitVal_lt j
  · rw [searchTarget_empty (Finset.not_nonempty_iff_eq_empty.mp h)]
    exact Nat.two_pow_pos b

/-- A row above the query sits above the greatest feasible index, when its index is positive. -/
private lemma searchTarget_lt_bitVal {b w : ℕ} {entry : BitString b → BitString w}
    (hmono : lexMono entry) {x : BitString w} {j : BitString b} (hj : 0 < bitVal j)
    (hp : ¬ lexLE (entry j) x) : searchTarget entry x < bitVal j := by
  refine Nat.lt_of_not_le fun hge => ?_
  rcases Finset.eq_empty_or_nonempty (feasible entry x) with h | h
  · rw [searchTarget_empty h] at hge
    omega
  · obtain ⟨jT, hval, hjT⟩ := exists_of_feasible (searchTarget_mem h)
    exact hp (lexLE_trans (hmono j jT (hval ▸ hge)) hjT)

/-- Write the decision bit at position `k`. When that bit was clear, this keeps the candidate
whose row is at most the query and otherwise leaves the index unchanged. -/
private def stepBit {b w : ℕ} (entry : BitString b → BitString w) (k : Fin b) (idx : BitString b)
    (x : BitString w) : BitString b :=
  Function.update idx k (decide (lexLE (entry (Function.update idx k true)) x))

/-- Decide bits `k - 1, …, 0`, high bit first. Bits already fixed stay fixed. -/
private def searchGo {b w : ℕ} (entry : BitString b → BitString w) : ℕ → BitString b →
    BitString w → BitString b
  | 0, idx, _ => idx
  | k + 1, idx, x =>
    if h : k < b then searchGo entry k (stepBit entry ⟨k, h⟩ idx x) x
    else searchGo entry k idx x

/-- One binary-search step replaces the index by the next prefix of the greatest feasible value. -/
private lemma stepBit_prefix {b w : ℕ} {entry : BitString b → BitString w}
    (hmono : lexMono entry) (x : BitString w) {k : ℕ} (hk : k < b) {idx : BitString b}
    (hidx : bitVal idx = searchTarget entry x / 2 ^ (k + 1) * 2 ^ (k + 1)) :
    bitVal (stepBit entry ⟨k, hk⟩ idx x) = searchTarget entry x / 2 ^ k * 2 ^ k := by
  have hbit : idx ⟨k, hk⟩ = false := bit_false_of_mul_pow hk hidx
  obtain ⟨m, hm⟩ : ∃ m, searchTarget entry x / 2 ^ k = m := ⟨_, rfl⟩
  have hP : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hm] at hidx
  rw [hm]
  have hcand : bitVal (Function.update idx ⟨k, hk⟩ true) = (2 * (m / 2) + 1) * 2 ^ k := by
    rw [bitVal_update_true hbit, hidx]
    ring
  unfold stepBit
  by_cases hp : lexLE (entry (Function.update idx ⟨k, hk⟩ true)) x
  · have hle := le_searchTarget (mem_feasible.mpr hp)
    rw [hcand] at hle
    have hm1 := (Nat.le_div_iff_mul_le hP).mpr hle
    rw [hm] at hm1
    rw [decide_eq_true hp, hcand, show 2 * (m / 2) + 1 = m by omega]
  · have hlt := searchTarget_lt_bitVal hmono (by rw [hcand]; positivity) hp
    rw [hcand] at hlt
    have hm0 := (Nat.div_lt_iff_lt_mul hP).mpr hlt
    rw [hm] at hm0
    have h2 : 2 * (m / 2) = m := by omega
    rw [decide_eq_false hp, Function.update_eq_self_iff.mpr hbit.symm, hidx]
    calc m / 2 * (2 ^ k * 2) = 2 * (m / 2) * 2 ^ k := by ring
      _ = m * 2 ^ k := by rw [h2]

private lemma searchGo_bitVal {b w : ℕ} {entry : BitString b → BitString w} (hmono : lexMono entry)
    (x : BitString w) (k : ℕ) (hk : k ≤ b) (idx : BitString b)
    (hidx : bitVal idx = searchTarget entry x / 2 ^ k * 2 ^ k) :
    bitVal (searchGo entry k idx x) = searchTarget entry x := by
  induction k generalizing idx with
  | zero =>
    simpa [searchGo, Nat.pow_zero, Nat.div_one, Nat.one_mul] using hidx
  | succ k ih =>
    have hklt : k < b := by omega
    simp only [searchGo, hklt, dite_true]
    exact ih (Nat.le_of_succ_le hk) (stepBit entry ⟨k, hklt⟩ idx x)
      (stepBit_prefix hmono x hklt hidx)

/-- Binary search from the zero index, high bit first. -/
def search {b w : ℕ} (entry : BitString b → BitString w) (x : BitString w) : BitString b :=
  searchGo entry b (fun _ => false) x

private lemma search_bitVal {b w : ℕ} {entry : BitString b → BitString w} (hmono : lexMono entry)
    (x : BitString w) : bitVal (search entry x) = searchTarget entry x := by
  have hdiv : searchTarget entry x / 2 ^ b = 0 :=
    Nat.div_eq_of_lt (searchTarget_lt entry x)
  simpa [search, bitVal_zero, hdiv, Nat.zero_mul] using
    searchGo_bitVal hmono x b le_rfl (fun _ => false) (by simp [bitVal_zero, hdiv])

/-- On a monotone table, the row found equals the query if and only if the query occurs. -/
theorem search_mem_iff {b w : ℕ} {entry : BitString b → BitString w} (hmono : lexMono entry)
    (x : BitString w) : entry (search entry x) = x ↔ ∃ j, entry j = x := by
  constructor
  · intro h
    exact ⟨search entry x, h⟩
  · intro ⟨j, hj⟩
    have hfeas : bitVal j ∈ feasible entry x :=
      mem_feasible.mpr (by simpa [hj] using lexLE_refl x)
    have hne : (feasible entry x).Nonempty := ⟨bitVal j, hfeas⟩
    obtain ⟨jT, hval, hjT⟩ := exists_of_feasible (searchTarget_mem hne)
    have hle : bitVal j ≤ bitVal jT := by simpa [hval] using le_searchTarget hfeas
    have hback : lexLE x (entry jT) := by simpa [hj] using hmono j jT hle
    have heq : entry jT = x := lexLE_antisymm hjT hback
    have hsearch : search entry x = jT := bitVal_injective (by rw [search_bitVal hmono, hval])
    simpa [hsearch] using heq

/-- Whether the row found by binary search equals the query. -/
def sortedMem {b w : ℕ} (entry : BitString b → BitString w) (x : BitString w) : Bool :=
  decide (entry (search entry x) = x)

/-- The membership bit is true exactly on rows of a monotone table. -/
theorem sortedMem_iff {b w : ℕ} {entry : BitString b → BitString w} (hmono : lexMono entry)
    (x : BitString w) : sortedMem entry x = true ↔ ∃ j, entry j = x := by
  rw [sortedMem, decide_eq_true_iff, search_mem_iff hmono]

/-! ### Power-of-two padding -/

/-- The sorted list of `s`, placed at the first addresses as augmented strings, and the all-`true`
sentinel afterwards. Augmentation keeps every real row strictly below the sentinel, so the table
stays monotone. -/
def paddingEntry {n b : ℕ} (s : Finset (BitString n)) (j : BitString b) : BitString (n + 1) :=
  if h : bitVal j < s.card then
    augment ((s.sort lexLE).get ⟨bitVal j, by rw [Finset.length_sort]; exact h⟩)
  else
    fun _ => true

/-- Below the cardinality, the row is the augmented sorted element at that index. -/
theorem paddingEntry_of_lt {n b : ℕ} {s : Finset (BitString n)} {j : BitString b}
    (hj : bitVal j < s.card) :
    paddingEntry s j =
      augment ((s.sort lexLE).get ⟨bitVal j, by rw [Finset.length_sort]; exact hj⟩) := by
  simp [paddingEntry, hj]

/-- At or past the cardinality, the row is the all-`true` sentinel. -/
theorem paddingEntry_of_ge {n b : ℕ} {s : Finset (BitString n)} {j : BitString b}
    (hj : s.card ≤ bitVal j) : paddingEntry s j = fun _ => true := by
  simp only [paddingEntry]
  rw [dite_eq_right (Nat.not_lt_of_ge hj)]

/-- Padding is monotone whether or not every element fits in `b` bits. -/
theorem paddingEntry_mono {n b : ℕ} (s : Finset (BitString n)) :
    lexMono (paddingEntry (b := b) s) := by
  intro j j' hle
  by_cases hj : bitVal j < s.card
  · by_cases hj' : bitVal j' < s.card
    · rw [paddingEntry_of_lt hj, paddingEntry_of_lt hj', lexLE_augment]
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact List.Pairwise.rel_get_of_lt (Finset.pairwise_sort s lexLE) (by
          rw [Fin.lt_def]
          exact hlt)
      · have hidx :
            (⟨bitVal j, by rw [Finset.length_sort]; exact hj⟩ : Fin (s.sort lexLE).length) =
              ⟨bitVal j', by rw [Finset.length_sort]; exact hj'⟩ := Fin.ext heq
        rw [hidx]
        exact lexLE_refl _
    · rw [paddingEntry_of_lt hj, paddingEntry_of_ge (Nat.le_of_not_lt hj')]
      exact le_of_lt (lexLT_augment_sentinel _)
  · rw [paddingEntry_of_ge (Nat.le_of_not_lt hj),
      paddingEntry_of_ge (le_trans (Nat.le_of_not_lt hj) hle)]
    exact lexLE_refl _

/-- A string occurs in `s` exactly when its augmentation is a row, once `s` fits in the table. -/
theorem paddingEntry_mem_iff {n b : ℕ} {s : Finset (BitString n)} (hcard : s.card ≤ 2 ^ b)
    (x : BitString n) : (∃ j, paddingEntry (b := b) s j = augment x) ↔ x ∈ s := by
  constructor
  · intro ⟨j, hj⟩
    have hlt : bitVal j < s.card := by
      by_contra hge
      exact augment_ne_sentinel x (hj.symm.trans (paddingEntry_of_ge (Nat.le_of_not_lt hge)))
    have hrow := paddingEntry_of_lt hlt
    have hx : (s.sort lexLE).get ⟨bitVal j, by rw [Finset.length_sort]; exact hlt⟩ = x :=
      augment_injective (by rw [← hrow, hj])
    exact (Finset.mem_sort lexLE).mp
      (List.mem_iff_get.mpr ⟨⟨bitVal j, by rw [Finset.length_sort]; exact hlt⟩, hx⟩)
  · intro hx
    have hxsort : x ∈ s.sort lexLE := (Finset.mem_sort lexLE).mpr hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hxsort
    have hlen : (i : ℕ) < s.card := by simpa [Finset.length_sort] using i.isLt
    have hi2 : (i : ℕ) < 2 ^ b := lt_of_lt_of_le hlen hcard
    have hcardLt : bitVal (ofNatBits (i : ℕ) hi2) < s.card := by
      rw [bitVal_ofNatBits]
      exact hlen
    refine ⟨ofNatBits (i : ℕ) hi2, ?_⟩
    rw [paddingEntry_of_lt hcardLt]
    apply congrArg augment
    have hlenFin : bitVal (ofNatBits (i : ℕ) hi2) < (s.sort lexLE).length := by
      have h := hcardLt
      rw [← Finset.length_sort (s := s) (r := lexLE)] at h
      exact h
    have hidx :
        (⟨bitVal (ofNatBits (i : ℕ) hi2), hlenFin⟩ : Fin (s.sort lexLE).length) = i := by
      apply Fin.ext
      change bitVal (ofNatBits (i : ℕ) hi2) = (i : ℕ)
      rw [bitVal_ofNatBits]
    simpa [hidx] using hi

/-! ### Circuit cost -/

/-- One binary-search step, charged loosely enough for the exponent in Theorem 12: one row, one
comparison, and the constant gates that hardwire a bit. -/
@[expose] def rowCost (entryCost w : ℕ) : ℕ :=
  entryCost + 10 * w + 8

/-- The row cost is monotone in the entry cost. -/
theorem rowCost_mono {a b w : ℕ} (h : a ≤ b) : rowCost a w ≤ rowCost b w := by
  simp [rowCost, h]

/-- Feed bit `k` as the constant `true` and every other index bit from the low half of a word
whose first `w` bits are the query. -/
private def candSubst {b w : ℕ} (k : Fin b) : Fin b → Fin (w + b) ⊕ Bool :=
  fun i => if i = k then .inr true else .inl (Fin.natAdd w i)

private lemma substitute_candSubst {b w : ℕ} (k : Fin b) (z : BitString (w + b)) :
    substitute (candSubst (w := w) k) z = Function.update (BitString.sndBits z) k true := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [substitute, candSubst]
  · simp [substitute, candSubst, hi]

/-- The decision bit of step `k`: the candidate row with bit `k` set is at most the query. -/
private def decBit {b w : ℕ} (entry : BitString b → BitString w) (k : Fin b)
    (z : BitString (w + b)) : Bool :=
  decide (lexLE (entry (substitute (candSubst (w := w) k) z)) (z ∘ Fin.castAdd b))

private lemma complexity_decBit_le {b w : ℕ} (entry : BitString b → BitString w) (k : Fin b) :
    complexity interpretation (single (decBit entry k)) ≤
      complexity interpretation entry + 5 * w + 3 := by
  have hrow : complexity interpretation (fun z : BitString (w + b) =>
        Fin.append (entry (substitute (candSubst (w := w) k) z)) (z ∘ Fin.castAdd b)) ≤
      complexity interpretation
        (fun z : BitString (w + b) => entry (substitute (candSubst (w := w) k) z)) + 0 :=
    (complexity_append_le (I := interpretation) _ fun z : BitString (w + b) =>
      z ∘ Fin.castAdd b).trans_eq (by rw [complexity_wiring])
  have hent : complexity interpretation
      (fun z : BitString (w + b) => entry (substitute (candSubst (w := w) k) z)) ≤
      complexity interpretation (substitute (candSubst (w := w) k)) +
        complexity interpretation entry :=
    complexity_comp_le _ _
  have hcmp : complexity interpretation (single (decBit entry k)) ≤
      complexity interpretation (fun z : BitString (w + b) =>
        Fin.append (entry (substitute (candSubst (w := w) k) z)) (z ∘ Fin.castAdd b)) +
      complexity interpretation (single fun xy : BitString (w + w) =>
        decide (lexLE (BitString.fstBits xy) (BitString.sndBits xy))) := by
    convert complexity_comp_le (I := interpretation) _ _ using 2
    funext z i
    simp [decBit, single]
  have hsub := complexity_substitute_le_two (candSubst (w := w) k)
  have hlex := complexity_lexLE_le w
  omega

/-- Binary-search step `k` on a word holding the query and the current index. -/
private def stepOn {b w : ℕ} (entry : BitString b → BitString w) (k : Fin b)
    (z : BitString (w + b)) : BitString b :=
  Fin.append (z ∘ Fin.natAdd w) (single (decBit entry k) z) ∘
    fun i => if i = k then Fin.natAdd b 0 else Fin.castAdd 1 i

private lemma stepOn_stepBit {b w : ℕ} (entry : BitString b → BitString w) (k : Fin b)
    (z : BitString (w + b)) :
    stepOn entry k z = stepBit entry k (BitString.sndBits z) (BitString.fstBits z) := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp only [stepOn, stepBit, decBit, single, substitute_candSubst, Function.comp_apply,
      Function.update_self, Fin.append_right, ite_true]
    rfl
  · simp [stepOn, stepBit, hi]

private lemma complexity_stepOn_le {b w : ℕ} (entry : BitString b → BitString w) (k : Fin b) :
    complexity interpretation (stepOn entry k) ≤ rowCost (complexity interpretation entry) w := by
  have hd := complexity_decBit_le entry k
  calc complexity interpretation (stepOn entry k)
      ≤ complexity interpretation (fun z : BitString (w + b) =>
          Fin.append (z ∘ Fin.natAdd w) (single (decBit entry k) z)) :=
        complexity_wiring_comp_le _ _
    _ ≤ 0 + complexity interpretation (single (decBit entry k)) :=
        (complexity_append_le _ _).trans_eq (by rw [complexity_wiring])
    _ ≤ rowCost (complexity interpretation entry) w := by
        unfold rowCost
        omega

private lemma complexity_constFalse_le (w b : ℕ) :
    complexity interpretation (fun (_ : BitString w) (_ : Fin b) => false) ≤ 2 := by
  have h := complexity_substitute_le_two (fun _ : Fin b => (Sum.inr false : Fin w ⊕ Bool))
  have heq : substitute (fun _ : Fin b => (Sum.inr false : Fin w ⊕ Bool)) =
      fun (_ : BitString w) _ => false := by
    funext x i
    exact substitute_inr rfl
  rwa [heq] at h

private lemma complexity_searchGo_le {b w : ℕ} (entry : BitString b → BitString w) (k : ℕ)
    (idxF : BitString w → BitString b) :
    complexity interpretation (fun x => searchGo entry k (idxF x) x) ≤
      complexity interpretation idxF + k * rowCost (complexity interpretation entry) w := by
  induction k generalizing idxF with
  | zero => simp [searchGo]
  | succ k ih =>
    rw [Nat.succ_mul]
    by_cases hk : k < b
    · have hcomp : complexity interpretation (fun y => stepBit entry ⟨k, hk⟩ (idxF y) y) ≤
          complexity interpretation idxF + complexity interpretation (stepOn entry ⟨k, hk⟩) := by
        convert complexity_comp_append_le (I := interpretation) idxF (stepOn entry ⟨k, hk⟩)
          using 2
        funext y
        simp [stepOn_stepBit]
      have hs := complexity_stepOn_le entry ⟨k, hk⟩
      simp only [searchGo, hk, dite_true]
      calc _ ≤ _ := ih fun y => stepBit entry ⟨k, hk⟩ (idxF y) y
        _ ≤ _ := Nat.add_le_add_right hcomp _
        _ ≤ _ := by omega
    · simp only [searchGo, hk, dite_false]
      exact (ih idxF).trans (by omega)

/-- Membership in a table of length `2 ^ b` and width `w` costs `(b + 2)` times one row plus a
linear comparison. The index circuit is shared across the `b` steps. -/
theorem complexity_sortedMem_le {b w : ℕ} (entry : BitString b → BitString w) :
    complexity interpretation (single (sortedMem entry)) ≤
      (b + 2) * rowCost (complexity interpretation entry) w := by
  set R := rowCost (complexity interpretation entry) w
  have hR : R = complexity interpretation entry + 10 * w + 8 := rfl
  have hin : complexity interpretation (fun z : BitString (w + b) =>
      Fin.append (entry (z ∘ Fin.natAdd w)) (z ∘ Fin.castAdd b)) ≤
      complexity interpretation entry :=
    ((complexity_append_le _ fun z : BitString (w + b) => z ∘ Fin.castAdd b).trans_eq
      (by rw [complexity_wiring, add_zero])).trans (complexity_comp_wiring_le _ _)
  have hc := complexity_constFalse_le w b
  calc complexity interpretation (single (sortedMem entry))
      ≤ complexity interpretation (fun x => search entry x) +
          complexity interpretation ((single fun xy : BitString (w + w) =>
            decide (BitString.fstBits xy = BitString.sndBits xy)) ∘
            fun z : BitString (w + b) =>
              Fin.append (entry (z ∘ Fin.natAdd w)) (z ∘ Fin.castAdd b)) := by
        convert complexity_comp_append_le (I := interpretation) (fun x => search entry x) _
          using 2
        funext x i
        simp [sortedMem, single, Function.comp_def, eq_comm]
    _ ≤ (complexity interpretation (fun (_ : BitString w) (_ : Fin b) => false) + b * R) +
          (complexity interpretation entry + (6 * w + 1)) :=
        Nat.add_le_add (complexity_searchGo_le entry b fun _ _ => false)
          ((complexity_comp_le _ _).trans (Nat.add_le_add hin (complexity_eqBits_le w)))
    _ ≤ (b + 2) * R := by
        rw [Nat.add_mul]
        omega

end Cslib.Circuits.Boolean
