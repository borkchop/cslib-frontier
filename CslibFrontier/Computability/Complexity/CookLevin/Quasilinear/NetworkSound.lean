/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Network
import Mathlib.Data.List.GetD

/-!
# Soundness of a sorting network

For any `NetSpec`, an assignment satisfying the switch gates and the sorted gadgets permutes the
input rows into an order in which the keys increase and each row reads what the previous row at the
same position left (`NetSpec.sound`). The statement is about the input rows only, so a tape-specific
argument can use it without looking at the arrays.

## Main definitions

* `NetSpec.SortedAt`: the statement of the sorted check at row `u` of a family of rows.

## Main statements

* `NetSpec.sortedAt_of_gates`: the sorted gadget and its assertions give `SortedAt` on the
  output rows.
* `NetSpec.exists_perm`: the switch gates permute the input rows.
* `NetSpec.sound`: the input rows, in some order, satisfy `SortedAt` everywhere.
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.BitonicSort

namespace NetSpec

variable (ν : NetSpec)

/-- The fields of a payload fit in its width. -/
def Fits : Prop :=
  ν.keyW ≤ ν.width ∧ ν.posOff + ν.posW ≤ ν.width ∧ ν.rd + 2 ≤ ν.width ∧ ν.lf + 2 ≤ ν.width

/-- Rows `u - 1` and `u` of `ρ` have the same position. -/
def SamePos (ρ : ℕ → ℕ → Bool) (u : ℕ) : Prop :=
  ∀ i < ν.posW, ρ (u - 1) (ν.posOff + i) = ρ u (ν.posOff + i)

/-- The sorted check at row `u` of the rows `ρ`: the first row reads blank; a later row has a
larger key than the row before it, reads what that row left when their positions agree, and reads
blank otherwise. -/
def SortedAt (ρ : ℕ → ℕ → Bool) (u : ℕ) : Prop :=
  if u = 0 then ρ 0 ν.rd = false ∧ ρ 0 (ν.rd + 1) = false
  else
    bitsVal (ρ (u - 1)) ν.keyW < bitsVal (ρ u) ν.keyW ∧
      (ν.SamePos ρ u → ρ u ν.rd = ρ (u - 1) ν.lf ∧ ρ u (ν.rd + 1) = ρ (u - 1) (ν.lf + 1)) ∧
      (ρ u ν.rd = true → ν.SamePos ρ u) ∧ (ρ u (ν.rd + 1) = true → ν.SamePos ρ u)

/-- The output rows of an assignment. -/
def outRows (σ : ℕ → Bool) : ℕ → ℕ → Bool := fun u b => σ (ν.arrAt ν.L u b)

/-- The input rows of an assignment, in the order `π`. -/
def rowsOf (σ : ℕ → Bool) (π : Equiv.Perm (Fin ν.N)) : ℕ → ℕ → Bool :=
  fun u b => if h : u < ν.N then σ (ν.row (π ⟨u, h⟩) b) else false

theorem length_keyPairs (u : ℕ) : (ν.keyPairs u).length = ν.keyW := by simp [keyPairs]

theorem length_samePairs (u : ℕ) : (ν.samePairs u).length = ν.posW := by simp [samePairs]

theorem bitsVal_keyPairs_fst (σ : ℕ → Bool) (u : ℕ) :
    bitsVal (fun i => σ ((ν.keyPairs u).getD i (0, 0)).1) (ν.keyPairs u).length =
      bitsVal (ν.outRows σ (u - 1)) ν.keyW := by
  rw [length_keyPairs]
  exact bitsVal_congr fun i hi => by simp [keyPairs, outRows, List.getD_eq_getElem?_getD, hi]

theorem bitsVal_keyPairs_snd (σ : ℕ → Bool) (u : ℕ) :
    bitsVal (fun i => σ ((ν.keyPairs u).getD i (0, 0)).2) (ν.keyPairs u).length =
      bitsVal (ν.outRows σ u) ν.keyW := by
  rw [length_keyPairs]
  exact bitsVal_congr fun i hi => by simp [keyPairs, outRows, List.getD_eq_getElem?_getD, hi]

theorem forall_samePairs_iff (σ : ℕ → Bool) (u : ℕ) :
    (∀ p ∈ ν.samePairs u, σ p.1 = σ p.2) ↔ ν.SamePos (ν.outRows σ) u := by
  simp [samePairs, SamePos, outRows]

/-- **The sorted gadget of row `u` states `SortedAt` on the output rows.** -/
theorem sortedAt_of_gates {σ : ℕ → Bool} {β ff tt u : ℕ} (hff : σ ff = false)
    (htt : σ tt = true) (hd : ∀ g ∈ ν.sortedDefs β ff tt u, g.Holds σ)
    (hc : ∀ g ∈ ν.sortedCons β ff tt u, g.Holds σ) : ν.SortedAt (ν.outRows σ) u := by
  unfold sortedDefs at hd
  unfold sortedCons at hc
  unfold SortedAt
  split_ifs at hd hc ⊢ with hu
  · have h0 := hd _ (List.mem_cons_self ..)
    have h1 := hd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [Gate.holds_not] at h0 h1
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      Gate.holds_assert, h0, h1, Bool.not_eq_true'] at hc
    subst hu
    exact hc
  · have hlt := ltGadget_out σ
      (fun g hg => hd g (List.mem_append_left _ (List.mem_append_left _ hg))) hff
    have heq := eqGadget_out σ
      (fun g hg => hd g (List.mem_append_left _ (List.mem_append_right _ hg))) htt
    have hx0 := hd _ (List.mem_append_right _ (List.mem_cons_self ..))
    have hx1 := hd _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rw [Gate.holds_xnor] at hx0 hx1
    rw [bitsVal_keyPairs_fst, bitsVal_keyPairs_snd, length_keyPairs] at hlt
    rw [length_samePairs] at heq
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      Gate.holds_assert, Gate.holds_imp, hlt, heq, hx0, hx1, decide_eq_true_iff,
      beq_iff_eq, forall_samePairs_iff] at hc
    exact ⟨hc.1, fun h => ⟨hc.2.1 h, hc.2.2.1 h⟩, hc.2.2.2.1, hc.2.2.2.2⟩

/-- `SortedAt` at row `u` depends only on the payload bits of rows up to `u`. -/
theorem sortedAt_congr (hfit : ν.Fits) {ρ ρ' : ℕ → ℕ → Bool} {u : ℕ}
    (h : ∀ v ≤ u, ∀ b < ν.width, ρ v b = ρ' v b) (hρ : ν.SortedAt ρ u) : ν.SortedAt ρ' u := by
  obtain ⟨hk, hp, hr, hl⟩ := hfit
  have hs : ν.SamePos ρ u ↔ ν.SamePos ρ' u :=
    forall₂_congr fun i hi => by
      rw [h (u - 1) (by omega) _ (by omega), h u le_rfl _ (by omega)]
  unfold SortedAt at hρ ⊢
  split_ifs at hρ ⊢ with hu
  · subst hu
    rwa [← h 0 le_rfl _ (by omega), ← h 0 le_rfl _ (by omega)]
  · rwa [← hs, ← bitsVal_congr fun b hb => h (u - 1) (by omega) b (by omega),
      ← bitsVal_congr fun b hb => h u le_rfl b (by omega), ← h u le_rfl _ (by omega),
      ← h u le_rfl _ (by omega), ← h (u - 1) (by omega) _ (by omega),
      ← h (u - 1) (by omega) _ (by omega)]

/-! ### The switches permute the rows -/

/-- The exponent of every layer is below `bits`. -/
theorem expo_lt {ℓ : ℕ} (hℓ : ℓ < ν.L) : ν.expo ℓ < ν.bits := by
  unfold expo
  rw [List.getD_eq_getElem _ _ hℓ]
  have := mem_schedule (List.getElem_mem hℓ)
  omega

/-- The payload of row `w` after `ℓ` layers. -/
def pay (σ : ℕ → Bool) (ℓ w : ℕ) : ℕ → Bool :=
  fun b => if b < ν.width then σ (ν.arrAt ℓ w b) else false

theorem pay_succ {σ : ℕ → Bool} {ℓ w : ℕ}
    (hsw : ∀ b < ν.width, (ν.switchGate ℓ w b).Holds σ) :
    ν.pay σ (ℓ + 1) w = swapLayer (ν.expo ℓ) (fun w' => σ (ν.flag ℓ w')) (ν.pay σ ℓ) w := by
  funext b
  unfold pay swapLayer swapSource
  by_cases hb : b < ν.width
  · have := hsw b hb
    rw [switchGate, Gate.holds_mux] at this
    rw [ite_eq_left hb, this]
    cases hf : σ (ν.flag ℓ (low (ν.expo ℓ) w)) <;> simp [hf, hb]
  · simp [hb]

theorem pay_stage {σ : ℕ → Bool}
    (hsw : ∀ ℓ < ν.L, ∀ w < ν.N, ∀ b < ν.width, (ν.switchGate ℓ w b).Holds σ) :
    ∀ ℓ ≤ ν.L, ∀ w < ν.N, ν.pay σ ℓ w =
      stage (schedule ν.bits) (fun ℓ w' => σ (ν.flag ℓ w')) (ν.pay σ 0) ℓ w := by
  intro ℓ hℓ
  induction ℓ with
  | zero => intro w _; rfl
  | succ ℓ ih =>
    intro w hw
    have he := ν.expo_lt (ℓ := ℓ) (by omega)
    rw [ν.pay_succ (hsw ℓ (by omega) w hw), stage]
    unfold swapLayer
    have hpw := partner_lt he (show w < 2 ^ ν.bits from hw)
    have hs : swapSource (ν.expo ℓ) (fun w' => σ (ν.flag ℓ w')) w < ν.N := by
      unfold swapSource
      split_ifs
      exacts [hpw, hw]
    rw [ih (by omega) _ hs]
    rfl

/-- **The switch gates permute the input rows.** -/
theorem exists_perm {σ : ℕ → Bool}
    (hsw : ∀ ℓ < ν.L, ∀ w < ν.N, ∀ b < ν.width, (ν.switchGate ℓ w b).Holds σ) :
    ∃ π : Equiv.Perm (Fin ν.N), ∀ (w : Fin ν.N), ∀ b < ν.width,
      ν.outRows σ w b = σ (ν.row (π w) b) := by
  have hsch : ∀ p ∈ schedule ν.bits, p.2 < ν.bits := fun p hp => by
    have := mem_schedule hp
    omega
  obtain ⟨π, hπ⟩ := exists_perm_stage hsch (fun ℓ w' => σ (ν.flag ℓ w')) (ν.pay σ 0) ν.L le_rfl
  refine ⟨π, fun w b hb => ?_⟩
  have := congrFun ((ν.pay_stage hsw ν.L le_rfl w w.isLt).trans (hπ w)) b
  simp only [pay, ite_eq_left hb, arrAt] at this
  exact this

/-- **Soundness of a sorting network.** If the switch gates hold and the sorted check holds on the
output rows, then the input rows, in some order `π`, satisfy the sorted check everywhere. -/
theorem sound (hfit : ν.Fits) {σ : ℕ → Bool}
    (hsw : ∀ ℓ < ν.L, ∀ w < ν.N, ∀ b < ν.width, (ν.switchGate ℓ w b).Holds σ)
    (hsorted : ∀ u < ν.N, ν.SortedAt (ν.outRows σ) u) :
    ∃ π : Equiv.Perm (Fin ν.N), ∀ u < ν.N, ν.SortedAt (ν.rowsOf σ π) u := by
  obtain ⟨π, hπ⟩ := ν.exists_perm hsw
  refine ⟨π, fun u hu => ν.sortedAt_congr hfit (fun v hv b hb => ?_) (hsorted u hu)⟩
  have hvN : v < ν.N := by omega
  rw [hπ ⟨v, hvN⟩ b hb]
  simp [rowsOf, hvN]

end NetSpec

end Cslib.Complexity.CookLevin.Quasilinear
