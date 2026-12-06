/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.NetworkSound

/-!
# Completeness of a sorting network

For any `NetSpec` and any values `A` of its input rows, Batcher's comparator network on the keys
of `A` gives values of the arrays (`NetSpec.netArr`) and flags (`NetSpec.netFlag`). An assignment
taking these values satisfies every switch gate, and its output rows are the input rows in an
order in which the keys increase, strictly when the keys of `A` are distinct
(`NetSpec.complete`). Conversely to `NetSpec.sortedAt_of_gates`, the sorted check on the output
rows makes the assertions of the sorted gadget hold (`NetSpec.sortedCons_of_sortedAt`).

## Main definitions

* `NetSpec.keyOf`, `NetSpec.netArr`, `NetSpec.netFlag`.

## Main statements

* `NetSpec.complete`.
* `NetSpec.sortedCons_of_sortedAt`.
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.BitonicSort

namespace NetSpec

variable (ν : NetSpec)

/-- The sorting key of a payload. -/
def keyOf (p : ℕ → Bool) : ℕ := bitsVal p ν.keyW

/-- The arrays of the comparator network on input rows `A`, after `ℓ` layers. -/
noncomputable def netArr (A : ℕ → ℕ → Bool) (ℓ : ℕ) : ℕ → ℕ → Bool :=
  cmpRun ν.keyOf (dirFn ν.bits true) ((schedule ν.bits).take ℓ) A

/-- The flags of the comparator network on input rows `A`. -/
noncomputable def netFlag (A : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  cmpFlags ν.keyOf (dirFn ν.bits true) (schedule ν.bits) A

variable {ν}

section Complete

variable {A : ℕ → ℕ → Bool} {σ : ℕ → Bool}
  (hrow : ∀ w < ν.N, ∀ b < ν.width, σ (ν.row w b) = A w b)
  (harr : ∀ ℓ < ν.L, ∀ w < ν.N, ∀ b < ν.width, σ (ν.arr ℓ w b) = ν.netArr A (ℓ + 1) w b)
  (hflag : ∀ ℓ < ν.L, ∀ w < ν.N, σ (ν.flag ℓ w) = ν.netFlag A ℓ w)
include hrow harr

theorem σ_arrAt {ℓ w b : ℕ} (hℓ : ℓ ≤ ν.L) (hw : w < ν.N) (hb : b < ν.width) :
    σ (ν.arrAt ℓ w b) = ν.netArr A ℓ w b := by
  unfold arrAt
  split_ifs with h0
  · subst h0
    exact hrow w hw b hb
  · rw [harr _ (by omega) w hw b hb, Nat.sub_add_cancel (by omega)]

include hflag in
/-- **The switch gates hold.** -/
theorem switchGate_holds {ℓ w b : ℕ} (hℓ : ℓ < ν.L) (hw : w < ν.N) (hb : b < ν.width) :
    (ν.switchGate ℓ w b).Holds σ := by
  have he := ν.expo_lt hℓ
  rw [switchGate, Gate.holds_mux, σ_arrAt hrow harr (by omega) hw hb,
    σ_arrAt hrow harr hℓ.le (partner_lt he hw) hb, σ_arrAt hrow harr hℓ.le hw hb,
    hflag ℓ hℓ _ (lt_of_le_of_lt (low_le _ _) hw)]
  unfold netArr netFlag
  rw [cmpRun_take_succ _ _ _ hℓ]
  unfold swapLayer swapSource
  simp only [expo]
  generalize cmpFlags ν.keyOf (dirFn ν.bits true) (schedule ν.bits) A ℓ _ = c
  cases c <;> rfl

omit hrow harr in
/-- The output rows are the input rows in some order, with keys in increasing order. -/
theorem exists_perm_netArr :
    ∃ π : Equiv.Perm (Fin ν.N), (∀ w : Fin ν.N, ν.netArr A ν.L w = A (π w)) ∧
      ∀ u (hu : u < ν.N), 0 < u → ν.keyOf (A (π ⟨u - 1, by omega⟩)) ≤ ν.keyOf (A (π ⟨u, hu⟩)) := by
  have hsch : ∀ p ∈ schedule ν.bits, p.2 < ν.bits := fun p hp => by
    have := mem_schedule hp
    omega
  obtain ⟨π, hπ⟩ := exists_perm_stage hsch
    (cmpFlags ν.keyOf (dirFn ν.bits true) (schedule ν.bits) A) A ν.L le_rfl
  have hfinal : ∀ w : Fin ν.N, ν.netArr A ν.L w = A (π w) := fun w => by
    rw [← hπ w, stage_cmpFlags _ _ _ _ ν.L le_rfl]
    rfl
  refine ⟨π, hfinal, fun u hu h0 => ?_⟩
  have hmono := monotone_cmpRun_schedule ν.keyOf ν.bits A
  have hτ : arity ν.bits = ν.N := arity_eq_two_pow _
  have hle := hmono (show (⟨u - 1, by rw [hτ]; omega⟩ : Fin (arity ν.bits)) ≤
    ⟨u, by rw [hτ]; omega⟩ from Fin.mk_le_mk.2 (by omega))
  simp only [Function.comp_apply] at hle
  have hcmp : cmpRun ν.keyOf (dirFn ν.bits true) (schedule ν.bits) A = ν.netArr A ν.L := by
    unfold netArr L
    rw [List.take_length]
  rw [hcmp, hfinal ⟨u - 1, by omega⟩, hfinal ⟨u, hu⟩] at hle
  exact hle

include hflag in
/-- **Completeness of a sorting network.** An assignment holding the comparator network on input
rows `A` satisfies every switch gate, and its output rows are the input rows in some order `π`,
with strictly increasing keys when the keys of `A` are distinct. -/
theorem complete (hfit : ν.Fits)
    (hdist : ∀ s < ν.N, ∀ t < ν.N, ν.keyOf (A s) = ν.keyOf (A t) → s = t) :
    (∀ ℓ < ν.L, ∀ w < ν.N, ∀ b < ν.width, (ν.switchGate ℓ w b).Holds σ) ∧
      ∃ π : Equiv.Perm (Fin ν.N), (∀ (w : Fin ν.N), ∀ b < ν.width,
        ν.outRows σ w b = A (π w) b) ∧
        ∀ u < ν.N, 0 < u → ν.keyOf (ν.outRows σ (u - 1)) < ν.keyOf (ν.outRows σ u) := by
  refine ⟨fun ℓ hℓ w hw b hb => switchGate_holds hrow harr hflag hℓ hw hb, ?_⟩
  obtain ⟨π, hfinal, hkey⟩ := exists_perm_netArr (ν := ν) (A := A)
  have hout : ∀ (w : Fin ν.N), ∀ b < ν.width, ν.outRows σ w b = A (π w) b := fun w b hb => by
    rw [outRows, σ_arrAt hrow harr le_rfl w.isLt hb, hfinal w]
  have hkeyOut : ∀ (w : Fin ν.N), ν.keyOf (ν.outRows σ w) = ν.keyOf (A (π w)) := fun w =>
    bitsVal_congr fun b hb => hout w b (by have := hfit.1; omega)
  refine ⟨π, hout, fun u hu h0 => ?_⟩
  have e1 := hkeyOut ⟨u - 1, by omega⟩
  have e2 := hkeyOut ⟨u, hu⟩
  simp only at e1 e2
  rw [e1, e2]
  refine lt_of_le_of_ne (hkey u hu h0) fun heq => ?_
  have := Fin.ext_iff.1 (π.injective (Fin.ext (hdist _ (π _).isLt _ (π _).isLt heq)))
  simp only at this
  omega

end Complete

/-- **The sorted check on the output rows makes the assertions of the sorted gadget hold**, once
its defining gates hold. -/
theorem sortedCons_of_sortedAt {σ : ℕ → Bool} {β ff tt u : ℕ} (hff : σ ff = false)
    (htt : σ tt = true) (hd : ∀ g ∈ ν.sortedDefs β ff tt u, g.Holds σ)
    (hs : ν.SortedAt (ν.outRows σ) u) : ∀ g ∈ ν.sortedCons β ff tt u, g.Holds σ := by
  unfold sortedDefs at hd
  unfold sortedCons
  unfold SortedAt at hs
  split_ifs at hd hs ⊢ with hu
  · subst hu
    have h0 := hd _ (List.mem_cons_self ..)
    have h1 := hd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [Gate.holds_not] at h0 h1
    simp only [outRows] at hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      Gate.holds_assert, h0, h1, hs.1, hs.2, Bool.not_false, and_self]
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
      beq_iff_eq, forall_samePairs_iff]
    exact ⟨hs.1, fun h => (hs.2.1 h).1, fun h => (hs.2.1 h).2, hs.2.2.1, hs.2.2.2⟩

end NetSpec

end Cslib.Complexity.CookLevin.Quasilinear
