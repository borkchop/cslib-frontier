/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.NetworkSound
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Defining

/-!
# The structure of the gates of a sorting network

For any `NetSpec` whose output variables lie below `β`, the sorted gadget defines its fresh
variables in order from `β` (`NetSpec.defining_sortedDefs`), has at most
`5 * keyW + 2 * posW + 2` gates (`NetSpec.length_sortedDefs_le`), and its assertions mention only
variables below the end of the gadget (`NetSpec.vars_sortedCons_lt`).
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

namespace NetSpec

variable (ν : NetSpec)

/-- The sorted gadget of a row has at most `5 * keyW + 2 * posW + 2` gates. -/
theorem length_sortedDefs_le (β ff tt u : ℕ) :
    (ν.sortedDefs β ff tt u).length ≤ 5 * ν.keyW + 2 * ν.posW + 2 := by
  unfold sortedDefs
  split_ifs
  · simp
  · simp only [List.length_append, length_ltGadget, length_eqGadget, keyPairs, samePairs,
      List.length_map, List.length_range, List.length_cons, List.length_nil]
    omega

variable {ν} {β ff tt u : ℕ} (hfit : ν.Fits) (hu : u < ν.N) (hff : ff < β) (htt : tt < β)
  (hout : ∀ w < ν.N, ∀ b < ν.width, ν.arrAt ν.L w b < β)
include hfit hu hout

include hff htt in
/-- **The sorted gadget defines its fresh variables in order.** -/
theorem defining_sortedDefs : Defining β (ν.sortedDefs β ff tt u) := by
  obtain ⟨hk, hp, hr, hl⟩ := hfit
  unfold sortedDefs
  split_ifs with h0
  · subst h0
    have a1 := hout 0 hu ν.rd (by omega)
    have a2 := hout 0 hu (ν.rd + 1) (by omega)
    simp only [defining_cons_iff, defining_nil, Gate.Op.IsDefining, ne_eq, reduceCtorEq,
      not_false_eq_true, and_true, true_and]
    omega
  · have hkp : ∀ p ∈ ν.keyPairs u, p.1 < β ∧ p.2 < β := by
      intro p hp'
      simp only [keyPairs, List.mem_map, List.mem_range] at hp'
      obtain ⟨b, hb, rfl⟩ := hp'
      exact ⟨hout _ (by omega) _ (by omega), hout _ hu _ (by omega)⟩
    have hsp : ∀ p ∈ ν.samePairs u, p.1 < β ∧ p.2 < β := by
      intro p hp'
      simp only [samePairs, List.mem_map, List.mem_range] at hp'
      obtain ⟨b, hb, rfl⟩ := hp'
      exact ⟨hout _ (by omega) _ (by omega), hout _ hu _ (by omega)⟩
    have a1 := hout u hu ν.rd (by omega)
    have a2 := hout u hu (ν.rd + 1) (by omega)
    have a3 := hout (u - 1) (by omega) ν.lf (by omega)
    have a4 := hout (u - 1) (by omega) (ν.lf + 1) (by omega)
    have e1 : (ltGadget β ff (ν.keyPairs u)).length = 5 * ν.keyW := by simp [keyPairs]
    have e2 : (eqGadget (β + 5 * ν.keyW) tt (ν.samePairs u)).length = 2 * ν.posW := by
      simp [samePairs]
    refine defining_append (defining_append (defining_ltGadget hkp hff) ?_) ?_
    · rw [e1]
      exact defining_eqGadget (fun p hp' => by have := hsp p hp'; omega) (by omega)
    · rw [List.length_append, e1, e2]
      simp only [defining_cons_iff, defining_nil, Gate.Op.IsDefining, ne_eq, reduceCtorEq,
        not_false_eq_true, and_true, true_and]
      omega

/-- **The assertions of the sorted gadget mention only variables below the end of the gadget.** -/
theorem vars_sortedCons_lt {E : ℕ} (hE : β + 5 * ν.keyW + 2 * ν.posW + 2 ≤ E) (hff : ff < E)
    (htt : tt < E) (h8 : 1 ≤ E) {g : Gate} (hg : g ∈ ν.sortedCons β ff tt u) :
    g.out < E ∧ g.a < E ∧ g.b < E ∧ g.c < E := by
  obtain ⟨hk, hp, hr, hl⟩ := hfit
  unfold sortedCons at hg
  split_ifs at hg with h0
  · revert g
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros <;> omega
  · have a1 := hout u hu ν.rd (by omega)
    have a2 := hout u hu (ν.rd + 1) (by omega)
    revert g
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros <;> (try simp only [ltOut, eqOut]) <;> (try split_ifs) <;> omega

end NetSpec

end Cslib.Complexity.CookLevin.Quasilinear
