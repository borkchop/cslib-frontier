/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.RecordRun
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tape contents from records sorted by position

List the times `t < N` of a run in the order of the keys `t + M * p t`, where `p t` is a number
standing for the position of a work head at time `t` and `N ≤ M`. In this order the visits of each
cell are consecutive and in time order, so the latest earlier visit of the cell visited at time `t`
is the time just before `t` in the sorted order, when it visits the same cell, and there is none
otherwise (`Cslib.Complexity.CookLevin.Quasilinear.StepRecord.tapeAt_of_sorted`). A formula can
therefore check every symbol read against a single neighbour once it has sorted the records.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.StepRecord.tapeAt_of_sorted`: the contents of the cell
  read at time `t`, from the sorted order.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

namespace StepRecord

variable {k : ℕ} {State : Type}

/-- Keys `a + M * p < b + M * q` with `a, b < M` order `p` and, on ties, `a`. -/
theorem lt_of_key_lt {M a b p q : ℕ} (_ha : a < M) (hb : b < M) (h : a + M * p < b + M * q) :
    p ≤ q ∧ (p = q → a < b) := by
  refine ⟨?_, fun hpq => by subst hpq; omega⟩
  by_contra hqp
  have h1 : M * (q + 1) ≤ M * p := Nat.mul_le_mul_left M (by omega)
  rw [Nat.mul_succ] at h1
  omega

/-- Keys that increase between consecutive positions of a permutation increase along it. -/
private theorem strictMono_key {N : ℕ} (π : Equiv.Perm (Fin N)) (key : ℕ → ℕ)
    (hkey : ∀ u (hu : u < N), 0 < u → key (π ⟨u - 1, by omega⟩) < key (π ⟨u, hu⟩)) :
    StrictMono fun u : Fin N => key (π u) := by
  cases N with
  | zero => exact fun a => a.elim0
  | succ n =>
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact hkey (i + 1) (by omega) (by omega)

/-- Along increasing keys `s + M * p s`, a time visiting the same cell before `t` is sorted
before `t`. -/
private theorem symm_lt_of_lt {N M : ℕ} (π : Equiv.Perm (Fin N)) (p : ℕ → ℕ)
    (hmono : StrictMono fun u : Fin N => (π u : ℕ) + M * p (π u)) {s t : Fin N}
    (hps : p s = p t) (hst : (s : ℕ) < t) : π.symm s < π.symm t := by
  by_contra hge
  rcases (not_lt.1 hge).lt_or_eq with hlt | heq
  · have := hmono hlt
    simp only [Equiv.apply_symm_apply] at this
    rw [hps] at this
    omega
  · rw [π.symm.injective heq] at hst
    omega

/-- A row sorted at or before position `v` has a smaller key than the row at `v`, or is it. -/
private theorem key_lt_or_eq {N M : ℕ} (π : Equiv.Perm (Fin N)) (p : ℕ → ℕ)
    (hmono : StrictMono fun u : Fin N => (π u : ℕ) + M * p (π u)) {s v : Fin N}
    (h : π.symm s ≤ v) : (s : ℕ) + M * p s < π v + M * p (π v) ∨ s = π v := by
  rcases h.lt_or_eq with hlt | heq
  · left
    have := hmono hlt
    simpa only [Equiv.apply_symm_apply] using this
  · right
    rw [← heq, Equiv.apply_symm_apply]

/-- **The contents of the cell read at time `t`, from the order of the keys `t + M * p t`, for any
initial contents.** The
latest earlier visit of the cell is the time just before `t` in the sorted order, when it visits
the same cell; otherwise no earlier time visits it, and the cell holds `init`. -/
theorem tapeFrom_of_sorted (R : ℕ → StepRecord k State) (j : Fin k) (init : ℤ → Option Bool)
    {N M : ℕ} (hNM : N ≤ M)
    (π : Equiv.Perm (Fin N)) (p : ℕ → ℕ)
    (hp : ∀ s < N, ∀ t < N, (R s).pos j = (R t).pos j ↔ p s = p t)
    (hkey : ∀ u (hu : u < N), 0 < u →
      (π ⟨u - 1, by omega⟩ : ℕ) + M * p (π ⟨u - 1, by omega⟩) < π ⟨u, hu⟩ + M * p (π ⟨u, hu⟩))
    (t : Fin N) :
    tapeFrom R j init t ((R t).pos j) =
      if h : 0 < (π.symm t : ℕ) ∧ p (π ⟨π.symm t - 1, by omega⟩) = p t then
        (R (π ⟨π.symm t - 1, by omega⟩)).cellAfter j
      else init ((R t).pos j) := by
  have hmono := strictMono_key π (fun s => s + M * p s) hkey
  set u : ℕ := (π.symm t : ℕ) with hu
  have huN : u < N := (π.symm t).isLt
  have hπu : π ⟨u, huN⟩ = t := by simp [hu]
  have hlt' : ∀ {a b : Fin N}, (a : ℕ) + M * p a < b + M * p b →
      p a ≤ p b ∧ (p a = p b → a < b) :=
    fun {a b} h => lt_of_key_lt (lt_of_lt_of_le a.isLt hNM) (lt_of_lt_of_le b.isLt hNM) h
  split_ifs with h
  · obtain ⟨h0, hpp⟩ := h
    set t' := π ⟨u - 1, by omega⟩ with ht'
    have hkt := hkey u huN h0
    rw [hπu] at hkt
    refine tapeFrom_eq_of_latest ((hlt' hkt).2 hpp) ((hp _ t'.isLt _ t.isLt).2 hpp)
      fun s hs1 hs2 hsame => ?_
    have hsN : s < N := by omega
    have hps : p s = p t := (hp _ hsN _ t.isLt).1 hsame
    have hv := symm_lt_of_lt π p hmono (s := ⟨s, hsN⟩) hps hs2
    rcases key_lt_or_eq π p hmono (s := ⟨s, hsN⟩) (v := ⟨u - 1, by omega⟩)
      (Fin.mk_le_mk.2 (by
        have := Fin.lt_def.1 hv; change (π.symm ⟨s, hsN⟩ : ℕ) ≤ u - 1; omega)) with hk | hk
    · rw [← ht', hps, ← hpp] at hk
      simp only at hk
      omega
    · have := congrArg Fin.val hk
      simp only [← ht'] at this
      omega
  · refine tapeFrom_eq_init fun s hs hsame => ?_
    have hsN : s < N := lt_trans hs t.isLt
    have hps : p s = p t := (hp _ hsN _ t.isLt).1 hsame
    have hv := symm_lt_of_lt π p hmono (s := ⟨s, hsN⟩) hps hs
    have h0 : 0 < u := by omega
    have hpp : p (π ⟨u - 1, by omega⟩) ≠ p t := fun e => h ⟨h0, e⟩
    set t'' := π ⟨u - 1, by omega⟩ with ht''
    have hkt := hkey u huN h0
    rw [hπu] at hkt
    have h1 : p s ≤ p t'' := by
      rcases key_lt_or_eq π p hmono (s := ⟨s, hsN⟩) (v := ⟨u - 1, by omega⟩)
        (Fin.mk_le_mk.2 (by
        have := Fin.lt_def.1 hv; change (π.symm ⟨s, hsN⟩ : ℕ) ≤ u - 1; omega)) with hk | hk
      · exact (hlt' (a := ⟨s, hsN⟩) hk).1
      · rw [← ht''] at hk
        rw [show s = (t'' : ℕ) from congrArg Fin.val hk]
    rw [hps] at h1
    exact hpp (le_antisymm (hlt' hkt).1 h1)

/-- **The contents of the cell read at time `t`, from the order of the keys `t + M * p t`.** The
latest earlier visit of the cell is the time just before `t` in the sorted order, when it visits
the same cell; otherwise no earlier time visits it. -/
theorem tapeAt_of_sorted (R : ℕ → StepRecord k State) (j : Fin k) {N M : ℕ} (hNM : N ≤ M)
    (π : Equiv.Perm (Fin N)) (p : ℕ → ℕ)
    (hp : ∀ s < N, ∀ t < N, (R s).pos j = (R t).pos j ↔ p s = p t)
    (hkey : ∀ u (hu : u < N), 0 < u →
      (π ⟨u - 1, by omega⟩ : ℕ) + M * p (π ⟨u - 1, by omega⟩) < π ⟨u, hu⟩ + M * p (π ⟨u, hu⟩))
    (t : Fin N) :
    tapeAt R j t ((R t).pos j) =
      if h : 0 < (π.symm t : ℕ) ∧ p (π ⟨π.symm t - 1, by omega⟩) = p t then
        (R (π ⟨π.symm t - 1, by omega⟩)).cellAfter j
      else none :=
  tapeFrom_of_sorted R j (fun _ => none) hNM π p hp hkey t

end StepRecord

end Cslib.Complexity.CookLevin.Quasilinear
