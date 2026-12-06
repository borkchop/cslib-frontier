/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.NetworkSound

/-!
# Carrying a value along sorted rows

A read-only tape is checked by one sorting network. Its rows are of two kinds: *source* rows, which
leave the value of their cell (for the input pseudo-tape, the input records, leaving `x[z]`), and
*passive* rows, which leave what they read (the step records). If the rows satisfy the sorted check
everywhere, and the first row at each position is a source or its cell holds blank, then every
row leaves the value of its cell and every passive row reads it (`NetSpec.carry`).

This is the consistency argument for the input pseudo-tape, stated for any rows. Nothing here
depends on how the rows are laid out in variables.

## Main definitions

* `NetSpec.posOf`, `NetSpec.rdOf`, `NetSpec.lfOf`: the position, symbol read and symbol left of a
  row.

## Main statements

* `NetSpec.carry`.
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.Quasilinear

namespace NetSpec

variable (ν : NetSpec)

/-- The position of row `u`. -/
def posOf (ρ : ℕ → ℕ → Bool) (u : ℕ) : ℕ := bitsVal (fun i => ρ u (ν.posOff + i)) ν.posW

/-- The two bits of the symbol read by row `u`. -/
def rdOf (ρ : ℕ → ℕ → Bool) (u : ℕ) : Bool × Bool := (ρ u ν.rd, ρ u (ν.rd + 1))

/-- The two bits of the symbol left by row `u`. -/
def lfOf (ρ : ℕ → ℕ → Bool) (u : ℕ) : Bool × Bool := (ρ u ν.lf, ρ u (ν.lf + 1))

variable {ν}

theorem samePos_iff {ρ : ℕ → ℕ → Bool} {u : ℕ} :
    ν.SamePos ρ u ↔ ν.posOf ρ (u - 1) = ν.posOf ρ u :=
  ⟨fun h => bitsVal_congr h, fun h => bitsVal_injective h⟩

/-- At a row whose position differs from the previous row's, the sorted check reads blank. -/
theorem rdOf_of_not_samePos {ρ : ℕ → ℕ → Bool} {u : ℕ} (hs : ν.SortedAt ρ u)
    (hp : u = 0 ∨ ¬ ν.SamePos ρ u) : ν.rdOf ρ u = (false, false) := by
  unfold SortedAt at hs
  split_ifs at hs with hu
  · subst hu
    simp [rdOf, hs.1, hs.2]
  · have hp' : ¬ ν.SamePos ρ u := hp.resolve_left hu
    have h0 : ρ u ν.rd = false := by
      by_contra h
      exact hp' (hs.2.2.1 (by simpa using h))
    have h1 : ρ u (ν.rd + 1) = false := by
      by_contra h
      exact hp' (hs.2.2.2 (by simpa using h))
    simp [rdOf, h0, h1]

/-- **Carrying values along sorted rows.** Source rows leave the value of their cell, passive rows
leave what they read, and the first row at each position is a source or its cell holds blank.
Then every row leaves the value of its cell, and every passive row reads it. -/
theorem carry {ρ : ℕ → ℕ → Bool} (src : ℕ → Prop) (val : ℕ → Bool × Bool)
    (hs : ∀ u < ν.N, ν.SortedAt ρ u)
    (hsrc : ∀ u < ν.N, src u → ν.lfOf ρ u = val (ν.posOf ρ u))
    (hpass : ∀ u < ν.N, ¬ src u → ν.lfOf ρ u = ν.rdOf ρ u)
    (hfirst : ∀ u < ν.N, (u = 0 ∨ ν.posOf ρ (u - 1) ≠ ν.posOf ρ u) → ¬ src u →
      val (ν.posOf ρ u) = (false, false)) :
    ∀ u < ν.N, ν.lfOf ρ u = val (ν.posOf ρ u) ∧ (¬ src u → ν.rdOf ρ u = val (ν.posOf ρ u)) := by
  intro u
  induction u with
  | zero =>
    intro hu
    by_cases h : src 0
    · exact ⟨hsrc 0 hu h, fun h' => absurd h h'⟩
    · have hrd : ν.rdOf ρ 0 = val (ν.posOf ρ 0) := by
        rw [rdOf_of_not_samePos (hs 0 hu) (Or.inl rfl), hfirst 0 hu (Or.inl rfl) h]
      exact ⟨(hpass 0 hu h).trans hrd, fun _ => hrd⟩
  | succ u ih =>
    intro hu
    by_cases h : src (u + 1)
    · exact ⟨hsrc _ hu h, fun h' => absurd h h'⟩
    have hrd : ν.rdOf ρ (u + 1) = val (ν.posOf ρ (u + 1)) := by
      by_cases hp : ν.posOf ρ u = ν.posOf ρ (u + 1)
      · have hsa := hs (u + 1) hu
        unfold SortedAt at hsa
        rw [ite_eq_right (by omega)] at hsa
        have hsame : ν.SamePos ρ (u + 1) := samePos_iff.2 (by simpa using hp)
        obtain ⟨e0, e1⟩ := hsa.2.1 hsame
        have hl := (ih (by omega)).1
        simp only [Nat.add_sub_cancel] at e0 e1
        rw [← hp, ← hl]
        simp [rdOf, lfOf, e0, e1]
      · rw [rdOf_of_not_samePos (hs _ hu)
          (Or.inr fun hsame => hp (by simpa using samePos_iff.1 hsame)),
          hfirst _ hu (Or.inr (by simpa using hp)) h]
    exact ⟨(hpass _ hu h).trans hrd, fun _ => hrd⟩

end NetSpec

end Cslib.Complexity.CookLevin.Quasilinear
