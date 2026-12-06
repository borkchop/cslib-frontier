/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Bounds

/-!
# The variables of the input network

The variables of the input network `Layout.inNet x` lie below the fresh variables
(`Layout.inRowVar_lt_AUX`, `Layout.vInArr_lt_AUX`, `Layout.vInFlag_lt_AUX`). Under an assignment
fixing the constants, its rows hold the rows `NetSpec.inRow` of the input pseudo-tape
(`Layout.σ_inRowVar`), with the positions and symbols read from the record bits of the input head
and of the symbol under it.

## Main statements

* `Layout.σ_inRowVar`.
* `Layout.inNet_fits`.
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.Quasilinear

namespace Layout

variable (Λ : Layout)

/-- The input-head position of record `t` under an assignment. -/
def inPosVal (σ : ℕ → Bool) (t : ℕ) : ℕ := bitsVal (fun i => σ (Λ.vRec t (Λ.offIn + i))) Λ.I

/-- The two bits of the symbol under the input head in record `t`, under an assignment. -/
def inSymVal (σ : ℕ → Bool) (t : ℕ) : Bool × Bool := (σ (Λ.vRec t Λ.S), σ (Λ.vRec t (Λ.S + 1)))

/-- The two bits of the input symbol at `z`. -/
def symPair (x : List Bool) (z : ℕ) : Bool × Bool :=
  (symBit (StepRecord.inSym x z) 0, symBit (StepRecord.inSym x z) 1)

theorem inNet_fits (x : List Bool) : (Λ.inNet x).Fits := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [inNet, NetSpec.inputSpec] <;> omega

theorem inNet_N (x : List Bool) : (Λ.inNet x).N = Λ.NI := rfl

theorem inNet_L (x : List Bool) : (Λ.inNet x).L = Λ.LI := rfl

theorem inNet_width (x : List Bool) : (Λ.inNet x).width = Λ.PI := rfl

/-- The input network has twice as many rows as there are records. -/
theorem NI_eq : Λ.NI = 2 * Λ.N := by
  change 2 ^ (Λ.τ + 1) = 2 * 2 ^ Λ.τ
  rw [pow_succ, Nat.mul_comm]

variable {Λ} {σ : ℕ → Bool} (htt : σ vTT = true) (hff : σ vFF = false)
include htt hff

theorem σ_constVar (bit : Bool) : σ (constVar bit) = bit := by
  unfold constVar
  cases bit <;> simp [htt, hff]

/-- **The rows of the input network hold the rows of the input pseudo-tape**, with the positions
and symbols of the records. -/
theorem σ_inRowVar (x : List Bool) {w b : ℕ} (hb : b < Λ.PI) :
    σ (Λ.inRowVar x w b) = NetSpec.inRow Λ.n Λ.N (Λ.inPosVal σ) (Λ.inSymVal σ) (symPair x)
      Λ.sbI Λ.I w b := by
  have hPI : Λ.PI = Λ.sbI + Λ.I + 4 := rfl
  unfold NetSpec.inRow NetSpec.inSlot NetSpec.inPos NetSpec.inRd NetSpec.inLf
  by_cases h1 : w < Λ.n + 2
  · simp only [inRowVar, h1, ↓reduceIte, σ_constVar htt hff]
    rfl
  by_cases h2 : w - (Λ.n + 2) < Λ.N
  swap
  · simp only [inRowVar, h1, h2, ↓reduceIte, σ_constVar htt hff]
  simp only [inRowVar, h1, h2, ↓reduceIte]
  rcases (by omega : b < Λ.sbI ∨ (Λ.sbI ≤ b ∧ b < Λ.sbI + Λ.I) ∨ b = Λ.sbI + Λ.I ∨
    b = Λ.sbI + Λ.I + 1 ∨ b = Λ.sbI + Λ.I + 2 ∨ b = Λ.sbI + Λ.I + 2 + 1) with
    hb' | ⟨hb1, hb2⟩ | rfl | rfl | rfl | rfl
  · rw [ite_eq_left hb', σ_constVar htt hff, NetSpec.encRow_slot hb']
  · obtain ⟨i, rfl⟩ : ∃ i, b = Λ.sbI + i := ⟨b - Λ.sbI, by omega⟩
    rw [ite_eq_right (by omega), ite_eq_left (by omega), NetSpec.encRow_pos (by omega),
      Nat.add_sub_cancel_left]
    exact (Nat.testBit_ofBits_lt (fun j : Fin Λ.I => σ (Λ.vRec (w - (Λ.n + 2)) (Λ.offIn + j)))
      i (by omega)).symm
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      NetSpec.encRow_rd0]
    simp [inSymVal]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      NetSpec.encRow_rd1]
    simp [inSymVal]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), NetSpec.encRow_lf0]
    simp [inSymVal]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), NetSpec.encRow_lf1]
    simp [inSymVal]

/-- **Soundness of the input network over the formula variables.** If the switch gates of the
input network hold and its output rows pass the sorted check, then every record reads the input
symbol under its head. -/
theorem inNet_reads (x : List Bool) (hnN : Λ.n + 2 ≤ Λ.N) (hI : Λ.n + 2 < 2 ^ Λ.I)
    (hpos : ∀ t < Λ.N, Λ.inPosVal σ t < Λ.n + 2)
    (hsw : ∀ ℓ < Λ.LI, ∀ w < Λ.NI, ∀ b < Λ.PI, ((Λ.inNet x).switchGate ℓ w b).Holds σ)
    (hsorted : ∀ u < Λ.NI, (Λ.inNet x).SortedAt ((Λ.inNet x).outRows σ) u) :
    ∀ t < Λ.N, Λ.inSymVal σ t = symPair x (Λ.inPosVal σ t) := by
  obtain ⟨π, hπ⟩ := (Λ.inNet x).sound (Λ.inNet_fits x) hsw hsorted
  have hNI := Λ.NI_eq
  have hrows : ∀ u < Λ.NI, NetSpec.SortedAt (NetSpec.inputSpec Λ.sbI Λ.I (Λ.inRowVar x)
      Λ.vInArr Λ.vInFlag) (NetSpec.inRows Λ.n Λ.N (Λ.inPosVal σ) (Λ.inSymVal σ) (symPair x)
        Λ.sbI Λ.I π) u := fun u hu =>
    (Λ.inNet x).sortedAt_congr (Λ.inNet_fits x) (fun v hv b hb => by
      have h1 : v < (Λ.inNet x).N := by change v < Λ.NI; omega
      have h2 : v < 2 ^ Λ.sbI := by change v < Λ.NI; omega
      simp only [NetSpec.rowsOf, NetSpec.inRows, h1, h2, dite_true]
      exact σ_inRowVar htt hff x hb) (hπ u hu)
  exact NetSpec.inRow_sound (by change _ ≤ Λ.NI; omega) hI hpos π hrows
    (by change _ ≤ Λ.NI; omega)

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
