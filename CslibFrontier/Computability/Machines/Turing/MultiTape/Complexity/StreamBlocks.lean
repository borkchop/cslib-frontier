/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Streaming blocks over a list of windows

`ComputableInO.streamBlocks`: for a callback `c : (P × ℕ) × W → List β` computable in polynomial
time and a block stride `B : P → ℕ` computable in polynomial time, the concatenation over the
windows `w₀, w₁, …, w_{n-1}` of `c ((p, lo + r · B p), w_r)` is computable within time
`|input| + (n + 1) · Y ^ D` and space `(n + 1) · Y ^ D`, where
`Y = |p| + log (lo + n · B p) + max_r |w_r| + 1`. The windows are read from the input in one pass,
and each block is written to the output once and never copied.

## Main results

* `Turing.MultiTapeTM.ComputableInO.streamBlocks`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib

variable {P W β : Type} {encP : P ↪ List Bool} {encW : W ↪ List Bool} {enc : β ↪ List Bool}

namespace StreamBlocks

/-- The longest encoded window. -/
def maxLen (encW : W ↪ List Bool) (l : List W) : ℕ :=
  (l.map fun w => (encW w).length).foldr max 0

theorem le_maxLen {l : List W} {w : W} (hw : w ∈ l) : (encW w).length ≤ maxLen encW l := by
  induction l with
  | nil => simp at hw
  | cons a l ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hw with rfl | hw
    · exact le_max_left _ _
    · exact (ih hw).trans (le_max_right _ _)

/-- The block step `((p, i), w) ↦ (p, i + B p)`. -/
private def next (B : P → ℕ) (s : (P × ℕ) × W) : P × ℕ := (s.1.1, s.1.2 + B s.1.1)

private theorem streamState_next (B : P → ℕ) (p : P) (lo : ℕ) (l : List W) {j : ℕ}
    (hj : j ≤ l.length) :
    streamState (p, lo) (next B) l j = (p, lo + j * B p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [streamState_succ _ _ _ (by omega), ih (by omega)]
    simp only [next, Prod.mk.injEq, true_and]
    ring

private theorem streamEmit_next (B : P → ℕ) (c : (P × ℕ) × W → List β) (p : P) (l : List W) :
    ∀ i, streamEmit (next B) (fun s => encList enc (c s)) (p, i) l =
      encList enc (l.zipIdx.flatMap fun wr => c ((p, i + wr.2 * B p), wr.1)) := by
  induction l with
  | nil => intro i; rfl
  | cons w l ih =>
    intro i
    rw [streamEmit, show next B ((p, i), w) = (p, i + B p) from rfl, ih, List.zipIdx_cons,
      List.zipIdx_succ, List.flatMap_cons, encList_append, List.flatMap_map]
    simp only [Nat.zero_mul, Nat.add_zero]
    congr 2
    refine List.flatMap_congr fun wr _ => ?_
    congr 3
    ring

private theorem computableInPolyTime_next {B : P → ℕ} (hB : ComputableInPolyTime B encP encNat) :
    ComputableInPolyTime (next B) (encProd (encProd encP encNat) encW) (encProd encP encNat) := by
  have h1 : ComputableInPolyTime (fun s : (P × ℕ) × W => B s.1.1)
      (encProd (encProd encP encNat) encW) encNat := hB.comp (by fun_prop)
  have h2 : ComputableInPolyTime (fun s : (P × ℕ) × W => s.1.2 + B s.1.1)
      (encProd (encProd encP encNat) encW) encNat :=
    ComputableInPolyTime.binary_add' (by fun_prop) h1
  unfold next
  fun_prop

/-- The time arithmetic of `ComputableInO.streamBlocks`. -/
private theorem time_le (k L n Y d : ℕ) (hY : 1 ≤ Y) :
    k * (L + (n + 1) * (2 * Y + 1) ^ d + 1) ≤ k * (3 ^ d + 2) * (L + (n + 1) * Y ^ d + 1) := by
  have hp : (2 * Y + 1) ^ d ≤ 3 ^ d * Y ^ d :=
    (Nat.pow_le_pow_left (by omega) d).trans (Nat.mul_pow 3 Y d).le
  have hq : (n + 1) * (2 * Y + 1) ^ d ≤ 3 ^ d * ((n + 1) * Y ^ d) := by
    calc (n + 1) * (2 * Y + 1) ^ d ≤ (n + 1) * (3 ^ d * Y ^ d) := Nat.mul_le_mul_left _ hp
      _ = 3 ^ d * ((n + 1) * Y ^ d) := by ring
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  generalize (n + 1) * Y ^ d = Z at hq
  generalize (n + 1) * (2 * Y + 1) ^ d = Z' at hq
  nlinarith [Nat.one_le_pow d 3 (by norm_num)]

/-- The space arithmetic of `ComputableInO.streamBlocks`. -/
private theorem space_le (k L n Y d : ℕ) (hY : 1 ≤ Y) :
    k * ((2 * Y + 1) ^ d + 1) ≤ k * (3 ^ d + 2) * (L + (n + 1) * Y ^ d + 1) := by
  have h := time_le k L n Y d hY
  have : (2 * Y + 1) ^ d ≤ (n + 1) * (2 * Y + 1) ^ d := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  exact (Nat.mul_le_mul_left k (by omega)).trans h

end StreamBlocks

open StreamBlocks in
/-- **Streaming blocks over a list of windows.** If the callback `c` and the block stride `B` are
computable in polynomial time, then
`((p, lo), [w₀, …, w_{n-1}]) ↦ c ((p, lo), w₀) ++ c ((p, lo + B p), w₁) ++ ⋯` is computable within
time and space `|input| + (n + 1) · Y ^ D` with `Y = |p| + log (lo + n · B p) + max |w_r| + 1`, for
some `D` depending only on `c` and `B`. -/
theorem ComputableInO.streamBlocks {B : P → ℕ} {c : (P × ℕ) × W → List β}
    (hB : ComputableInPolyTime B encP encNat)
    (hc : ComputableInPolyTime c (encProd (encProd encP encNat) encW) (encList enc)) :
    ∃ D, ComputableInO
      (fun q : (P × ℕ) × List W =>
        q.2.zipIdx.flatMap fun wr => c ((q.1.1, q.1.2 + wr.2 * B q.1.1), wr.1))
      (encProd (encProd encP encNat) (encList encW)) (encList enc)
      (fun q => (encProd (encProd encP encNat) (encList encW) q).length + (q.2.length + 1) *
        ((encP q.1.1).length + Nat.size (q.1.2 + q.2.length * B q.1.1) + maxLen encW q.2 + 1) ^ D)
      (fun q => (encProd (encProd encP encNat) (encList encW) q).length + (q.2.length + 1) *
        ((encP q.1.1).length + Nat.size (q.1.2 + q.2.length * B q.1.1) + maxLen encW q.2 + 1) ^
          D) := by
  let Y : (P × ℕ) × List W → ℕ := fun q =>
    (encP q.1.1).length + Nat.size (q.1.2 + q.2.length * B q.1.1) + maxLen encW q.2 + 1
  obtain ⟨k, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list (encA := encW)
    (encS := encProd encP encNat) (encB := enc)
    (encIn := encProd (encProd encP encNat) (encList encW)) (fun q => q.1) (fun q => q.2)
    (fun q => rfl) (computableInPolyTime_next hB) hc
    (g := fun q : (P × ℕ) × List W =>
      q.2.zipIdx.flatMap fun wr => c ((q.1.1, q.1.2 + wr.2 * B q.1.1), wr.1))
    (fun q => (streamEmit_next B c q.1.1 q.2 q.1.2).symm) (lMax := fun q => 2 * Y q)
    (fun q j hj => by
      have e := streamState_next B q.1.1 q.1.2 q.2 hj
      rw [Prod.mk.eta] at e
      rw [e, length_encProd]
      have hs : Nat.size (q.1.2 + j * B q.1.1) ≤ Nat.size (q.1.2 + q.2.length * B q.1.1) :=
        Nat.size_le_size (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
      have hl : (encNat (q.1.2 + j * B q.1.1)).length = Nat.size (q.1.2 + j * B q.1.1) :=
        Nat.size_eq_bits_len _
      simp only [Y]
      omega)
    (fun q j hj => by
      have := le_maxLen (encW := encW) (List.getElem_mem hj)
      simp only [Y]
      omega)
  refine ⟨d, ComputableInO.of_bounds h (k * (3 ^ d + 2)) (fun q => ?_) (fun q => ?_)
    (fun q => (h.length_le q).trans ?_)⟩ <;>
    first
    | exact time_le k _ q.2.length (Y q) d (by simp only [Y]; omega)
    | exact space_le k _ q.2.length (Y q) d (by simp only [Y]; omega)

end Turing.MultiTapeTM
