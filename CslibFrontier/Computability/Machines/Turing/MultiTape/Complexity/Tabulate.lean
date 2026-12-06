/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Primitives

/-!
# Tabulating a polynomial-time callback in quasi-linear time

`ComputableInBigO.tabulate`: for an emitter `emit : P × ℕ → List Bool` computable in polynomial
time, the word `emit (p, lo) ++ emit (p, lo + 1) ++ ⋯ ++ emit (p, lo + k - 1) ++ finish` is
computable within time `(k + 1) · Y ^ D` and workspace `Y ^ D`, where `Y = |p| + log (lo + k) + 1`
and `D` depends only on `emit`. The count `k` is given in unary; each block is written to the output
once and never copied, so the cost is quasi-linear in the number of blocks when `|p|` is
polylogarithmic, and the workspace does not grow with `k`.

## Main results

* `Turing.MultiTapeTM.ComputableInBigO.tabulate`.
* `Turing.MultiTapeTM.ComputableInO.tabulate`: the charged `encList` form.
* `Turing.MultiTapeTM.ComputableInO.range'`: the counting list `[lo, …, lo + k - 1]`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib

variable {P β : Type} {encP : P ↪ List Bool} {enc : β ↪ List Bool}

namespace Tabulate

/-- The counter step `(p, i) ↦ (p, i + 1)` of a tabulation. -/
private def tick (s : P × ℕ) : P × ℕ := (s.1, s.2 + 1)

private theorem computableInPolyTime_tick :
    ComputableInPolyTime (tick (P := P)) (encProd encP encNat) (encProd encP encNat) := by
  have h : ComputableInPolyTime (fun s : P × ℕ => s.2 + 1) (encProd encP encNat) encNat :=
    ComputableInPolyTime.binary_add' (by fun_prop) (.const 1)
  unfold tick
  fun_prop

private theorem iterate_tick (s : P × ℕ) (i : ℕ) : tick^[i] s = (s.1, s.2 + i) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [tick, Prod.mk.injEq, true_and]
    omega

private theorem encList_flatMap {γ : Type*} (l : List γ) (g : γ → List β) :
    encList enc (l.flatMap g) = (l.map fun x => encList enc (g x)).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, encList_append, ih]

private theorem length_encProd_le (p : P) {m n : ℕ} (h : m ≤ n) :
    (encProd encP encNat (p, m)).length ≤ 2 * ((encP p).length + Nat.size n + 1) := by
  have e : (encNat m).length = Nat.size m := Nat.size_eq_bits_len m
  have := Nat.size_le_size h
  rw [length_encProd, e]
  dsimp only
  omega

/-- A polynomial in the length of a visited state is bounded by `3 ^ d · Y ^ D`. -/
private theorem pow_le (p : P) {m n Y d D : ℕ} (h : m ≤ n)
    (hY : (encP p).length + Nat.size n + 1 ≤ Y) (hd : d ≤ D) :
    ((encProd encP encNat (p, m)).length + 1) ^ d ≤ 3 ^ d * Y ^ D := by
  have e := length_encProd_le (encP := encP) p h
  have hY1 : 1 ≤ Y := by omega
  calc ((encProd encP encNat (p, m)).length + 1) ^ d ≤ (3 * Y) ^ d :=
        Nat.pow_le_pow_left (by omega) d
    _ = 3 ^ d * Y ^ d := Nat.mul_pow _ _ _
    _ ≤ 3 ^ d * Y ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY1 hd)

/-- The time arithmetic of `ComputableInBigO.tabulate`. -/
private theorem key (a M k Y Z t : ℕ) (hYZ : Y ≤ Z) (ht : t ≤ k * (M * Z)) :
    a + t + 2 * Y + 1 ≤ (a + M + 10) * ((k + 1) * Z + 1) := by
  nlinarith [Nat.zero_le (a * ((k + 1) * Z)), Nat.zero_le (M * Z)]

/-- The space arithmetic of `ComputableInBigO.tabulate`. -/
private theorem space_le (M Y Z : ℕ) (hYZ : Y ≤ Z) : M * Z + 2 * Y + 1 ≤ (M + 3) * (Z + 1) := by
  nlinarith

end Tabulate

open Tabulate in
/-- **Tabulating a polynomial-time emitter.** If `emit : P × ℕ → List Bool` is computable in
polynomial time, then `(p, lo, k) ↦ emit (p, lo) ++ ⋯ ++ emit (p, lo + k - 1) ++ finish` is
computable within time `(k + 1) · Y ^ D` and workspace `Y ^ D`, with
`Y = |p| + log (lo + k) + 1`, for some `D` depending only on `emit`. The count `k` is read in
unary; each block is written once to the output and never copied, so the workspace does not grow
with `k`. -/
theorem ComputableInBigO.tabulate {emit : P × ℕ → List Bool}
    (hemit : ComputableInPolyTime emit (encProd encP encNat) encBits) (finish : List Bool) :
    ∃ D, ComputableInBigO
      (fun q : (P × ℕ) × ℕ =>
        (List.range q.2).flatMap (fun r => emit (q.1.1, q.1.2 + r)) ++ finish)
      (encProd (encProd encP encNat) encUnary) encBits
      (fun q => (q.2 + 1) * ((encP q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D)
      (fun q => ((encP q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D) := by
  obtain ⟨dN, _, hN⟩ := (computableInPolyTime_tick (P := P) (encP := encP)).exists_degree
  obtain ⟨tN, sN, ⟨cN, htN⟩, ⟨cN', hsN⟩, hN⟩ := hN.1
  obtain ⟨dE, _, hE⟩ := hemit.exists_degree
  obtain ⟨tE, sE, ⟨cE, htE⟩, ⟨cE', hsE⟩, hE⟩ := hE.1
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const (α := P × ℕ)
    (encIn := encProd encP encNat) (encOut := encBits) finish
  let Y : (P × ℕ) × ℕ → ℕ := fun x => (encP x.1.1).length + Nat.size (x.1.2 + x.2) + 1
  let D := dN + dE + 1
  let M := cN * 3 ^ dN + cE * 3 ^ dE + cN' * 3 ^ dN + cE' * 3 ^ dE + 5
  have hY1 (x : (P × ℕ) × ℕ) : 1 ≤ Y x := by simp only [Y]; omega
  have hYD (x : (P × ℕ) × ℕ) : Y x ≤ Y x ^ D := Nat.le_self_pow (by omega) _
  have hst (x : (P × ℕ) × ℕ) (i : ℕ) (hi : i ≤ x.2) :
      (encProd encP encNat (tick^[i] x.1)).length ≤ 2 * Y x := by
    rw [iterate_tick]; exact length_encProd_le _ (by omega)
  have hpw (x : (P × ℕ) × ℕ) (i : ℕ) (hi : i ≤ x.2) (d : ℕ) (hd : d ≤ D) :
      ((encProd encP encNat (tick^[i] x.1)).length + 1) ^ d ≤ 3 ^ d * Y x ^ D := by
    rw [iterate_tick]; exact pow_le _ (by omega) le_rfl hd
  have hM (x : (P × ℕ) × ℕ) : M * Y x ^ D = cN * (3 ^ dN * Y x ^ D) + cE * (3 ^ dE * Y x ^ D) +
      cN' * (3 ^ dN * Y x ^ D) + cE' * (3 ^ dE * Y x ^ D) + 5 * Y x ^ D := by
    simp only [M]; ring
  obtain ⟨k, h⟩ := ComputableInTimeAndSpace.iterate_unary_stream_sum hN hE hF
    (R := fun x _ => M * Y x ^ D) (Q := fun x => M * Y x ^ D) (B := fun x => 2 * Y x)
    (fun x i hi => by
      have h₁ := (htN _).trans (Nat.mul_le_mul_left cN (hpw x i hi.le dN (by omega)))
      have h₂ := (htE _).trans (Nat.mul_le_mul_left cE (hpw x i hi.le dE (by omega)))
      have h₃ := hst x i hi.le
      have h₄ := hst x (i + 1) hi
      have := hM x
      have := hYD x
      have := hY1 x
      omega)
    (fun x i hi => by
      have h₁ := (hsN _).trans (Nat.mul_le_mul_left cN' (hpw x i hi.le dN (by omega)))
      have h₂ := (hsE _).trans (Nat.mul_le_mul_left cE' (hpw x i hi.le dE (by omega)))
      have := hM x
      omega)
    (fun x i hi => hst x i hi)
  have he (x : (P × ℕ) × ℕ) : ((List.range x.2).map fun i => emit (tick^[i] x.1)).flatten ++
      Function.const (P × ℕ) finish (tick^[x.2] x.1) =
      (List.range x.2).flatMap (fun r => emit (x.1.1, x.1.2 + r)) ++ finish := by
    simp [iterate_tick, List.flatMap_def]
  rw [show (fun x : (P × ℕ) × ℕ => ((List.range x.2).map fun i => emit (tick^[i] x.1)).flatten ++
      Function.const (P × ℕ) finish (tick^[x.2] x.1)) = _ from funext he] at h
  refine ⟨D, ComputableInBigO.of_bounds h ⟨k * (cF + M + 10), fun x => ?_⟩
    ⟨k * (M + 3), fun x => ?_⟩⟩
  · rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (key _ _ _ _ _ _ (hYD x) ?_)
    simp [Y]
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by simpa using space_le M (Y x) (Y x ^ D) (hYD x))

open Tabulate in
/-- **Tabulating a polynomial-time callback**, with charged output: the `encList` form of
`ComputableInBigO.tabulate`, within time and space `(k + 1) · Y ^ D`. -/
theorem ComputableInO.tabulate {c : P × ℕ → List β}
    (hc : ComputableInPolyTime c (encProd encP encNat) (encList enc)) :
    ∃ D, ComputableInO
      (fun q : (P × ℕ) × ℕ => (List.range q.2).flatMap fun r => c (q.1.1, q.1.2 + r))
      (encProd (encProd encP encNat) encUnary) (encList enc)
      (fun q => (q.2 + 1) * ((encP q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D)
      (fun q => (q.2 + 1) * ((encP q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D) := by
  obtain ⟨D, c₀, h⟩ := ComputableInBigO.tabulate
    (hc.of_enc_eq (encD := encBits) (g := fun s => encList enc (c s)) fun _ => rfl) []
  have hT : ComputableInBigO
      (fun q : (P × ℕ) × ℕ =>
        (List.range q.2).flatMap (fun r => encList enc (c (q.1.1, q.1.2 + r))) ++ [])
      (encProd (encProd encP encNat) encUnary) encBits
      (fun q => (q.2 + 1) * ((encP q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D)
      (fun q => (q.2 + 1) * ((encP q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D) :=
    ⟨c₀, h.mono (fun _ => le_rfl) fun q => Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) 1)⟩
  refine ⟨D, (hT.with_output_bound ⟨c₀, fun q => h.length_le q⟩).of_enc_eq fun q => ?_⟩
  rw [encList_flatMap]
  simp [encBits_apply, List.flatMap_def]

private theorem Tabulate.range'_eq_flatMap (lo k : ℕ) :
    List.range' lo k = (List.range k).flatMap fun r => [lo + r] := by
  rw [List.range'_eq_map_range]
  induction (List.range k) with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **The counting list.** `(p, lo, k) ↦ [lo, lo + 1, …, lo + k - 1]`, written in binary with `p`
ignored, is computable within time and space `(k + 1) · Y ^ D` with `Y = |p| + log (lo + k) + 1`:
quasi-linear in `k` when `|p|` and `log lo` are `O(log k)`. -/
theorem ComputableInO.range' :
    ∃ D, ComputableInO (fun q : (P × ℕ) × ℕ => List.range' q.1.2 q.2)
      (encProd (encProd encP encNat) encUnary) (encList encNat)
      (fun q => (q.2 + 1) * ((encP q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D)
      (fun q => (q.2 + 1) * ((encP q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D) := by
  have hc : ComputableInPolyTime (fun s : P × ℕ => [s.2]) (encProd encP encNat)
      (encList encNat) := by fun_prop
  obtain ⟨D, h⟩ := ComputableInO.tabulate hc
  exact ⟨D, h.of_enc_eq fun q => by rw [Tabulate.range'_eq_flatMap]⟩

end Turing.MultiTapeTM
