/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Tabulate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Tests for `ComputableInO.tabulate`: a client with a two-element block per index, its
semantics on a concrete input, and the quasi-linear form of the bound for logarithmic parameters. -/

namespace CslibFrontierTests.Tabulate

open Cslib Turing.MultiTapeTM

/-- The interleaving `[lo, p + lo, lo + 1, p + lo + 1, …]` of `k` indices and their shifts by `p`
is computable within time and space `(k + 1) · Y ^ D`. -/
theorem computableInO_interleave : ∃ D, ComputableInO
    (fun q : (ℕ × ℕ) × ℕ => (List.range q.2).flatMap fun r => [q.1.2 + r, q.1.1 + (q.1.2 + r)])
    (encProd (encProd encNat encNat) encUnary) (encList encNat)
    (fun q => (q.2 + 1) * ((encNat q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D)
    (fun q => (q.2 + 1) * ((encNat q.1.1).length + Nat.size (q.1.2 + q.2) + 1) ^ D) := by
  have h : ComputableInPolyTime (fun s : ℕ × ℕ => s.1 + s.2) (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_add' (by fun_prop) (by fun_prop)
  exact ComputableInO.tabulate (c := fun s : ℕ × ℕ => [s.2, s.1 + s.2]) (by fun_prop)

/-- The tabulated function computes the expected list. -/
example : (fun q : (ℕ × ℕ) × ℕ =>
    (List.range q.2).flatMap fun r => [q.1.2 + r, q.1.1 + (q.1.2 + r)]) ((10, 4), 3) =
    [4, 14, 5, 15, 6, 16] := by decide

/-- The counting list from `lo`. -/
example : List.range' 4 3 = [4, 5, 6] := rfl

/-- **The bound is quasi-linear for logarithmic parameters.** When the parameter has encoded
length at most `log k` and `lo ≤ k`, the tabulation bound is `(k + 1) · (3 (log k + 1)) ^ D`. -/
theorem bound_le_quasilinear {ℓ lo k : ℕ} (D : ℕ) (hℓ : ℓ ≤ Nat.size k) (hlo : lo ≤ k) :
    (k + 1) * (ℓ + Nat.size (lo + k) + 1) ^ D ≤ (k + 1) * (3 * (Nat.size k + 1)) ^ D := by
  have hs : Nat.size (lo + k) ≤ Nat.size k + 1 := by
    rw [Nat.size_le]
    have := Nat.lt_size_self k
    rw [pow_succ]
    omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) D)

/-- The counting list `[0, …, k - 1]` from the zero parameter and offset is computable within
time and space `(k + 1) · (3 (log k + 1)) ^ D` on these inputs. -/
theorem range_bound : ∃ D, ∃ K, ∃ c, ComputableInO (fun q : (ℕ × ℕ) × ℕ => List.range' q.1.2 q.2)
    (encProd (encProd encNat encNat) encUnary) (encList encNat) c c ∧
    ∀ k, c ((0, 0), k) ≤ K * ((k + 1) * (3 * (Nat.size k + 1)) ^ D) := by
  obtain ⟨D, h⟩ := ComputableInO.range' (P := ℕ) (encP := encNat)
  refine ⟨D, 1, _, h, fun k => ?_⟩
  have := bound_le_quasilinear (ℓ := (encNat 0).length) (lo := 0) (k := k) D
    (by simp [encNat]) (Nat.zero_le _)
  simpa using this

/-- info: 'Turing.MultiTapeTM.ComputableInO.tabulate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputableInO.tabulate

/-- info: 'Turing.MultiTapeTM.ComputableInO.range'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputableInO.range'

/-- info: 'CslibFrontierTests.Tabulate.computableInO_interleave' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms computableInO_interleave

/-- info: 'CslibFrontierTests.Tabulate.range_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms range_bound


end CslibFrontierTests.Tabulate
