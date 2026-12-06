/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible

/-! Tests for `polylog_pow_le`: the square of `(n + 1) · (log n + 1) ^ 5` is `O((n + 1) ^ 3)`, and
the exponent `g = 0` gives a constant bound. -/

namespace CslibFrontierTests.PolylogPow

open Turing.MultiTapeTM

/-- The size bound of the linear layout, squared, is below a cube. -/
example : ∃ K, ∀ n, ((n + 1) * (Nat.size n + 1) ^ 5) ^ 2 ≤ K * (n + 1) ^ 3 :=
  polylog_pow_le 5 2

/-- With `g = 0` the left side is `1`, and the bound `K * (n + 1)` is met by some `K`. -/
example : ∃ K, ∀ n, 1 ≤ K * (n + 1) := by
  obtain ⟨K, hK⟩ := polylog_pow_le 3 0
  exact ⟨K, fun n => by simpa using hK n⟩

/-- info: 'Turing.MultiTapeTM.polylog_pow_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms polylog_pow_le

end CslibFrontierTests.PolylogPow
