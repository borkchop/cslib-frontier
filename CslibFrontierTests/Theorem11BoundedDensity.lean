/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.Theorem11BoundedDensity

/-!
Checked witnesses for the bounded-density counter: the empty formula `(20, [])`, the empty
clause `(20, [[]])`, an invalid declared input, and the `D = 0` time bound on that empty formula.
-/

set_option linter.privateModule false

open Turing.MultiTapeTM
open Cslib.Complexity
open Cslib.Complexity.Theorem11BoundedDensity
open Cslib.Complexity.SubexponentialSAT
open Cslib.Logic.PL
open Cslib.Logic.PL.CNF

example :
    ∃ count : ℕ × CNF ℕ → ℕ,
      count (20, []) = 2 ^ 20 ∧ count (20, [[]]) = 0 ∧
        count (20, [[(20, true)]]) = 0 := by
  obtain ⟨count, _, _, _, _, _, _, _, hcount, _, _, _⟩ :=
    exists_theorem11Counter_boundedDensity 2 (by decide)
  refine ⟨count, ?_, ?_, ?_⟩
  · have hv : validDeclaredInput 2 20 ([] : CNF ℕ) = true := by decide
    rw [hcount (20, [])]
    simp [hv, modelCountOn_nil, Finset.card_range]
  · have hv : validDeclaredInput 2 20 ([[]] : CNF ℕ) = true := by decide
    rw [hcount (20, [[]])]
    simp [hv, modelCountOn_eq_zero_of_nil_mem (by simp : [] ∈ ([[]] : CNF ℕ))]
  · have hv : validDeclaredInput 2 20 ([[(20, true)]] : CNF ℕ) = false := by decide
    rw [hcount (20, [[(20, true)]])]
    simp [hv]

/-- At density `D = 0` the empty formula is inside the promise, and the same machine's time is
bounded by `boundedDensityExponent`. -/
example :
    ∃ (T : ℕ × CNF ℕ → ℕ) (e C' : ℕ),
      (T (20, []) : ℝ) ≤ ((20 + 0 + 1 : ℕ) : ℝ) ^ e *
        (2 : ℝ) ^ ((C' : ℝ) * boundedDensityExponent 20) := by
  obtain ⟨_, T, _, _, e, _, _, _, _, _, hdense, _⟩ :=
    exists_theorem11Counter_boundedDensity 2 (by decide)
  obtain ⟨C', hC'⟩ := hdense 0
  refine ⟨T, e, C', ?_⟩
  have hv : validDeclaredInput 2 20 ([] : CNF ℕ) = true := by decide
  have hm : ([] : CNF ℕ).length ≤ 0 * 20 := by simp
  simpa using hC' (20, []) (by decide) hv hm
