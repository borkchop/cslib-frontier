/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.ArbitraryDensityCounter

/-!
Checked witnesses for the arbitrary-density counter: the exposed exponent, the empty formula
`(20, [])`, the empty clause `(20, [[]])`, an invalid input, and the factor-two bound composed
with the counter.
-/

set_option linter.privateModule false

open Turing.MultiTapeTM
open Cslib.Complexity
open Cslib.Complexity.ArbitraryDensityCounter
open Cslib.Complexity.SubexponentialSAT
open Cslib.Logic.PL
open Cslib.Logic.PL.CNF

example (n : ℕ) : sharpCountingExponent n =
    (n : ℝ) * Real.log (Real.log ((n : ℝ) + 16)) /
      Real.sqrt (Real.log ((n : ℝ) + 16)) := by
  unfold sharpCountingExponent
  rfl

example :
    ∃ count : ℕ × CNF ℕ → ℕ,
      count (20, []) = 2 ^ 20 ∧ count (20, [[]]) = 0 ∧
        count (20, [[(20, true)]]) = 0 := by
  obtain ⟨count, _, _, _, _, _, _, _, hcount, _, _⟩ :=
    exists_arbitraryDensityCounter 2 (by decide)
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

example (k : ℕ) (hk : 2 ≤ k) :
    ∃ (count : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (C e a b : ℕ),
      ComputableInO count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        CNF.modelCountOn x.2 (Finset.range x.1) else 0) ∧
      (∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
        (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * (2 * (x.1 : ℝ) * Real.log (Real.log (x.1 : ℝ)) /
            Real.sqrt (Real.log (x.1 : ℝ))))) ∧
      (∀ x, validDeclaredInput k x.1 x.2 = true →
        S x ≤ a * (x.1 + x.2.length + 1) ^ b) := by
  obtain ⟨count, T, S, C, e, a, b, hcomp, hcount, htime, hspace⟩ :=
    exists_arbitraryDensityCounter k hk
  refine ⟨count, T, S, C, e, a, b, hcomp, hcount, ?_, hspace⟩
  intro x hn hv
  refine (htime x hn hv).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left (sharpCountingExponent_le_mul_log_log_div_sqrt hn)
      (Nat.cast_nonneg C))
