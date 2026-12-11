/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.FineGrained.Theorem11Counter

/-!
A client outside the defining module uses `exists_arbitraryDensityCounter` and the factor-two
bound on the exposed `sharpCountingExponent`, with no `import all`.
-/

open Turing.MultiTapeTM
open Cslib.Complexity.Theorem11Counter
open Cslib.Complexity.SubexponentialSAT
open Cslib.Logic.PL
open Cslib.Logic.PL.CNF
open Cslib.Complexity

public section

/-- The shifted exponent is at most twice the paper expression, and the declared counter is
available to a module that imports only `Theorem11Counter`. -/
theorem sharp_bound_and_counter (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 20 ≤ n) :
    sharpCountingExponent n ≤
      2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.sqrt (Real.log (n : ℝ)) ∧
    ∃ (count : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (C e a b : ℕ),
      ComputableInO count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        CNF.modelCountOn x.2 (Finset.range x.1) else 0) ∧
      (∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
        (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1)) ∧
      (∀ x, validDeclaredInput k x.1 x.2 = true →
        S x ≤ a * (x.1 + x.2.length + 1) ^ b) := by
  refine ⟨sharpCountingExponent_le_mul_log_log_div_sqrt hn, ?_⟩
  obtain ⟨count, T, S, C, e, a, b, hcomp, hcount, htime, hspace⟩ :=
    exists_arbitraryDensityCounter k hk
  exact ⟨count, T, S, C, e, a, b, hcomp, hcount, htime, hspace⟩
