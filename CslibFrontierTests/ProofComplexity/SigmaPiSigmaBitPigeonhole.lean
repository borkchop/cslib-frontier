/-
Copyright (c) 2026 Josh Liebow-Feeser, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaBitPigeonhole

/-!
# Tests: the semantic `ΣΠΣ` size of the bit pigeonhole principle

At `ℓ = 28` and `m = 2 ^ 28 + 1`, `k = ⌊2 ^ 28 / (192 * 28)⌋` satisfies `k ^ 2 / m > 9`.
`Real.add_one_le_exp` then gives `2 < exp (k ^ 2 / m) / 4`, so the size bound is stronger than
the trivial `1 ≤ (productTerms π).ncard`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ProofComplexity.SigmaPiSigmaBitPigeonhole

open Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.SemanticPC

example {len : ℕ} (π : Fin len → SigmaPiSigma (Fin (2 ^ 28 + 1) × Fin 28))
    (hπ : IsSemanticRefutation
      ((fun g => {x | g x = 0}) ''
        (evalCubeHom (Fin (2 ^ 28 + 1) × Fin 28) (ZMod 2) ''
          {p | p ∈ (CNF.bitPigeonhole (2 ^ 28 + 1) 28).toBoolPolys (ZMod 2)}))
      (fun j => {x | (π j).eval x = 0})) :
    2 < (productTerms π).ncard := by
  have h := exp_div_four_lt_ncard_productTerms_bitPigeonhole (m := 2 ^ 28 + 1) (ℓ := 28)
    (by norm_num) hπ
  set x : ℝ := ((2 ^ 28 / (192 * 28) : ℕ) : ℝ) ^ 2 / ((2 ^ 28 + 1 : ℕ) : ℝ)
  have hx : (9 : ℝ) < x := by norm_num
  have hexp : (10 : ℝ) < Real.exp x := by
    linarith [Real.add_one_le_exp x]
  have hdiv : (2 : ℝ) < Real.exp x / 4 := by
    have h10 : (10 : ℝ) / 4 < Real.exp x / 4 := by
      exact div_lt_div_of_pos_right hexp (by norm_num)
    linarith
  have hreal : (2 : ℝ) < (productTerms π).ncard := hdiv.trans h
  exact_mod_cast hreal

end CslibFrontierTests.ProofComplexity.SigmaPiSigmaBitPigeonhole
