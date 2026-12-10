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

`k = ⌊2 ^ ℓ / (192 ℓ)⌋` is `0` at `ℓ = 11` and `1` at `ℓ = 12`, and at `ℓ = 12` the degree
`4 ℓ (k + 1)` is at most `(2 ^ ℓ / 4) / 6`. At `ℓ = 12` and `m = 2 ^ 12 + 1` the size bound is
`exp (1 / m) / 4`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ProofComplexity.SigmaPiSigmaBitPigeonhole

open Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.SemanticPC

example : 2 ^ 12 / (192 * 12) = 1 := by norm_num

example : 2 ^ 11 / (192 * 11) = 0 := by norm_num

example : 6 * (4 * 12 * (2 ^ 12 / (192 * 12) + 1)) ≤ 2 ^ (12 - 2) := by norm_num

example {len : ℕ} (π : Fin len → SigmaPiSigma (Fin (2 ^ 12 + 1) × Fin 12))
    (hπ : IsSemanticRefutation
      ((fun g => {x | g x = 0}) ''
        (evalCubeHom (Fin (2 ^ 12 + 1) × Fin 12) (ZMod 2) ''
          {p | p ∈ (CNF.bitPigeonhole (2 ^ 12 + 1) 12).toBoolPolys (ZMod 2)}))
      (fun j => {x | (π j).eval x = 0})) :
    Real.exp (1 / ((2 ^ 12 + 1 : ℕ) : ℝ)) / 4 < (productTerms π).ncard := by
  have h := exp_div_four_lt_ncard_productTerms_bitPigeonhole (m := 2 ^ 12 + 1) (ℓ := 12)
    (by norm_num) (by norm_num) hπ
  have hk : (2 ^ 12 / (192 * 12) : ℕ) = 1 := by norm_num
  simpa [hk, Nat.cast_one, one_pow] using h

end CslibFrontierTests.ProofComplexity.SigmaPiSigmaBitPigeonhole
