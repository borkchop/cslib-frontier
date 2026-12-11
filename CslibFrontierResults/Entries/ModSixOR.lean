/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixOR

/-!
# Collected results: degree at most 2 over `ZMod 6` and weak OR
-/

register_result "mod6-weak-or-degree-two-at-most-twenty" where
  title := "A degree-at-most-2 polynomial over ZMod 6 that weakly represents OR has at most \
    20 variables"
  topic := "circuit complexity"
  sources := [
    { paper := TardosBarrington1998,
      theorem := "Section 3, quadratic case (n = 21 is impossible)",
      locator := "author PDF https://www.renyi.hu/~tardos/david.pdf, Section 3; \
        Computational Complexity 7 (1998), no. 2, 99--108" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Mod6.card_le_of_weakOR_mod6_deg_two
  ]
  review := .recorded
  reviewNote := "Author read of the author PDF on 2026-12-11; the fetch succeeded. Section 3 \
    states that the paper's argument shows n = 21 is impossible by constructing sets of size \
    at most s1 = 5, s2 = 7 and s3 = 9. This entry is that quadratic case. It is not the \
    Omega(log n) theorem and not the ad hoc n ≤ 18 refinement in the same section. Not an \
    independent source check."
  scope := "Degree at most 2 over ZMod 6, at most 20 variables. Not the paper's Omega(log n) \
    bound, and not the ad hoc refinement to 18 variables."
