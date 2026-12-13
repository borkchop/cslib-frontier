/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixORDegree

/-! # Collected results: the mod-6 degree of OR is logarithmic (Tardos–Barrington) -/

register_result "tardos-barrington-mod6-degree-or" where
  title := "Tardos–Barrington: a polynomial over Z/6 of degree d that weakly represents OR on n \
    variables has n < (d + 1) + 2 ∑_{i=1}^{d} (d + 1 - i) C(d + 1, i), so d ≥ (1 - o(1)) log₂ n"
  topic := "circuit complexity"
  sources := [
    { paper := TardosBarrington1998,
      theorem := "Theorem 6 (with Lemmas 3 and 5), for the modulus m = 6",
      locator := "§2, pp. 6–8 of the author PDF (printed page numbers; the journal pagination \
        99–108 was not consulted)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Mod6.card_lt_sum_choose_of_weakOR_mod6,
    Cslib.Circuits.Boolean.Mod6.eventually_le_of_weakOR_mod6,
    Cslib.Circuits.Boolean.Mod6.log_isBigO_of_weakOR_mod6
  ]
  review := .recorded
  scope := "For every finite variable type and every polynomial over ZMod 6 of total degree at \
    most d whose value at the origin differs from its value at every nonempty Boolean point, \
    the number of variables is less than (d + 1) + 2 ∑_{i=1}^{d} (d + 1 - i) C(d + 1, i), the \
    bound the proof of Theorem 6 obtains from Lemma 5 with p₁ = 3, q = 2 and k = d + 1. Along \
    any family of such polynomials in n variables of degree at most d n, (1 - ε) log₂ n ≤ d n \
    eventually for every ε > 0, and log n = O(d n). Only the modulus 6 is formalized, not the \
    general ((1/(p - 1) - o(1)) log n)^(1/(r - 1)) bound for r distinct prime divisors. The \
    proofs do not follow the source's restriction argument: they derive these statements from \
    the original bound 2 (n + d + 2) ≤ (3d + 5) 2^d of card_le_of_weakOR_mod6, whose leading \
    term is three quarters of the source's."
