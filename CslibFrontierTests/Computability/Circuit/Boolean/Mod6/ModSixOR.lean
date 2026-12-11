/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixOR
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees

/-!
# Witnesses for the mod-6 degree-2 weak OR bound

A degree-1 weak OR on five variables, a polynomial that fails to be a weak OR, and the
cardinality bound on 22 variables. These examples are not callers of the library API.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.Mod6.ModSixOR

open Cslib.Circuits.Boolean.Mod6 Finset MvPolynomial

/-- The sum of the variables weakly represents `OR` on five coordinates over `ZMod 6`,
and has total degree 1. -/
example :
    (∑ i : Fin 5, X i : MvPolynomial (Fin 5) (ZMod 6)).totalDegree ≤ 2 ∧
      WeaklyRepresentsOR (∑ i : Fin 5, X i : MvPolynomial (Fin 5) (ZMod 6)) := by
  constructor
  · refine (totalDegree_finsetSum_le fun i _ => totalDegree_X_le i).trans (by omega)
  · intro V hV
    have hsum :
        eval (fun i => if i ∈ V then (1 : ZMod 6) else 0) (∑ i : Fin 5, X i) =
          ∑ i : Fin 5, if i ∈ V then (1 : ZMod 6) else 0 := by
      simp [map_sum, eval_X]
    have hcard :
        (∑ i : Fin 5, if i ∈ V then (1 : ZMod 6) else 0) = (V.card : ZMod 6) := by
      simp
    have hzero : eval (fun _ : Fin 5 => (0 : ZMod 6)) (∑ i : Fin 5, X i) = 0 := by
      simp [map_sum]
    rw [hsum, hcard, hzero]
    intro hz
    have hdiv : 6 ∣ V.card := (ZMod.natCast_eq_zero_iff V.card 6).mp hz
    have hpos : 0 < V.card := card_pos.mpr (nonempty_of_ne_empty hV)
    have hle : V.card ≤ 5 := by
      simpa using card_le_univ V
    have : V.card = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
    omega

/-- The zero polynomial takes the same value at the origin and at `{0}`. -/
example : ¬ WeaklyRepresentsOR (0 : MvPolynomial (Fin 2) (ZMod 6)) := by
  intro h
  have hzero := h {0} (by simp)
  simp at hzero

/-- Twenty-two variables is already past the degree-2 bound. -/
example (P : MvPolynomial (Fin 22) (ZMod 6)) (hdeg : P.totalDegree ≤ 2)
    (h : WeaklyRepresentsOR P) : False := by
  have hcard := card_le_of_weakOR_mod6_deg_two P hdeg h
  simp at hcard

end CslibFrontierTests.Computability.Circuit.Boolean.Mod6.ModSixOR
