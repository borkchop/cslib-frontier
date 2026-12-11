/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.Mod6.ModSixOR
public import CslibFrontier.Foundations.Data.MvPolynomial.Degrees

/-!
# Witnesses for the mod-6 degree-2 weak OR bound

A degree-1 weak OR on five variables, a genuine degree-2 weak OR that is nonzero at the
origin, and a polynomial that fails to be a weak OR. These examples are not callers of the
library API.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.Mod6.ModSixOR

open Cslib.Circuits.Boolean.Mod6 Finset MvPolynomial

lemma zmod6_one_ne_zero : (1 : ZMod 6) ≠ 0 := by
  intro h
  have hv : (1 : ZMod 6).val = 0 := by simpa [ZMod.val_zero] using congrArg ZMod.val h
  have h1 : (1 : ZMod 6).val = 1 := ZMod.val_one'' (by omega : (6 : ℕ) ≠ 1)
  omega

lemma card_ne_zero_mod6 {V : Finset (Fin 5)} (hV : V ≠ ∅) (hz : (V.card : ZMod 6) = 0) :
    False := by
  have hdiv : 6 ∣ V.card := (ZMod.natCast_eq_zero_iff V.card 6).mp hz
  have hpos : 0 < V.card := card_pos.mpr (nonempty_of_ne_empty hV)
  have hle : V.card ≤ 5 := by simpa using card_le_univ V
  have : V.card = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
  omega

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
    exact fun hz => card_ne_zero_mod6 hV hz

/-- `1 + X 0 ^ 2 + X 1 + X 2 + X 3 + X 4` is nonzero at the origin, has total degree 2, and
weakly represents `OR` on five coordinates over `ZMod 6`. -/
example :
    let P : MvPolynomial (Fin 5) (ZMod 6) := 1 + X 0 ^ 2 + X 1 + X 2 + X 3 + X 4
    eval (fun _ => (0 : ZMod 6)) P ≠ 0 ∧ P.totalDegree = 2 ∧ WeaklyRepresentsOR P := by
  intro P
  have hbit (b : ZMod 6) (hb : b = 0 ∨ b = 1) : b ^ 2 = b := by
    rcases hb with rfl | rfl <;> simp
  have hdeg : P.totalDegree = 2 := by
    let Q : MvPolynomial (Fin 5) (ZMod 6) := 1 + X 1 + X 2 + X 3 + X 4
    have hQ : Q.totalDegree ≤ 1 := by
      have hX (i : Fin 5) : (X i : MvPolynomial (Fin 5) (ZMod 6)).totalDegree ≤ 1 :=
        totalDegree_X_le i
      exact totalDegree_add_le
        (totalDegree_add_le
          (totalDegree_add_le (totalDegree_add_le (by simp [totalDegree_one]) (hX 1)) (hX 2))
            (hX 3)) (hX 4)
    have hP : P = Q + X 0 ^ 2 := by
      simp [P, Q, add_left_comm, add_comm]
    have hle : P.totalDegree ≤ 2 := by
      rw [hP]
      exact totalDegree_add_le (hQ.trans (by omega)) (totalDegree_X_pow_le (0 : Fin 5) 2)
    have hrest : Q.coeff (Finsupp.single 0 2) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      have hsum :
          ∑ i ∈ (Finsupp.single (0 : Fin 5) 2).support, Finsupp.single (0 : Fin 5) 2 i = 2 := by
        simp
      omega
    have hmem : Finsupp.single (0 : Fin 5) 2 ∈ P.support := by
      rw [mem_support_iff, hP, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hrest, zero_add,
        coeff_X_pow]
      simp only [Fin.isValue, ↓reduceIte, ne_eq]
      exact zmod6_one_ne_zero
    have hge : 2 ≤ P.totalDegree := by
      have hs : (Finsupp.single (0 : Fin 5) 2).sum (fun _ e => e) = 2 := by simp
      exact hs ▸ le_totalDegree hmem
    omega
  refine ⟨?_, hdeg, ?_⟩
  · have hzero : eval (fun _ => (0 : ZMod 6)) P = 1 := by simp [P]
    rw [hzero]
    exact zmod6_one_ne_zero
  · intro V hV
    have hpt (i : Fin 5) :
        (if i ∈ V then (1 : ZMod 6) else 0) = 0 ∨ (if i ∈ V then (1 : ZMod 6) else 0) = 1 := by
      by_cases hi : i ∈ V <;> simp [hi]
    have heval :
        eval (fun i => if i ∈ V then (1 : ZMod 6) else 0) P = 1 + (V.card : ZMod 6) := by
      have hsum : (V.card : ZMod 6) =
          (if (0 : Fin 5) ∈ V then 1 else 0) + (if (1 : Fin 5) ∈ V then 1 else 0) +
            (if (2 : Fin 5) ∈ V then 1 else 0) + (if (3 : Fin 5) ∈ V then 1 else 0) +
            (if (4 : Fin 5) ∈ V then 1 else 0) := by
        rw [show (V.card : ZMod 6) = ∑ i : Fin 5, if i ∈ V then (1 : ZMod 6) else 0 by simp]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ]
        abel
      simp only [P, eval_add, eval_pow, eval_X, map_one]
      rw [hbit _ (hpt 0), hsum]
      abel
    have hzero : eval (fun _ : Fin 5 => (0 : ZMod 6)) P = 1 := by
      simp [P]
    rw [heval, hzero]
    exact fun hz => card_ne_zero_mod6 hV (by simpa [add_left_inj] using hz)

/-- The zero polynomial takes the same value at the origin and at `{0}`. -/
example : ¬ WeaklyRepresentsOR (0 : MvPolynomial (Fin 2) (ZMod 6)) := by
  intro h
  have hzero := h {0} (by simp)
  simp at hzero

end CslibFrontierTests.Computability.Circuit.Boolean.Mod6.ModSixOR
