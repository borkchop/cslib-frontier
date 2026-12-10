/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ColoringDivisibility

/-!
# Tests for edge divisibility of proper colorings

On the single edge `K₂`, the proper `k`-coloring count is `0` for `k = 0` and `k = 1`, and `6`
for `k = 3`, so the factor `k (k - 1)` is sharp on that edge.
-/

open SimpleGraph

private abbrev K2 : SimpleGraph (Fin 2) := ⊤

private lemma K2_adj : K2.Adj 0 1 := by
  decide

example : Fintype.card (K2.Coloring (Fin 0)) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun C => (C 0).elim0⟩

example : Fintype.card (K2.Coloring (Fin 1)) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun C => (C.valid K2_adj) (Subsingleton.elim (C 0) (C 1))⟩

example : 0 * (0 - 1) ∣ Fintype.card (K2.Coloring (Fin 0)) :=
  card_coloring_fin_dvd_mul_sub K2_adj 0

example : 1 * (1 - 1) ∣ Fintype.card (K2.Coloring (Fin 1)) :=
  card_coloring_fin_dvd_mul_sub K2_adj 1

/-- Proper `3`-colorings of an edge are exactly the `3 * 2` ordered pairs of distinct colors. -/
example : Fintype.card (K2.Coloring (Fin 3)) = 3 * 2 := by
  classical
  let e : K2.Coloring (Fin 3) ≃ {f : Fin 2 → Fin 3 // f 0 ≠ f 1} :=
    { toFun := fun C => ⟨C, C.valid K2_adj⟩
      invFun := fun f =>
        Coloring.mk f.val fun {a b} hab => by
          simp only [K2, top_adj] at hab
          match a, b with
          | 0, 0 => exact False.elim (hab rfl)
          | 0, 1 => exact f.property
          | 1, 0 =>
            intro h
            rw [eq_comm] at h
            exact f.property h
          | 1, 1 => exact False.elim (hab rfl)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  decide

example : 3 * (3 - 1) ∣ Fintype.card (K2.Coloring (Fin 3)) :=
  card_coloring_fin_dvd_mul_sub K2_adj 3

/-- info: 'SimpleGraph.card_coloring_fin_dvd_mul_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_coloring_fin_dvd_mul_sub
