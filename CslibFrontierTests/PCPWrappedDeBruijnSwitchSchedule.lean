/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijnSwitchSchedule
import Mathlib.Data.Fin.VecNotation

/-!
Checked client for static wrapped de Bruijn routing. At width two (`k = 1`), one switch setting
sends the distinct words `00`, `01` and `10` along their images under a non-identity permutation,
including after the layers wrap. On five layers the same swap carries two different source colors
along its wires. Width one on a single layer is the `(k, m) = (0, 0)` boundary.
-/

namespace CslibFrontierTests.PCPWrappedDeBruijnSwitchSchedule

open Cslib.PCP

/-- Swap the two-bit words `00` and `01`, and fix `10`. Four steps from layer `0` on a graph with
five layers (`m = 4`) realize that permutation with one switch setting. -/
example :
    ∃ dir : WrappedDeBruijnVertex 1 4 → ZMod 2,
      (wrappedDeBruijnRoute dir (![0, 0], 0) 4).1 = ![0, 1] ∧
      (wrappedDeBruijnRoute dir (![0, 1], 0) 4).1 = ![0, 0] ∧
      (wrappedDeBruijnRoute dir (![1, 0], 0) 4).1 = ![1, 0] := by
  let π : Equiv.Perm (Fin 2 → ZMod 2) := Equiv.swap ![0, 0] ![0, 1]
  obtain ⟨dir, hroute, _hinj⟩ :=
    exists_wrappedDeBruijnRoute_perm (k := 1) (m := 4) π (0 : Fin 5) (by decide)
  refine ⟨dir, ?_, ?_, ?_⟩
  · simpa [π, Equiv.swap_apply_left] using hroute ![0, 0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![0, 1]
  · have hne0 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 0] := by decide
    have hne1 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by decide
    simpa [π, Equiv.swap_apply_of_ne_of_ne hne0 hne1] using hroute ![1, 0]

/-- Five layers (`m = 4`) give four wired steps, so `(k + 1) ^ 2 ≤ m`. The swap of `00` and `01`
keeps two different source colors at the sources and at the images. Four layers (`m = 3`) still
route this swap, but that is the excluded case `(k + 1) ^ 2 = m + 1`. -/
example :
    ∃ dir : WrappedDeBruijnVertex 1 4 → ZMod 2,
      ∃ wire : WrappedDeBruijnVertex 1 4 → Option (ZMod 2),
        ∃ color : WrappedDeBruijnVertex 1 4 → Bool,
          color (![0, 0], 0) = false ∧ color (![0, 1], 0) = true ∧
            (∀ v, (wrappedDeBruijnWireInstance Bool 1 4 wire).Valid color v) ∧
              color (wrappedDeBruijnRoute dir (![0, 0], 0) 4) = false ∧
                color (wrappedDeBruijnRoute dir (![0, 1], 0) 4) = true ∧
                  (wrappedDeBruijnRoute dir (![0, 0], 0) 4).1 = ![0, 1] ∧
                    (wrappedDeBruijnRoute dir (![0, 1], 0) 4).1 = ![0, 0] := by
  let π : Equiv.Perm (Fin 2 → ZMod 2) := Equiv.swap ![0, 0] ![0, 1]
  let val : (Fin 2 → ZMod 2) → Bool := fun w => decide (w = ![0, 1])
  obtain ⟨dir, wire, color, _hon, _hoff, hsrc, hvalid, hend, hroute⟩ :=
    exists_color_wrappedDeBruijnRoute_perm (k := 1) (m := 4) π (0 : Fin 5) (by decide) val
  have hpow : (1 + 1) ^ 2 = 4 := by decide
  refine ⟨dir, wire, color, ?_, ?_, hvalid, ?_, ?_, ?_, ?_⟩
  · rw [hsrc ![0, 0]]
    decide
  · rw [hsrc ![0, 1]]
    decide
  · have h := hend ![0, 0]
    rw [hpow] at h
    rw [h]
    decide
  · have h := hend ![0, 1]
    rw [hpow] at h
    rw [h]
    decide
  · simpa [π, Equiv.swap_apply_left] using hroute ![0, 0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![0, 1]

/-- The same swap from layer `2` on `m = 4`. The four steps visit layers `2, 3, 4, 0`. -/
example :
    ∃ dir : WrappedDeBruijnVertex 1 4 → ZMod 2,
      (wrappedDeBruijnRoute dir (![0, 0], 2) 4).1 = ![0, 1] ∧
      (wrappedDeBruijnRoute dir (![0, 1], 2) 4).1 = ![0, 0] ∧
      (wrappedDeBruijnRoute dir (![1, 0], 2) 4).1 = ![1, 0] := by
  let π : Equiv.Perm (Fin 2 → ZMod 2) := Equiv.swap ![0, 0] ![0, 1]
  obtain ⟨dir, hroute, _hinj⟩ :=
    exists_wrappedDeBruijnRoute_perm (k := 1) (m := 4) π (2 : Fin 5) (by decide)
  refine ⟨dir, ?_, ?_, ?_⟩
  · simpa [π, Equiv.swap_apply_left] using hroute ![0, 0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![0, 1]
  · have hne0 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 0] := by decide
    have hne1 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by decide
    simpa [π, Equiv.swap_apply_of_ne_of_ne hne0 hne1] using hroute ![1, 0]

/-- Four layers (`m = 3`) are enough for four steps from layer `0`. -/
example :
    ∃ dir : WrappedDeBruijnVertex 1 3 → ZMod 2,
      (wrappedDeBruijnRoute dir (![0, 0], 0) 4).1 = ![0, 1] ∧
      (wrappedDeBruijnRoute dir (![0, 1], 0) 4).1 = ![0, 0] ∧
      (wrappedDeBruijnRoute dir (![1, 0], 0) 4).1 = ![1, 0] := by
  let π : Equiv.Perm (Fin 2 → ZMod 2) := Equiv.swap ![0, 0] ![0, 1]
  obtain ⟨dir, hroute, _hinj⟩ :=
    exists_wrappedDeBruijnRoute_perm (k := 1) (m := 3) π (0 : Fin 4) (by decide)
  refine ⟨dir, ?_, ?_, ?_⟩
  · simpa [π, Equiv.swap_apply_left] using hroute ![0, 0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![0, 1]
  · have hne0 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 0] := by decide
    have hne1 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by decide
    simpa [π, Equiv.swap_apply_of_ne_of_ne hne0 hne1] using hroute ![1, 0]

/-- Width one on a single layer: one step swaps the two words. -/
example :
    ∃ dir : WrappedDeBruijnVertex 0 0 → ZMod 2,
      (wrappedDeBruijnRoute dir (![0], 0) 1).1 = ![1] ∧
      (wrappedDeBruijnRoute dir (![1], 0) 1).1 = ![0] := by
  let π : Equiv.Perm (Fin 1 → ZMod 2) := Equiv.swap ![0] ![1]
  obtain ⟨dir, hroute, _hinj⟩ :=
    exists_wrappedDeBruijnRoute_perm (k := 0) (m := 0) π (0 : Fin 1) (by decide)
  refine ⟨dir, ?_, ?_⟩
  · simpa [π, Equiv.swap_apply_left] using hroute ![0]
  · simpa [π, Equiv.swap_apply_right] using hroute ![1]

end CslibFrontierTests.PCPWrappedDeBruijnSwitchSchedule
