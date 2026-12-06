/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.BitGate
import Mathlib.Data.Fin.VecNotation

/-! Checked clients for single-target bit gates and the looping split. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Combinatorics.BitGate

open Cslib

/-- Flipping bit `0` of a two-bit word changes only that bit. -/
example : flipBit (0 : Fin 2) ![0, 1] = ![1, 1] := by decide

/-- Flipping a bit is the gate with the constant control `1`. -/
example (i : Fin 2) : IsBitGate i (flipBit i) := ⟨fun _ => 1, fun _ => rfl, rfl⟩

/-- A control that reads only bit `1` ignores bit `0`, so its gate on bit `0` is an
involution. -/
example (w : Fin 2 → ZMod 2) :
    bitGate 0 (fun v => v 1) (bitGate 0 (fun v => v 1) w) = w :=
  bitGate_bitGate (fun v => flipBit_apply_of_ne (by decide) v) w

/-- The control must ignore the target bit: the gate on bit `0` controlled by bit `0` is not an
involution. -/
example (w : Fin 2 → ZMod 2) (hw : w = ![1, 0]) :
    bitGate 0 (fun v => v 0) (bitGate 0 (fun v => v 0) w) ≠ w := by
  subst hw
  decide

/-- Exchange the two bits of a two-bit word. -/
abbrev swapWords : Equiv.Perm (Fin 2 → ZMod 2) :=
  Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (ZMod 2))

example : swapWords ![1, 0] = ![0, 1] := by decide

/-- The looping split applies to the exchange of the two bits: a gate on bit `0`, a bijection
that keeps bit `0`, and a gate on bit `0`. -/
example : ∃ A B C : (Fin 2 → ZMod 2) → Fin 2 → ZMod 2, IsBitGate 0 A ∧ IsBitGate 0 C ∧
    Function.Bijective B ∧ (∀ w, B w 0 = w 0) ∧ ∀ w, swapWords w = A (B (C w)) := by
  obtain ⟨A, B, C, hA, hC, hB, hB0, -, h⟩ := exists_bitGate_split swapWords 0
  exact ⟨A, B, C, hA, hC, hB, hB0, h⟩

/-- The pair name clears bit `i`, and the two words of a pair share it. -/
example : pairBase 0 (![1, 1] : Fin 2 → ZMod 2) = ![0, 1] := by decide

example (w : Fin 2 → ZMod 2) : pairBase 0 (flipBit 0 w) = pairBase 0 w := pairBase_flipBit 0 w

/-- Words with the same pair name are equal or differ by flipping the bit. -/
example (u v : Fin 2 → ZMod 2) (h : pairBase 0 u = pairBase 0 v) : u = v ∨ u = flipBit 0 v :=
  eq_or_eq_flipBit_of_pairBase_eq h

end CslibFrontierTests.Combinatorics.BitGate
