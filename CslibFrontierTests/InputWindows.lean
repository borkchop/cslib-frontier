/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InputWindows

/-! Tests for the windows of an input: their values on inputs of odd and even length, and the
axioms of each statement. -/

namespace CslibFrontierTests.InputWindows

open Turing.MultiTapeTM

/-- Odd length: the end marker, `true`, `false`, `true` and a trailing blank pad to two windows. -/
example : inputWindows [true, false, true] =
    [(none, some true), (some false, some true)] := by decide

/-- Even length: the trailing blank completes the last window. -/
example : inputWindows [true, false] = [(none, some true), (some false, none)] := by decide

/-- The empty input has one window, the end marker and a blank. -/
example : inputWindows [] = [(none, none)] := by decide

/-- info: 'Turing.MultiTapeTM.length_inputWindows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms length_inputWindows

/-- info: 'Turing.MultiTapeTM.getElem_inputWindows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms getElem_inputWindows

/-- info: 'Turing.MultiTapeTM.ComputableInO.inputWindows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputableInO.inputWindows

end CslibFrontierTests.InputWindows
