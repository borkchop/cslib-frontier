/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

import CslibFrontier.Foundations.Algebra.HolographicSizeOneBasis

/-!
# Tests for the size-one matchgate basis

`!![1, 2; 1, 3]` over `ZMod 7` satisfies the parity conditions, so the hypothesis of
`eq_seven_of_isCommonSizeOneMatchgateBasis` is inhabited at `p = 7`.
-/

open Cslib.Holographic

example :
    IsCommonSizeOneMatchgateBasis (!![1, 2; 1, 3] : Matrix (Fin 2) (Fin 2) (ZMod 7)) :=
  isCommonSizeOneMatchgateBasis_zmod_seven

/-- info: 'Cslib.Holographic.seven_eq_zero_of_omega_sq_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seven_eq_zero_of_omega_sq_eq_two

/-- info: 'Cslib.Holographic.seven_eq_zero_of_isCommonSizeOneMatchgateBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seven_eq_zero_of_isCommonSizeOneMatchgateBasis

/-- info: 'Cslib.Holographic.eq_seven_of_isCommonSizeOneMatchgateBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_seven_of_isCommonSizeOneMatchgateBasis

/-- info: 'Cslib.Holographic.isCommonSizeOneMatchgateBasis_zmod_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCommonSizeOneMatchgateBasis_zmod_seven
