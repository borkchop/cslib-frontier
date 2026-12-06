/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.FixedWidth

/-! Axiom checks for the fixed-width formula of a layout. -/

namespace CslibFrontierTests.Quasilinear.FixedWidth

open Cslib.Complexity.CookLevin.Quasilinear

/-- info: 'Cslib.Complexity.CookLevin.Quasilinear.Layout.satisfiable_formulaFW_iff' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Layout.satisfiable_formulaFW_iff

end CslibFrontierTests.Quasilinear.FixedWidth
