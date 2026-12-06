/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.LinearFormula

/-! Axiom check for T1 of the linear-time layout. -/

namespace CslibFrontierTests.Quasilinear.LinearFormula

open Cslib.Complexity.CookLevin.Quasilinear

/-- info: 'Cslib.Complexity.CookLevin.Quasilinear.Layout.linFormulaFW_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Layout.linFormulaFW_spec

end CslibFrontierTests.Quasilinear.LinearFormula
