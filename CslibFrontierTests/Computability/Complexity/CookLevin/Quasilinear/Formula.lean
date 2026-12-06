/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Formula

/-! Axiom checks for the public formula API of a layout. -/

namespace CslibFrontierTests.Quasilinear.Formula

open Cslib.Complexity.CookLevin.Quasilinear

/-- info: 'Cslib.Complexity.CookLevin.Quasilinear.Layout.length_formula' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Layout.length_formula

/-- info: 'Cslib.Complexity.CookLevin.Quasilinear.Layout.length_clauseAt' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Layout.length_clauseAt

/-- info: 'Cslib.Complexity.CookLevin.Quasilinear.Layout.length_of_mem_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Layout.length_of_mem_formula

/-- info: 'Cslib.Complexity.CookLevin.Quasilinear.Layout.satisfiable_formula_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Layout.satisfiable_formula_iff

/-- info: 'Cslib.Complexity.CookLevin.Quasilinear.Layout.lt_of_mem_clauseAt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Layout.lt_of_mem_clauseAt

/-- info: 'Cslib.Complexity.CookLevin.Quasilinear.Layout.lt_of_mem_formula' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Layout.lt_of_mem_formula

end CslibFrontierTests.Quasilinear.Formula
