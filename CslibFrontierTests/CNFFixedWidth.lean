/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

import CslibFrontier.Logics.Propositional.CNF.FixedWidth

/-! Tests for fixed-width variable encodings: a concrete clause whose shifted encoding has the
predicted width, the boundary `v = 2 ^ w - 1`, and the axioms of each statement. -/

namespace CslibFrontierTests.CNFFixedWidth

open Cslib.Encoding Cslib.Logic.PL

/-- The largest variable below `2 ^ 3` still has binary length `4` after the shift. -/
example : Nat.size (7 + 2 ^ 3) = 4 := Nat.size_add_two_pow (by norm_num)

/-- A three-literal clause over variables below `2 ^ 2` encodes, after the shift, to
`3 * (4 * 2 + 9) = 51` bits, as the general statement predicts and evaluation confirms. -/
example : (encClause encNat (Clause.relabel (· + 2 ^ 2) [(1, true), (3, false), (0, true)])).length
    = 51 := by
  rw [length_encClause_relabel_add_two_pow _ (by decide)]
  rfl

example : (encClause encNat (Clause.relabel (· + 2 ^ 2) [(1, true), (3, false), (0, true)])).length
    = 51 := by decide

/-- info: 'Nat.size_add_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nat.size_add_two_pow

/-- info: 'Cslib.Logic.PL.length_encClause_relabel_add_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms length_encClause_relabel_add_two_pow

/-- info: 'Cslib.Logic.PL.length_encCNFOver_relabel_add_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms length_encCNFOver_relabel_add_two_pow

end CslibFrontierTests.CNFFixedWidth
