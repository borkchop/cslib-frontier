/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ModelCount

/-!
# Sign flips of CNF formulas

`CNF.flipSign` complements the polarities selected by a sign vector. `s v = true` complements
every literal of `v`, and `s v = false` leaves the polarity unchanged. This is the variable-wise
form of the global polarity reversal `CNF.flip`. `CNF.vars_flipSign` records that the occurring
variables are unchanged.
-/

public section

namespace Cslib.Logic.PL.CNF

variable {V : Type*}

/-- Complement the polarity of every literal whose variable `v` has `s v = true`.
`s v = false` leaves the polarity of `v` unchanged. -/
@[expose] def flipSign (s : V → Bool) (φ : CNF V) : CNF V :=
  φ.map fun c => c.map fun l => (l.1, l.2 ^^ s l.1)

/-- A sign flip does not change which variables occur. -/
@[simp] theorem vars_flipSign (s : V → Bool) (φ : CNF V) : (φ.flipSign s).vars = φ.vars := by
  simp only [flipSign, CNF.vars, ← List.map_flatten, List.map_map, Function.comp_def]

end Cslib.Logic.PL.CNF
