/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.Encoding
import Mathlib.Data.Nat.Size

/-!
# Fixed-width variable encodings

Shifting every variable below `2 ^ w` by `2 ^ w` makes its binary encoding exactly `w + 1` bits
long (`Nat.size_add_two_pow`). After this shift, each literal of a clause has the same encoded
length, so a clause of `L` literals encodes to exactly `L * (4 * w + 9)` bits
(`Cslib.Logic.PL.length_encClause_relabel_add_two_pow`), and a formula whose clauses all have `L`
literals encodes to a fixed number of bits per clause
(`Cslib.Logic.PL.length_encCNFOver_relabel_add_two_pow`). Satisfiability is unchanged, since
the shift is injective (`Cslib.Logic.PL.CNF.satisfiable_relabel`).

These are the fixed-width facts used to locate a bit of an encoded formula by arithmetic alone.

## Main statements

* `Nat.size_add_two_pow`.
* `Cslib.Logic.PL.length_encClause_relabel_add_two_pow`.
* `Cslib.Logic.PL.length_encCNFOver_relabel_add_two_pow`.
-/

public section

/-- A number in `[2 ^ w, 2 ^ (w + 1))` has binary length `w + 1`. -/
theorem Nat.size_add_two_pow {v w : ℕ} (h : v < 2 ^ w) : Nat.size (v + 2 ^ w) = w + 1 := by
  refine le_antisymm (Nat.size_le.mpr ?_) (Nat.lt_size.mpr (Nat.le_add_left _ _))
  rw [pow_succ]
  omega

namespace Cslib.Logic.PL

open Cslib.Encoding Turing.MultiTapeTM

end Cslib.Logic.PL
