/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank and distinct rows

Over a field, a matrix with finitely many rows and columns has rank at most the number of
distinct rows (`Matrix.rank_le_ncard_range_row`).

## Main results

* `Matrix.rank_le_ncard_range_row`: the rank is at most the number of distinct rows.
-/

public section

namespace Matrix

variable {m n K : Type*}

/-- Over a field, a matrix with finitely many rows and columns has rank at most the number of
distinct rows. The row index is finite, so `Set.ncard` is the cardinality of that set. -/
theorem rank_le_ncard_range_row [Field K] [Finite m] [Finite n] (A : Matrix m n K) :
    A.rank ≤ (Set.range A.row).ncard := by
  rw [← finrank_span_range_row]
  exact finrank_span_le_ncard _ (Set.finite_range _)

end Matrix
