/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Formula
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Satisfiable
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Clause
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Structure
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Size
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Foundations.Data.List.GetD

/-!
# Polynomial-time succinct 3-SAT clause functions for nondeterministic exponential time

Every problem decided in nondeterministic time `O(2 ^ n)` has a succinct quasilinear reduction to
3-SAT with a polynomial-time clause function
(`Cslib.Complexity.CookLevin.Quasilinear.exists_polySuccinctReduction`): on an input `x` of
length `n`, a formula with `2 ^ a` clauses of three literals over `2 ^ r` variables, where
`a, r ≤ n + 5 log (n + 2) + c` (only `c` depends on the problem), whose `i`-th clause is computed
from `x` and `i` in polynomial time (`PolySuccinctReduction`), is satisfiable exactly when `x` is
in the problem.

This is a step toward [Williams2014], Fact 3.1, not Fact 3.1 itself. Fact 3.1 gives a
polynomial-time reduction that outputs a circuit `C_x` of size `c n ^ c + c` with at most
`n + c log n` inputs, with `c` fixed before the problem. Here no circuit is output, the clause
function's polynomial depends on the problem, and the bounds on `a` and `r` have an additive
constant `c` that depends on the problem (see the `PolySuccinctReduction` docstring). The
circuit-output form with problem-independent bounds remains open under #889.

The formula is that of `Cslib.Complexity.CookLevin.Quasilinear.Layout`: its clauses are the
clauses of the gates of all constraints, numbered by `Layout.clauseAt`, and it is satisfiable
exactly when all constraints can be met, which is when the machine accepts
(`Layout.sat_iff_accepts`).

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.exists_polySuccinctReduction`.

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014], Fact 3.1 (p. 8 of the
  version of July 31, 2012).
-/

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Turing.MultiTapeTM Cslib.Logic.PL

/-- **Every problem in nondeterministic time `O(2 ^ n)` has a quasilinear succinct reduction to
3-SAT with a polynomial-time clause function**, a step toward [Williams2014], Fact 3.1. Fact 3.1
outputs a circuit whose size and input bounds have a constant fixed before the problem; here no
circuit is output, and the polynomial of the clause function and the additive `slack` of the
numbers of bits depend on `H` (see `PolySuccinctReduction`). The circuit-output form remains
open under #889. -/
public theorem exists_polySuccinctReduction {H : Set (List Bool)}
    (hH : H ∈ Complexity.NTIME encBits fun n => 2 ^ n) : Nonempty (PolySuccinctReduction H) := by
  obtain ⟨c₁, c₂, k, State, hfin, ntm, hdec⟩ := hH
  let _ : Fintype State := Fintype.ofFinite State
  set κ := c₁ + c₂ with hκ
  set D := machineData ntm with hD
  obtain ⟨c, hc⟩ := Layout.exists_addressBits_le k (stWidth State) κ D.pairs.length
  obtain ⟨c', hc'⟩ := Layout.exists_variableBits_le k (stWidth State) κ D.pairs.length
  have hfits : ∀ n, D.Fits (layoutOf k State κ n) := fun n => machineData_fits ntm n (n + κ)
  have htime : ∀ n, c₁ * 2 ^ n + c₂ < (layoutOf k State κ n).N := by
    intro n
    change c₁ * 2 ^ n + c₂ < 2 ^ (n + κ + 1)
    have h1 : κ + 2 ≤ 2 ^ (κ + 1) := by
      have := Nat.lt_two_pow_self (n := κ + 1)
      omega
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have : 2 ^ n * (κ + 2) ≤ 2 ^ n * 2 ^ (κ + 1) := Nat.mul_le_mul_left _ h1
    rw [Nat.pow_succ] at this
    nlinarith
  exact ⟨{
    addressBits := fun x => (layoutOf k State κ x.length).addressBits D.pairs.length
    variableBits := fun x => (layoutOf k State κ x.length).variableBits D.pairs.length
    clause := fun p => (layoutOf k State κ p.1.length).clauseAt D p.1 p.2
    slack := c + c'
    addressBits_polyTime :=
      Layout.computableInPolyTime_addressBits k (stWidth State) κ D.pairs.length
    variableBits_polyTime :=
      Layout.computableInPolyTime_variableBits k (stWidth State) κ D.pairs.length
    clause_polyTime := Layout.computableInPolyTime_clauseAt k (stWidth State) κ D
    length_clause := fun x i => Layout.length_clauseAt _ _ _ i
    clause_lt := fun x i l hl => Layout.lt_of_mem_clauseAt _ _ _ (hfits _) hl
    addressBits_le := fun x => (hc x.length).trans (by omega)
    variableBits_le := fun x => (hc' x.length).trans (by omega)
    mem_iff := fun x => by
      obtain ⟨hrun, hmem⟩ := hdec x
      rw [hmem]
      change ntm.Accepts x ↔ (Layout.formula (layoutOf k State κ x.length) D x).Satisfiable
      rw [Layout.satisfiable_formula_iff _ _ _ (hfits _)]
      exact (Layout.sat_iff_accepts (Layout.layoutOf_room κ).1 (Layout.layoutOf_room κ).2 hrun
        (htime x.length)).symm }⟩

end Cslib.Complexity.CookLevin.Quasilinear
