/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Clause
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Structure
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Size
import CslibFrontier.Foundations.Data.List.GetD

/-!
# The quasilinear formula of a layout

The formula of a layout (`Cslib.Complexity.CookLevin.Quasilinear.Layout.formula`) consists of its
first `2 ^ addressBits` clauses (`Layout.clauseAt`). Every clause has three literals, every
variable is below `2 ^ variableBits`, and the formula is satisfiable exactly when all constraints
can be met (`Layout.satisfiable_formula_iff`).

The names and statements follow the `Formula.lean` of cslib-frontier PR #11357, with the input
given as `x : List Bool` instead of `X : ℕ → Option Bool`.

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.formula`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.satisfiable_formula_iff`.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.length_of_mem_formula`,
  `Layout.lt_of_mem_formula`, `Layout.length_formula`.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.Logic.PL

namespace Layout

variable (Λ : Layout) (D : MachineData) (x : List Bool)

/-- The formula of a layout: its first `2 ^ addressBits` clauses. -/
@[expose] def formula : CNF ℕ :=
  (List.range (2 ^ Λ.addressBits D.pairs.length)).map (Λ.clauseAt D x)

/-- The formula has `2 ^ addressBits` clauses. -/
@[simp] theorem length_formula : (Λ.formula D x).length = 2 ^ Λ.addressBits D.pairs.length := by
  simp [formula]

/-- Every clause of a gate has three literals. -/
private theorem length_clause (g : Gate) (s : ℕ) : (g.clause s).length = 3 := by
  unfold Gate.clause
  split_ifs <;> rfl

/-- Every clause of the formula has three literals. -/
theorem length_clauseAt (i : ℕ) : (Λ.clauseAt D x i).length = 3 := by
  unfold clauseAt
  split_ifs
  · exact length_clause _ _
  · rfl

/-- Every clause of the formula has three literals. -/
theorem length_of_mem_formula {d : Clause ℕ} (hd : d ∈ Λ.formula D x) : d.length = 3 := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
  exact Λ.length_clauseAt D x i

/-- The tautology is satisfied by every assignment. -/
private theorem eval_tautClause (σ : ℕ → Bool) : Clause.eval σ tautClause = true := by
  cases h : σ 0 <;> simp [tautClause, Clause.eval, Literal.eval, h]

/-- A constraint has at most `G` gates. -/
private theorem length_famGates_le (hD : D.Fits Λ) (fam : Family) (inst : ℕ) :
    (Λ.famGates D x fam inst).length ≤ Λ.G D.pairs.length := by
  unfold famGates G
  rw [List.length_append]
  have := Λ.length_famDefs_le D x hD fam inst
  have := Λ.length_famCons_le D x fam inst
  omega

/-- Clause `((fam · MAXI + inst) · G + j) · 4 + s` is slot `s` of gate `j` of a constraint. -/
private theorem clauseAt_index (hD : D.Fits Λ) {fam : Family} {inst j s : ℕ}
    (hinst : inst < Λ.count fam) (hj : j < (Λ.famGates D x fam inst).length) (hs : s < 4) :
    Λ.clauseAt D x (((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) * 4 + s) =
      ((Λ.famGates D x fam inst).getD j default).clause s := by
  have hjG : j < Λ.G D.pairs.length := lt_of_lt_of_le hj (Λ.length_famGates_le D x hD _ _)
  have hM := Λ.count_le_MAXI fam
  have h4 := And.intro
      (Nat.mul_add_div_of_lt ((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) hs)
      (Nat.mul_add_mod_of_lt (a := (fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) hs)
  have hG := And.intro (Nat.mul_add_div_of_lt (fam.index * Λ.MAXI + inst) hjG)
      (Nat.mul_add_mod_of_lt (a := fam.index * Λ.MAXI + inst) hjG)
  have hI := And.intro (Nat.mul_add_div_of_lt fam.index (show inst < Λ.MAXI by omega))
      (Nat.mul_add_mod_of_lt (a := fam.index) (show inst < Λ.MAXI by omega))
  unfold clauseAt
  rw [h4.1, h4.2, hG.1, hG.2, hI.1, hI.2, countAt_index, famGatesAt_index,
    ite_eq_left ⟨hinst, hj⟩]

/-- The number of the clause of slot `s` of gate `j` of a constraint is in range. -/
private theorem index_lt {fam : Family} {inst j s : ℕ}
    (hinst : inst < Λ.count fam) (hj : j < Λ.G D.pairs.length) (hs : s < 4) :
    ((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) * 4 + s <
      2 ^ Λ.addressBits D.pairs.length := by
  have hM := Λ.count_le_MAXI fam
  have h1 : fam.index * Λ.MAXI + inst < 9 * Λ.MAXI :=
    (congrArg (· + inst) (Nat.mul_comm _ _)).trans_lt
      (Nat.mul_add_lt_mul_of_lt_of_lt fam.index_lt (by omega))
  have h2 : (fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j <
      9 * Λ.MAXI * Λ.G D.pairs.length :=
    (congrArg (· + j) (Nat.mul_comm _ _)).trans_lt (Nat.mul_add_lt_mul_of_lt_of_lt h1 hj)
  have h3 := Nat.mul_add_lt_mul_of_lt_of_lt h2 hs
  have h4 := Λ.le_two_pow_addressBits D.pairs.length
  have : 9 * Λ.MAXI * Λ.G D.pairs.length * 4 = 36 * Λ.MAXI * Λ.G D.pairs.length := by ring
  omega

/-- **The formula is satisfiable exactly when all constraints can be met.** -/
theorem satisfiable_formula_iff (hD : D.Fits Λ) :
    (Λ.formula D x).Satisfiable ↔ ∃ σ : ℕ → Bool, Λ.Sat D x σ := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun fam inst hinst g hg => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    rw [← Gate.forall_clause_iff]
    intro s hs
    rw [formula, CNF.eval_map_eq_true_iff] at hσ
    have := hσ _ (List.mem_range.2 (Λ.index_lt D hinst
      (lt_of_lt_of_le hj (Λ.length_famGates_le D x hD _ _)) hs))
    rwa [Λ.clauseAt_index D x hD hinst hj hs, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some] at this
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [formula, CNF.eval_map_eq_true_iff]
    intro i _
    unfold clauseAt
    split_ifs with hc
    · obtain ⟨hinst, hj⟩ := hc
      obtain ⟨fam, hfam⟩ := Family.exists_index_eq (Λ.lt_nine_of_lt_countAt hinst)
      rw [← hfam, countAt_index] at hinst
      rw [← hfam, famGatesAt_index] at hj ⊢
      have hg := hσ _ _ hinst _ (List.getD_mem default hj)
      exact (Gate.forall_clause_iff σ _).2 hg _ (Nat.mod_lt _ (by omega))
    · exact eval_tautClause σ

/-- The variables of the clauses of a gate are among its output and arguments. -/
private theorem fst_mem_clause {g : Gate} {s : ℕ} {l : ℕ × Bool} (hl : l ∈ g.clause s) :
    l.1 = g.out ∨ l.1 = g.a ∨ l.1 = g.b ∨ l.1 = g.c := by
  unfold Gate.clause at hl
  dsimp only at hl
  split_ifs at hl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> simp

/-- The variables of the formula are below `2 ^ variableBits`. -/
theorem lt_of_mem_clauseAt (hD : D.Fits Λ) {i : ℕ} {l : ℕ × Bool}
    (hl : l ∈ Λ.clauseAt D x i) : l.1 < 2 ^ Λ.variableBits D.pairs.length := by
  have hbound := Λ.lt_two_pow_variableBits D.pairs.length
  unfold clauseAt at hl
  split_ifs at hl with hc
  · obtain ⟨hinst, hj⟩ := hc
    obtain ⟨fam, hfam⟩ := Family.exists_index_eq (Λ.lt_nine_of_lt_countAt hinst)
    rw [← hfam, countAt_index] at hinst
    rw [← hfam, famGatesAt_index] at hj hl
    have hv := Λ.vars_famGates_lt D x hD hinst (List.getD_mem default hj)
    generalize (Λ.famGates D x fam (i / 4 / Λ.G D.pairs.length % Λ.MAXI)).getD
      (i / 4 % Λ.G D.pairs.length) default = g at hv hl
    rcases fst_mem_clause hl with h | h | h | h <;> rw [h] <;> omega
  · simp only [tautClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega

/-- The variables of the formula are below `2 ^ variableBits`. -/
theorem lt_of_mem_formula (hD : D.Fits Λ) {d : Clause ℕ} (hd : d ∈ Λ.formula D x)
    {l : ℕ × Bool} (hl : l ∈ d) : l.1 < 2 ^ Λ.variableBits D.pairs.length := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
  exact Λ.lt_of_mem_clauseAt D x hD hl

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
