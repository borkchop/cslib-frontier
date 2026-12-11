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
variables are unchanged, and `CNF.eval_flipSign` evaluates the flipped formula by xoring the
assignment with the sign vector. `CNF.modelCount_flipSign` records that this does not change
the number of satisfying assignments of the occurring variables.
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

/-- Evaluating a sign-flipped formula at `σ` evaluates the original at `σ` xored with `s`. -/
@[simp] theorem eval_flipSign (s : V → Bool) (σ : V → Bool) (φ : CNF V) :
    (φ.flipSign s).eval σ = φ.eval (fun v => σ v ^^ s v) := by
  simp only [flipSign, CNF.eval, Clause.eval, List.all_map, List.any_map, Function.comp_def,
    Literal.eval]
  congr 1
  ext c
  congr 1
  ext l
  obtain ⟨v, b⟩ := l
  cases hs : s v <;> cases b <;> cases hσ : σ v <;> simp [hs, hσ]

variable [DecidableEq V]

/-- A sign flip preserves the number of satisfying assignments of the occurring variables. -/
theorem modelCount_flipSign (s : V → Bool) (φ : CNF V) :
    (φ.flipSign s).modelCount = φ.modelCount := by
  rw [modelCount, modelCount]
  let t (v : φ.vars.toFinset) : (φ.flipSign s).vars.toFinset := ⟨v.val, by simp [vars_flipSign]⟩
  have hflip (τ : (φ.flipSign s).vars.toFinset → Bool) :
      (φ.flipSign s).eval ((φ.flipSign s).extendAssignment τ) =
        φ.eval (φ.extendAssignment fun v => τ (t v) ^^ s v.val) :=
    (eval_flipSign _ _ _).trans <| eval_congr fun v hv => by
      rw [extendAssignment_of_mem _ ((vars_flipSign _ _).symm ▸ hv), extendAssignment_of_mem _ hv]
  exact Finset.card_bij (fun τ _ v => τ (t v) ^^ s v.val)
    (fun τ hτ => by simpa [Finset.mem_filter, hflip] using hτ)
    (fun τ₁ _ τ₂ _ h => funext fun v => (Bool.xor_left_inj (z := s v.val)).mp
      (congrFun h ⟨v.val, by simpa [vars_flipSign] using v.property⟩))
    (fun τ hτ => ⟨fun v => τ ⟨v.val, by simpa [vars_flipSign] using v.property⟩ ^^ s v.val,
      by simpa [Finset.mem_filter, hflip, t] using hτ, funext fun v => by simp [t]⟩)

end Cslib.Logic.PL.CNF
