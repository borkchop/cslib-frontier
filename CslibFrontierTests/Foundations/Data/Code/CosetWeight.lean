/-
Copyright (c) 2026 Daniel Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Borkhus
-/

module

import CslibFrontier.Foundations.Data.Code.CosetWeight
import Mathlib.Data.ZMod.Basic

/-!
# Tests: the coset inequality for binary linear codes

Exercises `CslibFrontier.Foundations.Data.Code.CosetWeight` on the trivial code `⊥`, where the
coset `y + ⊥` is a single word, so the inequality says `λ ^ |y| ≤ 1`, and where the monotonicity
statement against `⊥` says `∑_{x ∈ T} λ ^ |x| ≤ |T|` for every code `T`. Both specializations hold
for every `λ ∈ [-1, 1]`, including negative `λ`, and are nontrivial (the code has `|T|` words).
-/

open Finset Cslib.Code

example {ι : Type*} [Fintype ι] [DecidableEq ι] (lam : ℝ) (h0 : -1 ≤ lam) (h1 : lam ≤ 1)
    (y : ι → ZMod 2) : lam ^ hammingNorm y ≤ 1 := by
  classical
  simpa [Finset.filter_eq'] using
    sum_pow_hammingNorm_add_le (⊥ : AddSubgroup (ι → ZMod 2)) lam h0 h1 y

example {ι : Type*} [Fintype ι] [DecidableEq ι] (T : AddSubgroup (ι → ZMod 2))
    [DecidablePred (· ∈ T)] (lam : ℝ) (h0 : -1 ≤ lam) (h1 : lam ≤ 1) :
    ∑ x ∈ univ.filter (· ∈ T), lam ^ hammingNorm x ≤ (univ.filter (· ∈ T)).card := by
  classical
  simpa [Finset.filter_eq'] using card_mul_sum_pow_hammingNorm_le T ⊥ bot_le lam h0 h1
