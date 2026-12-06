/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses

/-!
# The windows of an input

`inputWindows x` pairs consecutive cells of the input `x` framed by an end marker `none` at
position `0` and a blank after it: window `m` holds the cells `2 m` and `2 m + 1`
(`getElem_inputWindows`), where cell `p` is `bitAt x p`, which is `none` at `0` and past the input
and `x[p - 1]` otherwise. A formula generator that reads the input two cells at a time streams
these windows to `ComputableInO.streamBlocks`.

## Main definitions

* `Turing.MultiTapeTM.inputWindows`, `Turing.MultiTapeTM.bitAt`.

## Main results

* `Turing.MultiTapeTM.length_inputWindows`, `Turing.MultiTapeTM.getElem_inputWindows`.
-/

public section

namespace Turing.MultiTapeTM

/-- The windows of the input: consecutive pairs of the cells of the input framed by an end
marker `none` at `0` and a blank after it. -/
@[expose] def inputWindows (x : List Bool) : List (Option Bool × Option Bool) :=
  pairAdjacent Prod.mk (none :: x.map some ++ [none])

/-- Cell `p` of the input framed by an end marker at `0`: `none` at `0` and past the input,
`x[p - 1]` otherwise. -/
@[expose] def bitAt (x : List Bool) (p : ℕ) : Option Bool := if p = 0 then none else x[p - 1]?

/-- `pairAdjacent` halves the length, rounding down. -/
theorem length_pairAdjacent {α β : Type*} (f : α → α → β) :
    ∀ l : List α, (pairAdjacent f l).length = l.length / 2
  | [] => by simp [pairAdjacent]
  | [_] => by simp [pairAdjacent]
  | a :: b :: l => by
    simp only [pairAdjacent, List.length_cons, length_pairAdjacent f l]
    omega

/-- Entry `m` of `pairAdjacent f l` combines the entries `2 m` and `2 m + 1` of `l`. -/
theorem getElem_pairAdjacent {α β : Type*} (f : α → α → β) :
    ∀ (l : List α) (m : ℕ) (hm : m < (pairAdjacent f l).length),
      (pairAdjacent f l)[m] = f (l[2 * m]'(by rw [length_pairAdjacent] at hm; omega))
        (l[2 * m + 1]'(by rw [length_pairAdjacent] at hm; omega))
  | [], _, hm => by simp [pairAdjacent] at hm
  | [_], _, hm => by simp [pairAdjacent] at hm
  | a :: b :: l, 0, _ => rfl
  | a :: b :: l, m + 1, hm => by
    simp only [pairAdjacent, List.getElem_cons_succ]
    rw [getElem_pairAdjacent f l m (by simp only [pairAdjacent, List.length_cons] at hm; omega)]
    congr 1

/-- There are `(n + 2) / 2` windows. -/
theorem length_inputWindows (x : List Bool) : (inputWindows x).length = (x.length + 2) / 2 := by
  simp only [inputWindows, length_pairAdjacent, List.length_cons, List.length_append,
    List.length_map, List.length_nil]

private theorem getElem_frame (x : List Bool) (p : ℕ)
    (hp : p < (none :: x.map some ++ [none] : List (Option Bool)).length) :
    (none :: x.map some ++ [none] : List (Option Bool))[p] = bitAt x p := by
  rcases p with _ | p
  · rfl
  · have hp' : p ≤ x.length := by simp at hp; omega
    simp only [bitAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.cons_append,
      List.getElem_cons_succ]
    rcases Nat.lt_or_ge p x.length with h | h
    · rw [List.getElem_append_left (by simpa using h), List.getElem_map, List.getElem?_eq_getElem h]
    · have : p = x.length := by omega
      subst this
      rw [List.getElem_append_right (by simp)]
      simp

/-- **The windows hold consecutive input cells.** Window `m` holds the cells `2 m` and
`2 m + 1` of the input framed by an end marker at `0`, with blanks past the input. -/
theorem getElem_inputWindows (x : List Bool) {m : ℕ} (hm : m < (inputWindows x).length) :
    (inputWindows x)[m] = (bitAt x (2 * m), bitAt x (2 * m + 1)) := by
  unfold inputWindows at hm ⊢
  rw [getElem_pairAdjacent, getElem_frame, getElem_frame]

end Turing.MultiTapeTM
