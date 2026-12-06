/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# The windows of an input

`inputWindows x` pairs consecutive cells of the input `x` framed by an end marker `none` at
position `0` and a blank after it: window `m` holds the cells `2 m` and `2 m + 1`
(`getElem_inputWindows`), where cell `p` is `bitAt x p`, which is `none` at `0` and past the input
and `x[p - 1]` otherwise. A formula generator that reads the input two cells at a time streams
these windows to `ComputableInO.streamBlocks`. Only the `(n + 2) / 2` windows that touch the input
are listed; the all-blank windows past them are not missing, but are emitted by the generator's
blank tail segment (`ComputableInO.tabulate`), which avoids the cubic bound of `List.replicate`.

## Main definitions

* `Turing.MultiTapeTM.inputWindows`, `Turing.MultiTapeTM.bitAt`.

## Main results

* `Turing.MultiTapeTM.length_inputWindows`, `Turing.MultiTapeTM.getElem_inputWindows`.
* `Turing.MultiTapeTM.ComputableInO.inputWindows`: linear time and space from the raw input.
-/

public section

namespace Turing.MultiTapeTM

open Cslib Cslib.Encoding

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

private theorem listMax_encBool_le (l : List Bool) : listMax (fun a => (encBool a).length) l ≤ 1 :=
  listMax_le fun a _ => by simp [encBool_apply]

private theorem listMax_encSilentOption_le (l : List (Option Bool)) :
    listMax (fun a => (encSilentOption encBool a).length) l ≤ 2 :=
  listMax_le fun a _ => by cases a <;> simp [encSilentOption, encBool_apply]

private theorem length_encList_frame (x : List Bool) :
    (encList (encSilentOption encBool) ([none] ++ x.map some ++ [none])).length =
      5 * x.length + 2 := by
  induction x with
  | nil => simp [encSilentOption]
  | cons b x ih =>
    simp only [List.map_cons, List.singleton_append, length_encList, List.map_append,
      List.map_map, List.length_cons, List.sum_cons, List.sum_append] at ih ⊢
    simp [encSilentOption, encBool_apply] at ih ⊢
    omega


/-- **The windows are computable in linear time and space** from the raw input bits: the input
is converted to framed cells, wrapped in the end marker and the blank, and paired in one pass. -/
theorem ComputableInO.inputWindows : ComputableInO inputWindows encBits
    (encList (encProd (encSilentOption encBool) (encSilentOption encBool)))
    (fun x => x.length) (fun x => x.length) := by
  have h1 := ComputableInDegree.bitsToList.inO_one
  obtain ⟨d2, h2⟩ := ComputableInO.streamMap (encA := encBool) (encB := encSilentOption encBool)
    (f := some) (by fun_prop)
  obtain ⟨d5, h5⟩ := ComputableInO.streamPairAdjacentWith (encP := encUnit)
    (encA := encSilentOption encBool)
    (encB := encProd (encSilentOption encBool) (encSilentOption encBool))
    (f := fun (_ : Unit) a b => (a, b)) (by fun_prop)
  have h := h5.comp (ComputableInO.prod (ComputableInO.const ()) (ComputableInO.listAppend'
    (ComputableInO.listAppend' (ComputableInO.const [none]) (h2.comp h1))
      (ComputableInO.const [none])))
  refine (h.mono (3 ^ d2 + 4 ^ d5 * 9 + 20) (fun x => ?_) (fun x => ?_)).of_enc_eq fun x => rfl
  all_goals
    simp only [Function.comp, encBits_apply, length_encProd, encUnit_apply,
      List.length_nil, encStreamInput, length_encList_frame]
    have e1 : ((encList encBool) x).length = 3 * x.length := by
      simp [length_encList, encBool_apply]; ring
    have e2 : ([none] ++ List.map some x ++ [none] : List (Option Bool)).length = x.length + 2 := by
      simp
    have p1 : (x.length + 1) * (listMax (fun a => (encBool a).length) x + 1) ^ d2 ≤
        3 ^ d2 * (x.length + 1) := by
      have := listMax_encBool_le x
      calc _ ≤ (x.length + 1) * 3 ^ d2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d2)
        _ = _ := by ring
    have p2 : (x.length + 2 + 1) *
        (0 + listMax (fun a => (encSilentOption encBool a).length)
          ([none] ++ List.map some x ++ [none]) + 1) ^ d5 ≤ 4 ^ d5 * 9 * (x.length + 1) := by
      have := listMax_encSilentOption_le ([none] ++ List.map some x ++ [none])
      have h3 : (0 + listMax (fun a => (encSilentOption encBool a).length)
          ([none] ++ List.map some x ++ [none]) + 1) ^ d5 ≤ 4 ^ d5 :=
        Nat.pow_le_pow_left (by omega) d5
      have h4 : 1 ≤ 4 ^ d5 := Nat.one_le_pow _ _ (by norm_num)
      calc _ ≤ (x.length + 2 + 1) * 4 ^ d5 := Nat.mul_le_mul_left _ h3
        _ ≤ 4 ^ d5 * 9 * (x.length + 1) := by nlinarith
    rw [e1, e2]
    have h5 : 1 ≤ 3 ^ d2 := Nat.one_le_pow _ _ (by norm_num)
    nlinarith [p1, p2, h5]

end Turing.MultiTapeTM
