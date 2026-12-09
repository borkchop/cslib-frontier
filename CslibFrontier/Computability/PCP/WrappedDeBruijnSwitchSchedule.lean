/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.WrappedDeBruijnRouting
public import CslibFrontier.Foundations.Combinatorics.BitGateProduct
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-!
# Layered switch schedules on the wrapped de Bruijn graph

A descending gate schedule (`downSchedule (k + 1)`) lists `(k + 1) ^ 2` target bits. This file
indexes those stages, packages per-stage switch settings on `WrappedDeBruijnVertex k m`, and
defines the route that follows one setting per graph step. The schedule bit at a stage is the
corresponding entry of `downSchedule (k + 1)`.

Every permutation of `(k + 1)`-bit words is a product of gates on `downSchedule (k + 1)`
(`isGateProduct_downSchedule`). Stage `s` of that product targets `(read ^ s) (Fin.last k)`,
so the physical switch at that stage is the same gate pulled back along `read ^ s`. After
`(k + 1) ^ 2` steps the outer read is the identity
(`exists_wrappedDeBruijnSwitchSchedule_routing`). Width one is the one-step case.

## Main definitions

* `Cslib.PCP.WrappedDeBruijnSwitchLayer`: index set for stages `0 … (k + 1) ^ 2 - 1`.
* `Cslib.PCP.WrappedDeBruijnSwitchSchedule`: per-stage switch settings on vertices.
* `Cslib.PCP.wrappedDeBruijnScheduledRoute`: route following the schedule stage by stage.
* `Cslib.PCP.wrappedDeBruijnScheduleBit`: target bit at a stage from `downSchedule (k + 1)`.
* `Cslib.PCP.WrappedDeBruijnSources`: sources in one layer with injective words.
* `Cslib.PCP.wrappedDeBruijnScheduleDepth`: schedule length `(k + 1) ^ 2`.

## Main results

* `Cslib.PCP.length_wrappedDeBruijnScheduleBits`: the schedule has `(k + 1) ^ 2` stages.
* `Cslib.PCP.wrappedDeBruijnScheduledRoute_succ`: unpack one scheduled step.
* `Cslib.PCP.wrappedDeBruijnScheduledRoute_eq_wrappedDeBruijnRoute`: constant schedule matches
  a fixed switch setting.
* `Cslib.PCP.wrappedDeBruijnSuccessor_fst_eq_bitGate_width_one`: at width one, one step realizes
  a single-target gate.
* `Cslib.PCP.exists_wrappedDeBruijnSwitchSchedule_routing`: every word permutation is a
  scheduled route of length `(k + 1) ^ 2`.
* `Cslib.PCP.exists_wrappedDeBruijnSwitchSchedule_routing_width_one`: the width-one case.
* `Cslib.PCP.exists_wrappedDeBruijnWireColoring_of_schedule_routing_width_one`: wire coloring
  from width-one scheduled routing.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §5.2.
* [A. Polishchuk and D. A. Spielman, *Nearly-linear size holographic proofs*]
  [PolishchukSpielman1994].
-/

public section

namespace Cslib.PCP

open Cslib

variable {k m : ℕ}

/-- One stage in the descending schedule, aligned with `downSchedule (k + 1)`. -/
abbrev WrappedDeBruijnSwitchLayer (k : ℕ) : Type := Fin ((k + 1) ^ 2)

/-- Full switch schedule: one direction function per stage. -/
structure WrappedDeBruijnSwitchSchedule (k m : ℕ) where
  dir : WrappedDeBruijnSwitchLayer k → WrappedDeBruijnVertex k m → ZMod 2

/-- Target bit at stage `s`, the `s`-th entry of `downSchedule (k + 1)`. -/
def wrappedDeBruijnScheduleBit (k : ℕ) (s : WrappedDeBruijnSwitchLayer k) : Fin (k + 1) :=
  have h : s.val < (downSchedule (k + 1)).length :=
    by simpa [sq, length_downSchedule] using s.isLt
  (downSchedule (k + 1)).get ⟨s.val, h⟩

/-- The schedule lists exactly `(k + 1) ^ 2` target bits. -/
theorem length_wrappedDeBruijnScheduleBits (k : ℕ) :
    List.ofFn (wrappedDeBruijnScheduleBit k) = downSchedule (k + 1) := by
  apply List.ext_get
  · simp only [List.length_ofFn, sq, length_downSchedule]
  · intro n _ _
    simp [wrappedDeBruijnScheduleBit]

/-- Enough layers to run every stage once (`(k + 1) ^ 2` steps). -/
@[expose]
def wrappedDeBruijnScheduleDepth (k : ℕ) : ℕ := (k + 1) ^ 2

theorem wrappedDeBruijnScheduleDepth_eq (k : ℕ) :
    wrappedDeBruijnScheduleDepth k = (k + 1) ^ 2 := by
  dsimp [wrappedDeBruijnScheduleDepth]

theorem wrappedDeBruijnSwitchStage_lt (k t : ℕ) :
    t.min ((k + 1) ^ 2 - 1) < (k + 1) ^ 2 := by
  have hbase : 1 ≤ k + 1 := by omega
  have hsq : 1 ≤ (k + 1) ^ 2 := by
    simpa [pow_zero] using Nat.pow_le_pow_right hbase (by omega : 0 ≤ 2)
  have hpow : 0 < (k + 1) ^ 2 := by
    rw [sq]
    exact Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
  have hsub : (k + 1) ^ 2 - 1 < (k + 1) ^ 2 := Nat.sub_lt hpow one_pos
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hsub

/-- Stage index used after `t` scheduled steps (holds at the final stage once exhausted). -/
@[expose]
def wrappedDeBruijnSwitchStage (k : ℕ) (t : ℕ) : WrappedDeBruijnSwitchLayer k :=
  ⟨t.min ((k + 1) ^ 2 - 1), wrappedDeBruijnSwitchStage_lt k t⟩

/-- Word part of a vertex at a fixed layer. -/
@[expose]
def wrappedDeBruijnWordAtLayer (w : Fin (k + 1) → ZMod 2) (layer : Fin (m + 1)) :
    WrappedDeBruijnVertex k m :=
  (w, layer)

@[simp]
theorem wrappedDeBruijnWordAtLayer_fst (w : Fin (k + 1) → ZMod 2) (layer : Fin (m + 1)) :
    (wrappedDeBruijnWordAtLayer w layer).1 = w := by rfl

@[simp]
theorem wrappedDeBruijnWordAtLayer_snd (w : Fin (k + 1) → ZMod 2) (layer : Fin (m + 1)) :
    (wrappedDeBruijnWordAtLayer w layer).2 = layer := by rfl

/-- The route that follows `sched` for `t` graph steps, using stage `min t ((k + 1) ^ 2 - 1)`. -/
@[expose]
def wrappedDeBruijnScheduledRoute (sched : WrappedDeBruijnSwitchSchedule k m)
    (v : WrappedDeBruijnVertex k m) : ℕ → WrappedDeBruijnVertex k m
  | 0 => v
  | t + 1 =>
    let stage := wrappedDeBruijnSwitchStage k t
    wrappedDeBruijnSuccessor (sched.dir stage (wrappedDeBruijnScheduledRoute sched v t))
      (wrappedDeBruijnScheduledRoute sched v t)

@[simp]
theorem wrappedDeBruijnScheduledRoute_zero (sched : WrappedDeBruijnSwitchSchedule k m)
    (v : WrappedDeBruijnVertex k m) :
    wrappedDeBruijnScheduledRoute sched v 0 = v := by
  rfl

theorem wrappedDeBruijnScheduledRoute_succ (sched : WrappedDeBruijnSwitchSchedule k m)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) :
    wrappedDeBruijnScheduledRoute sched v (t + 1) =
      wrappedDeBruijnSuccessor
        (sched.dir (wrappedDeBruijnSwitchStage k t) (wrappedDeBruijnScheduledRoute sched v t))
        (wrappedDeBruijnScheduledRoute sched v t) := by
  rfl

/-- A schedule that repeats one switch setting agrees with `wrappedDeBruijnRoute` while steps stay
inside the indexed stages. -/
theorem wrappedDeBruijnScheduledRoute_eq_wrappedDeBruijnRoute
    (sched : WrappedDeBruijnSwitchSchedule k m) (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (h : ∀ s : WrappedDeBruijnSwitchLayer k, sched.dir s = dir) (v : WrappedDeBruijnVertex k m)
    (t : ℕ) :
    wrappedDeBruijnScheduledRoute sched v t = wrappedDeBruijnRoute dir v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wrappedDeBruijnScheduledRoute_succ, wrappedDeBruijnRoute, ih,
      congrFun (h (wrappedDeBruijnSwitchStage k t)) (wrappedDeBruijnRoute dir v t)]

theorem val_wrappedDeBruijnScheduledRoute_snd (sched : WrappedDeBruijnSwitchSchedule k m)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) :
    ((wrappedDeBruijnScheduledRoute sched v t).2 : ℕ) = (v.2 + t) % (m + 1) := by
  induction t with
  | zero => simp [wrappedDeBruijnScheduledRoute, Nat.mod_eq_of_lt v.2.isLt]
  | succ t ih =>
    rw [wrappedDeBruijnScheduledRoute_succ]
    simp only [wrappedDeBruijnSuccessor, Fin.val_add, ih, Fin.val_one']
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-! ### Cyclic read

One `wrappedDeBruijnWordStep` reads bit `j` from index `j - 1` (and bit `0` from
`Fin.last`). That index map is `(finRotate (k + 1)).symm`. -/

/-- Index read by one de Bruijn word step: output `j` comes from `j - 1`. -/
def wrappedDeBruijnRead (k : ℕ) : Equiv.Perm (Fin (k + 1)) :=
  (finRotate (k + 1)).symm

theorem wrappedDeBruijnRead_apply (k : ℕ) (j : Fin (k + 1)) :
    wrappedDeBruijnRead k j = j - 1 := by
  simp [wrappedDeBruijnRead, finRotate_symm_apply]

theorem wrappedDeBruijnRead_inv_apply (k : ℕ) (j : Fin (k + 1)) :
    (wrappedDeBruijnRead k).symm j = j + 1 := by
  simp [wrappedDeBruijnRead, finRotate_apply]

/-- Add `s` to a bit index, modulo `k + 1`. -/
def wrappedDeBruijnIndexShift (k s : ℕ) (j : Fin (k + 1)) : Fin (k + 1) :=
  ⟨(j.val + s) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

private theorem add_mod_succ {n a : ℕ} : (a % n + 1) % n = (a + 1) % n := by
  simp

theorem finRotate_iterate_shift (k s : ℕ) (j : Fin (k + 1)) :
    (finRotate (k + 1))^[s] j = wrappedDeBruijnIndexShift k s j := by
  apply Fin.ext
  induction s with
  | zero =>
    simp [wrappedDeBruijnIndexShift, Nat.mod_eq_of_lt j.isLt]
  | succ s ih =>
    by_cases hk : k = 0
    · subst hk
      simp [finRotate_one, wrappedDeBruijnIndexShift]
    · have h1 : 1 % (k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      have ih' : ((finRotate (k + 1))^[s] j).val = (j.val + s) % (k + 1) := by
        simpa [wrappedDeBruijnIndexShift] using ih
      rw [Function.iterate_succ_apply', finRotate_apply]
      simp only [Fin.val_add, Fin.val_one', wrappedDeBruijnIndexShift, ih', h1]
      rw [add_mod_succ, Nat.add_assoc]

theorem finRotate_pow_width (k : ℕ) : finRotate (k + 1) ^ (k + 1) = 1 := by
  ext j
  simp [Equiv.Perm.coe_pow, finRotate_iterate_shift, wrappedDeBruijnIndexShift,
    Equiv.Perm.one_apply, Nat.mod_eq_of_lt j.isLt]

/-- `k + 1` reads return every bit to itself. -/
theorem wrappedDeBruijnRead_pow_width (k : ℕ) :
    wrappedDeBruijnRead k ^ (k + 1) = 1 := by
  rw [wrappedDeBruijnRead]
  have hinv : (finRotate (k + 1)).symm = (finRotate (k + 1))⁻¹ := rfl
  rw [hinv, inv_pow, finRotate_pow_width, inv_one]

/-- `(k + 1) ^ 2` reads return every bit to itself. -/
theorem wrappedDeBruijnRead_pow_depth (k : ℕ) :
    wrappedDeBruijnRead k ^ ((k + 1) ^ 2) = 1 := by
  rw [sq, pow_mul, wrappedDeBruijnRead_pow_width, one_pow]

/-- Act on a word by permuting positions (`wordPerm σ w j = w (σ j)`). -/
def wordPerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (w : Fin (k + 1) → ZMod 2) :
    Fin (k + 1) → ZMod 2 :=
  fun j => w (σ j)

theorem wordPerm_one {k : ℕ} (w : Fin (k + 1) → ZMod 2) :
    wordPerm (1 : Equiv.Perm (Fin (k + 1))) w = w := by
  funext j
  simp [wordPerm]

theorem wordPerm_mul {k : ℕ} (σ τ : Equiv.Perm (Fin (k + 1))) (w : Fin (k + 1) → ZMod 2) :
    wordPerm σ (wordPerm τ w) = wordPerm (τ * σ) w := by
  funext j
  simp [wordPerm, Equiv.Perm.mul_apply]

theorem wordPerm_pow {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (s : ℕ) (w : Fin (k + 1) → ZMod 2) :
    (wordPerm σ)^[s] w = wordPerm (σ ^ s) w := by
  induction s generalizing w with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, wordPerm_mul, ← pow_succ]

/-- The word rotation of one de Bruijn step. -/
def wrappedDeBruijnWordRot {k : ℕ} : (Fin (k + 1) → ZMod 2) → Fin (k + 1) → ZMod 2 :=
  wordPerm (wrappedDeBruijnRead k)

/-- One layer step is rotation after a gate on the bit that leaves the word. -/
theorem wrappedDeBruijnWordStep_eq_rot_bitGate {k : ℕ}
    (h : (Fin (k + 1) → ZMod 2) → ZMod 2) (w : Fin (k + 1) → ZMod 2) :
    wrappedDeBruijnWordStep (h w) w =
      wrappedDeBruijnWordRot (bitGate (Fin.last k) h w) := by
  funext j
  have hlast : (-1 : Fin (k + 1)) = Fin.last k := by
    apply Fin.ext
    simp [Fin.coe_neg_one, Fin.val_last]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [wrappedDeBruijnWordStep, wrappedDeBruijnWordRot, wordPerm, bitGate, Function.update,
      wrappedDeBruijnRead_apply, Fin.cases_zero, hlast]
  · have hsub : (Fin.succ i : Fin (k + 1)) - 1 = i.castSucc := by
      apply Fin.ext
      simp [Fin.val_succ, Fin.val_castSucc, Fin.coe_sub_one]
    simp [wrappedDeBruijnWordStep, wrappedDeBruijnWordRot, wordPerm, bitGate, Function.update,
      wrappedDeBruijnRead_apply, Fin.cases_succ, hsub]

/-- Conjugating a bit gate by a position permutation moves the target bit. -/
theorem conjugate_bitGate_wordPerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1))
    (h : (Fin (k + 1) → ZMod 2) → ZMod 2) (w : Fin (k + 1) → ZMod 2) :
    wordPerm σ.symm (bitGate i h (wordPerm σ w)) =
      bitGate (σ i) (fun v => h (wordPerm σ v)) w := by
  funext j
  by_cases hj : j = σ i
  · simp [wordPerm, bitGate, Function.update, hj, Equiv.symm_apply_apply]
  · have hne : σ.symm j ≠ i := by
      intro hσ
      exact hj (by rw [← Equiv.apply_symm_apply σ j, hσ])
    simp [wordPerm, bitGate, Function.update, hj, hne]

/-- `s` forward reads conjugate a last-bit gate onto `(read ^ s) (Fin.last k)`. -/
theorem conjugate_bitGate_read {k : ℕ} (s : ℕ) (h : (Fin (k + 1) → ZMod 2) → ZMod 2)
    (w : Fin (k + 1) → ZMod 2) :
    wordPerm (wrappedDeBruijnRead k ^ s).symm
        (bitGate (Fin.last k) h (wordPerm (wrappedDeBruijnRead k ^ s) w)) =
      bitGate ((wrappedDeBruijnRead k ^ s) (Fin.last k))
        (fun v => h (wordPerm (wrappedDeBruijnRead k ^ s) v)) w :=
  conjugate_bitGate_wordPerm (wrappedDeBruijnRead k ^ s) (Fin.last k) h w

/-- `(read ^ s)` sends `Fin.last` to the bit of value `k - s % (k + 1)`. -/
theorem val_wrappedDeBruijnRead_pow_last (k s : ℕ) :
    ((wrappedDeBruijnRead k ^ s) (Fin.last k)).val = k - s % (k + 1) := by
  induction s with
  | zero => simp [Fin.val_last]
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, wrappedDeBruijnRead_apply]
    set j := (wrappedDeBruijnRead k ^ s) (Fin.last k)
    have hj : j.val = k - s % (k + 1) := ih
    have hlt : s % (k + 1) < k + 1 := Nat.mod_lt s (Nat.succ_pos k)
    by_cases hz : j.val = 0
    · have hr : s % (k + 1) = k := by
        have hsub : k - s % (k + 1) = 0 := by rw [← hj, hz]
        have hle : k ≤ s % (k + 1) := Nat.sub_eq_zero_iff_le.mp hsub
        exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) hle
      have hmod : (s + 1) % (k + 1) = 0 := by
        by_cases hk : k = 0
        · simp [hk, Nat.mod_one]
        · have h1 : 1 % (k + 1) = 1 :=
            Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.pos_of_ne_zero hk))
          rw [Nat.add_mod, hr, h1, Nat.mod_self]
      have hj0 : j = 0 := Fin.ext hz
      simp [hj0, hmod]
    · rw [Fin.coe_sub_one]
      split_ifs with h0
      · exact absurd (congrArg Fin.val h0) hz
      · have hne : s % (k + 1) ≠ k := fun h => hz (by rw [hj, h, Nat.sub_self])
        have hr : s % (k + 1) < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
        have hmod : (s + 1) % (k + 1) = s % (k + 1) + 1 := by
          have hsum : s % (k + 1) + 1 < k + 1 := Nat.succ_lt_succ hr
          have hpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le (s % (k + 1))) hr
          rw [Nat.add_mod, Nat.mod_eq_of_lt (Nat.succ_lt_succ hpos), Nat.mod_eq_of_lt hsum]
        rw [hj, Nat.sub_sub, hmod]

private theorem getElem_finRange_reverse {n i : ℕ} (hi : i < n) :
    ((List.finRange n).reverse)[i]'(by simpa using hi) =
      ⟨n - 1 - i, by omega⟩ := by
  rw [List.getElem_reverse]
  simp [List.getElem_finRange]

private theorem getElem_flatten_replicate {α : Type} (l : List α) (n i : ℕ) (hl : 0 < l.length)
    (hi : i < ((List.replicate n l).flatten).length) :
    ((List.replicate n l).flatten)[i] = l[i % l.length]'(Nat.mod_lt i hl) := by
  induction n generalizing i with
  | zero =>
    simp at hi
  | succ n ih =>
    have hflat : (List.replicate (n + 1) l).flatten = l ++ (List.replicate n l).flatten := by
      simp [List.replicate_succ, List.flatten_cons]
    rw [List.getElem_of_eq hflat]
    by_cases hlt : i < l.length
    · rw [List.getElem_append_left hlt]
      exact getElem_congr_idx (Nat.mod_eq_of_lt hlt).symm
    · have hle : l.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hle]
      have hi' : i - l.length < ((List.replicate n l).flatten).length := by
        have hi'' : i < (l ++ (List.replicate n l).flatten).length := by simpa [hflat] using hi
        rw [List.length_append] at hi''
        omega
      rw [ih (i - l.length) hi']
      exact getElem_congr_idx (Nat.mod_eq_sub_mod hle).symm

/-- Entry `i` of `downSchedule n` is bit `n - 1 - i % n`, one descending pass per block. -/
theorem getElem_downSchedule {n i : ℕ} (hn : 0 < n) (hi : i < n ^ 2) :
    (downSchedule n)[i]'(by simpa [length_downSchedule] using hi) =
      ⟨n - 1 - i % n, by
        have hmod : i % n < n := Nat.mod_lt i hn
        omega⟩ := by
  set block : List (Fin n) := (List.finRange n).reverse
  have hl : 0 < block.length := by simpa [block] using hn
  have hlen : block.length = n := by simp [block]
  have hds : downSchedule n = (List.replicate n block).flatten := by simp [downSchedule, block]
  rw [List.getElem_of_eq hds]
  have hi' : i < ((List.replicate n block).flatten).length := by
    rw [← hds, length_downSchedule]
    exact hi
  rw [getElem_flatten_replicate block n i hl hi']
  have hidx : i % block.length = i % n := by simp [hlen]
  rw [getElem_congr_idx hidx, getElem_finRange_reverse (Nat.mod_lt i hn)]

/-- `(read ^ i) (Fin.last k)` is stage `i` of `downSchedule (k + 1)`. -/
theorem wrappedDeBruijnRead_pow_last_eq_downSchedule (k i : ℕ) (hi : i < (k + 1) ^ 2) :
    (wrappedDeBruijnRead k ^ i) (Fin.last k) =
      (downSchedule (k + 1))[i]'(by simpa [length_downSchedule] using hi) := by
  apply Fin.ext
  rw [val_wrappedDeBruijnRead_pow_last, getElem_downSchedule (Nat.succ_pos k) hi]
  simp

/-- Word obtained by `t` de Bruijn steps whose edge bit at step `s` is `dir s` of the current
word. -/
def wrappedDeBruijnWordRoute {k : ℕ} (dir : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2)
    (w : Fin (k + 1) → ZMod 2) : ℕ → (Fin (k + 1) → ZMod 2)
  | 0 => w
  | t + 1 =>
    wrappedDeBruijnWordStep (dir t (wrappedDeBruijnWordRoute dir w t))
      (wrappedDeBruijnWordRoute dir w t)

/-- Gates `bitGate ((read ^ s) (Fin.last k)) (η s)` for `s < t`, the first gate acting first. -/
def wrappedDeBruijnPrefixGates {k : ℕ} (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) :
    ℕ → (Fin (k + 1) → ZMod 2) → Fin (k + 1) → ZMod 2
  | 0 => id
  | s + 1 =>
    bitGate ((wrappedDeBruijnRead k ^ s) (Fin.last k)) (η s) ∘ wrappedDeBruijnPrefixGates η s

/-- A last-bit gate whose control is `η` pulled back along `read ^ s` is the rotation of the
abstract gate on `(read ^ s) (Fin.last k)`. -/
theorem bitGate_last_eq_read_conjugate {k s : ℕ} (η : (Fin (k + 1) → ZMod 2) → ZMod 2)
    (w : Fin (k + 1) → ZMod 2) :
    bitGate (Fin.last k) (fun u => η (wordPerm (wrappedDeBruijnRead k ^ s).symm u))
        (wordPerm (wrappedDeBruijnRead k ^ s) w) =
      wordPerm (wrappedDeBruijnRead k ^ s)
        (bitGate ((wrappedDeBruijnRead k ^ s) (Fin.last k)) η w) := by
  let σ := wrappedDeBruijnRead k ^ s
  let hfun : (Fin (k + 1) → ZMod 2) → ZMod 2 := fun u => η (wordPerm σ.symm u)
  have hleft : σ * σ.symm = (1 : Equiv.Perm (Fin (k + 1))) := by
    ext j
    simp [Equiv.Perm.mul_apply]
  have hright : σ.symm * σ = (1 : Equiv.Perm (Fin (k + 1))) := by
    ext j
    simp [Equiv.Perm.mul_apply]
  have hconj := conjugate_bitGate_read (k := k) s hfun w
  have hctrl : (fun v => hfun (wordPerm σ v)) = η := by
    funext v
    simp [hfun, wordPerm_mul, hleft, wordPerm_one]
  have hpush := congrArg (wordPerm σ) hconj
  rw [wordPerm_mul, hright, wordPerm_one, hctrl] at hpush
  simpa [hfun, σ] using hpush

/-- After `t` steps with physical control `η s ∘ wordPerm (read ^ s)⁻¹`, the word is
`read ^ t` applied after the abstract gate product. -/
theorem wrappedDeBruijnWordRoute_eq_rot_prefix {k : ℕ}
    (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (t : ℕ) (w : Fin (k + 1) → ZMod 2) :
    wrappedDeBruijnWordRoute (fun s u => η s (wordPerm (wrappedDeBruijnRead k ^ s).symm u)) w t =
      wordPerm (wrappedDeBruijnRead k ^ t) (wrappedDeBruijnPrefixGates η t w) := by
  induction t generalizing w with
  | zero => simp [wrappedDeBruijnWordRoute, wrappedDeBruijnPrefixGates, wordPerm_one]
  | succ t ih =>
    rw [wrappedDeBruijnWordRoute, ih]
    have hstep := wrappedDeBruijnWordStep_eq_rot_bitGate
      (fun u => η t (wordPerm (wrappedDeBruijnRead k ^ t).symm u))
      (wordPerm (wrappedDeBruijnRead k ^ t) (wrappedDeBruijnPrefixGates η t w))
    rw [hstep, bitGate_last_eq_read_conjugate, wrappedDeBruijnWordRot, wordPerm_mul, pow_succ]
    rfl

/-! ### Width one: one graph step is a single-target gate -/

private theorem wrappedDeBruijnWordStep_eq_bitGate_width_one (h : (Fin 1 → ZMod 2) → ZMod 2)
    (w : Fin 1 → ZMod 2) :
    wrappedDeBruijnWordStep (k := 0) (h w) w = bitGate 0 h w := by
  funext i
  fin_cases i
  simp [wrappedDeBruijnWordStep, bitGate, Fin.cases_zero, Fin.last]

/-- Control function for a single-target gate. -/
noncomputable def bitGateControl {n : ℕ} (i : Fin n) {G : (Fin n → ZMod 2) → Fin n → ZMod 2}
    (hG : IsBitGate i G) : (Fin n → ZMod 2) → ZMod 2 :=
  Classical.choose hG

theorem bitGate_eq_of_isBitGate {n : ℕ} (i : Fin n) {G : (Fin n → ZMod 2) → Fin n → ZMod 2}
    (hG : IsBitGate i G) : G = bitGate i (bitGateControl i hG) := by
  classical
  funext w
  dsimp [bitGateControl]
  rcases Classical.choose_spec hG with ⟨_, hGeq⟩
  exact congrArg (fun f => f w) hGeq

theorem wrappedDeBruijnSuccessor_fst_eq_bitGate_width_one {m : ℕ}
    {G : (Fin 1 → ZMod 2) → Fin 1 → ZMod 2} (hG : IsBitGate 0 G) (ℓ : Fin (m + 1))
    (w : Fin 1 → ZMod 2) :
    (wrappedDeBruijnSuccessor (bitGateControl 0 hG w) (wrappedDeBruijnWordAtLayer w ℓ)).1 =
      G w := by
  rcases Classical.choose_spec hG with ⟨_, hGeq⟩
  dsimp [bitGateControl, wrappedDeBruijnSuccessor, wrappedDeBruijnWordAtLayer]
  simpa [← hGeq] using wrappedDeBruijnWordStep_eq_bitGate_width_one (Classical.choose hG) w

theorem IsBitGate_of_isGateProduct_singleton {n : ℕ} {t : Fin n}
    {G : (Fin n → ZMod 2) → Fin n → ZMod 2} (h : IsGateProduct [t] G) : IsBitGate t G := by
  cases h with
  | cons hG hNil =>
    cases hNil
    exact hG

/-- Switch direction at a vertex for a gate on bit `i`. -/
noncomputable def wrappedDeBruijnDirOfBitGate {m : ℕ} {i : Fin 1}
    {G : (Fin 1 → ZMod 2) → Fin 1 → ZMod 2} (hG : IsBitGate i G)
    (v : WrappedDeBruijnVertex 0 m) : ZMod 2 :=
  bitGateControl i hG v.1

noncomputable def wrappedDeBruijnSwitchScheduleOfBitGate {m : ℕ}
    {G : (Fin 1 → ZMod 2) → Fin 1 → ZMod 2} (hG : IsBitGate 0 G) :
    WrappedDeBruijnSwitchSchedule 0 m where
  dir := fun _ v => wrappedDeBruijnDirOfBitGate hG v

theorem wrappedDeBruijnScheduledRoute_fst_eq_bitGate_width_one {m : ℕ}
    {G : (Fin 1 → ZMod 2) → Fin 1 → ZMod 2} (hG : IsBitGate 0 G)
    (ℓ : Fin (m + 1)) (w : Fin 1 → ZMod 2) :
    (wrappedDeBruijnScheduledRoute (wrappedDeBruijnSwitchScheduleOfBitGate hG)
      (wrappedDeBruijnWordAtLayer w ℓ) 1).1 = G w := by
  rw [wrappedDeBruijnScheduledRoute_succ, wrappedDeBruijnSwitchScheduleOfBitGate]
  exact wrappedDeBruijnSuccessor_fst_eq_bitGate_width_one hG ℓ w

/-- Sources indexed by `ι`, all at layer `ℓ₀`, with injective words. -/
structure WrappedDeBruijnSources (k m : ℕ) (ι : Type*) where
  ℓ₀ : Fin (m + 1)
  src : ι → WrappedDeBruijnVertex k m
  hlayer : ∀ a, (src a).2 = ℓ₀
  hinj : Function.Injective fun a => (src a).1

noncomputable def wrappedDeBruijnSwitchSchedule_of_downSchedule_width_one (m : ℕ)
    (π : Equiv.Perm (Fin 1 → ZMod 2)) : WrappedDeBruijnSwitchSchedule 0 m :=
  let h : IsGateProduct (downSchedule 1) π := isGateProduct_downSchedule π
  have hG : IsBitGate 0 (π : (Fin 1 → ZMod 2) → Fin 1 → ZMod 2) := by
    simpa [downSchedule] using IsBitGate_of_isGateProduct_singleton h
  wrappedDeBruijnSwitchScheduleOfBitGate hG

theorem wrappedDeBruijnScheduledRoute_fst_eq_perm_width_one {m : ℕ} {ι : Type*}
    (π : Equiv.Perm (Fin 1 → ZMod 2)) (sources : WrappedDeBruijnSources 0 m ι) (a : ι) :
    (wrappedDeBruijnScheduledRoute (wrappedDeBruijnSwitchSchedule_of_downSchedule_width_one m π)
      (sources.src a) 1).1 = π (sources.src a).1 := by
  have hprod : IsGateProduct (downSchedule 1) π := by
    simpa [downSchedule] using isGateProduct_downSchedule π
  have hG : IsBitGate 0 (π : (Fin 1 → ZMod 2) → Fin 1 → ZMod 2) :=
    IsBitGate_of_isGateProduct_singleton hprod
  dsimp [wrappedDeBruijnSwitchSchedule_of_downSchedule_width_one]
  exact wrappedDeBruijnScheduledRoute_fst_eq_bitGate_width_one hG sources.ℓ₀ (sources.src a).1

/-- Gate product written by peeling the earliest gate, starting at read-power `start`. -/
private def wrappedDeBruijnPrefixFront {k : ℕ}
    (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (start len : ℕ) :
    (Fin (k + 1) → ZMod 2) → Fin (k + 1) → ZMod 2 :=
  match len with
  | 0 => id
  | len + 1 =>
    wrappedDeBruijnPrefixFront (fun i => η (i + 1)) (start + 1) len ∘
      bitGate ((wrappedDeBruijnRead k ^ start) (Fin.last k)) (η 0)

private theorem wrappedDeBruijnPrefixFront_succ_last {k : ℕ}
    (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (start t : ℕ) :
    wrappedDeBruijnPrefixFront η start (t + 1) =
      bitGate ((wrappedDeBruijnRead k ^ (start + t)) (Fin.last k)) (η t) ∘
        wrappedDeBruijnPrefixFront η start t := by
  induction t generalizing η start with
  | zero => rfl
  | succ t ih =>
    rw [wrappedDeBruijnPrefixFront, ih, Function.comp_assoc]
    conv_rhs => rw [wrappedDeBruijnPrefixFront]
    have hidx : start + 1 + t = start + (t + 1) := by omega
    simp [hidx]

private theorem wrappedDeBruijnPrefixFront_eq_prefixGates {k : ℕ}
    (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (t : ℕ) :
    wrappedDeBruijnPrefixFront η 0 t = wrappedDeBruijnPrefixGates η t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wrappedDeBruijnPrefixGates, wrappedDeBruijnPrefixFront_succ_last, ih]
    simp

/-- A gate product whose `i`-th target is `(read ^ (start + i)) (Fin.last k)` is the
front-peeled product of its controls. -/
private theorem exists_prefixFront_of_isGateProduct {k : ℕ} {ts : List (Fin (k + 1))}
    {F : (Fin (k + 1) → ZMod 2) → Fin (k + 1) → ZMod 2} (h : IsGateProduct ts F) (start : ℕ)
    (halign : ∀ i (hi : i < ts.length),
      ts[i] = (wrappedDeBruijnRead k ^ (start + i)) (Fin.last k)) :
    ∃ η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2,
      F = wrappedDeBruijnPrefixFront η start ts.length := by
  induction h generalizing start with
  | nil =>
    exact ⟨fun _ => fun _ => 0, rfl⟩
  | cons hG hF ih =>
    rename_i t ts G F
    have ht : t = (wrappedDeBruijnRead k ^ start) (Fin.last k) := by
      have h0 := halign 0 (by simp)
      simpa [List.getElem_cons_zero] using h0
    have htail : ∀ i (hi : i < ts.length),
        ts[i] = (wrappedDeBruijnRead k ^ (start + 1 + i)) (Fin.last k) := by
      intro i hi
      have hget := halign (i + 1) (by simp [hi])
      have hidx : start + (i + 1) = start + 1 + i := by omega
      simpa [List.getElem_cons_succ, hidx] using hget
    subst ht
    obtain ⟨ηtail, ih'⟩ := ih (start + 1) htail
    let target := (wrappedDeBruijnRead k ^ start) (Fin.last k)
    let η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2 := fun i =>
      match i with
      | 0 => bitGateControl target hG
      | i + 1 => ηtail i
    refine ⟨η, ?_⟩
    have hη0 : η 0 = bitGateControl target hG := rfl
    have hηs : (fun i => η (i + 1)) = ηtail := by
      funext i
      rfl
    rw [bitGate_eq_of_isBitGate target hG, ih', ← hη0, ← hηs]
    rfl

private theorem wrappedDeBruijnSwitchStage_val_of_lt {k t : ℕ} (ht : t < (k + 1) ^ 2) :
    (wrappedDeBruijnSwitchStage k t).val = t := by
  simp [wrappedDeBruijnSwitchStage, Nat.min_eq_left (Nat.le_sub_one_of_lt ht)]

private theorem scheduledRoute_fst_eq_wordRoute {k m : ℕ}
    (η : ℕ → (Fin (k + 1) → ZMod 2) → ZMod 2) (sched : WrappedDeBruijnSwitchSchedule k m)
    (hdir : ∀ (s : WrappedDeBruijnSwitchLayer k) (v : WrappedDeBruijnVertex k m),
      sched.dir s v = η s.val (wordPerm (wrappedDeBruijnRead k ^ s.val).symm v.1))
    (v : WrappedDeBruijnVertex k m) (t : ℕ) (ht : t ≤ (k + 1) ^ 2) :
    (wrappedDeBruijnScheduledRoute sched v t).1 =
      wrappedDeBruijnWordRoute
        (fun s u => η s (wordPerm (wrappedDeBruijnRead k ^ s).symm u)) v.1 t := by
  induction t with
  | zero => simp [wrappedDeBruijnScheduledRoute, wrappedDeBruijnWordRoute]
  | succ t ih =>
    have ht' : t ≤ (k + 1) ^ 2 := Nat.le_trans (Nat.le_succ t) ht
    have hlt : t < (k + 1) ^ 2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
    rw [wrappedDeBruijnScheduledRoute_succ, wrappedDeBruijnSuccessor, wrappedDeBruijnWordRoute,
      hdir, wrappedDeBruijnSwitchStage_val_of_lt hlt, ih ht']

/-- Every permutation of `(k + 1)`-bit words is the word component of a scheduled route of
length `(k + 1) ^ 2` on the wrapped de Bruijn graph. -/
theorem exists_wrappedDeBruijnSwitchSchedule_routing {k m : ℕ}
    (π : Equiv.Perm (Fin (k + 1) → ZMod 2)) (v : WrappedDeBruijnVertex k m) :
    ∃ sched : WrappedDeBruijnSwitchSchedule k m,
      (wrappedDeBruijnScheduledRoute sched v ((k + 1) ^ 2)).1 = π v.1 := by
  have h : IsGateProduct (downSchedule (k + 1)) (π : (Fin (k + 1) → ZMod 2) → _) :=
    isGateProduct_downSchedule π
  have halign : ∀ i (hi : i < (downSchedule (k + 1)).length),
      (downSchedule (k + 1))[i] =
        (wrappedDeBruijnRead k ^ (0 + i)) (Fin.last k) := by
    intro i hi
    have hi' : i < (k + 1) ^ 2 := by simpa [length_downSchedule] using hi
    simpa [Nat.zero_add] using (wrappedDeBruijnRead_pow_last_eq_downSchedule k i hi').symm
  obtain ⟨η, hfront⟩ := exists_prefixFront_of_isGateProduct h 0 halign
  have hprod : (π : (Fin (k + 1) → ZMod 2) → Fin (k + 1) → ZMod 2) =
      wrappedDeBruijnPrefixGates η (downSchedule (k + 1)).length := by
    rw [hfront, wrappedDeBruijnPrefixFront_eq_prefixGates]
  let sched : WrappedDeBruijnSwitchSchedule k m :=
    { dir := fun stage vertex =>
        η stage.val (wordPerm (wrappedDeBruijnRead k ^ stage.val).symm vertex.1) }
  refine ⟨sched, ?_⟩
  have hdir : ∀ (s : WrappedDeBruijnSwitchLayer k) (vertex : WrappedDeBruijnVertex k m),
      sched.dir s vertex =
        η s.val (wordPerm (wrappedDeBruijnRead k ^ s.val).symm vertex.1) := by
    intro s vertex
    rfl
  rw [scheduledRoute_fst_eq_wordRoute η sched hdir v _ (le_refl _),
    wrappedDeBruijnWordRoute_eq_rot_prefix, wrappedDeBruijnRead_pow_depth, wordPerm_one]
  have hlen : (downSchedule (k + 1)).length = (k + 1) ^ 2 := length_downSchedule _
  rw [← hlen]
  exact (congrFun hprod v.1).symm

/-- Every width-one permutation is one scheduled step from `downSchedule 1`. -/
theorem exists_wrappedDeBruijnSwitchSchedule_routing_width_one {m : ℕ} {ι : Type*}
    (π : Equiv.Perm (Fin 1 → ZMod 2)) (sources : WrappedDeBruijnSources 0 m ι) (a : ι) :
    ∃ sched : WrappedDeBruijnSwitchSchedule 0 m,
      (wrappedDeBruijnScheduledRoute sched (sources.src a) 1).1 = π (sources.src a).1 := by
  simpa using exists_wrappedDeBruijnSwitchSchedule_routing π (sources.src a)

/-- With no wires, every coloring satisfies the wire instance. -/
theorem exists_wrappedDeBruijnWireColoring_of_schedule_routing_width_one {A : Type*}
    {m : ℕ} (val : WrappedDeBruijnVertex 0 m → A) :
    ∃ color : WrappedDeBruijnVertex 0 m → A,
      color = val ∧
        ∀ v, (wrappedDeBruijnWireInstance A 0 m fun _ => none).Valid color v := by
  refine ⟨val, rfl, ?_⟩
  intro v
  exact valid_wrappedDeBruijnWireInstance_iff.mpr fun d hd => absurd hd (by simp)

end Cslib.PCP
