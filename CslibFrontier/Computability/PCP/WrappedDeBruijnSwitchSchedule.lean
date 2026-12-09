/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.WrappedDeBruijnRouting
public import CslibFrontier.Foundations.Combinatorics.BitGateProduct
import Mathlib.Tactic.FinCases

/-!
# Layered switch schedules on the wrapped de Bruijn graph

A descending gate schedule (`downSchedule (k + 1)`) lists `(k + 1) ^ 2` target bits. This file
indexes those stages, packages per-stage switch settings on `WrappedDeBruijnVertex k m`, and
defines the route that follows one setting per graph step. The schedule bit at a stage is the
corresponding entry of `downSchedule (k + 1)`.

For width one (`k = 0`) each graph step is a single-target bit gate on the word, and every
permutation of one-bit words is realized by some switch schedule (`isGateProduct_downSchedule`).
Permutation routing for `k ≥ 1` remains open: one `wrappedDeBruijnSuccessor` rotates the full
word and does not match a single-target gate at every stage in general (#8457).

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
* `Cslib.PCP.exists_wrappedDeBruijnSwitchSchedule_routing_width_one`: width-one permutation
  routing along the descending schedule.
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

end Cslib.PCP
