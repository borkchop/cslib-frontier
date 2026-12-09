/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijnSwitchSchedule

/-! Checked clients for layered switch schedules on the wrapped de Bruijn graph. -/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPWrappedDeBruijnSwitchSchedule

open Cslib Cslib.PCP

abbrev V := WrappedDeBruijnVertex 0 1

example : wrappedDeBruijnScheduleDepth 0 = 1 := by decide

def swap : Equiv.Perm (Fin 1 → ZMod 2) :=
  Equiv.swap (![0] : Fin 1 → ZMod 2) (![1] : Fin 1 → ZMod 2)

def sources : WrappedDeBruijnSources 0 1 Bool where
  ℓ₀ := 0
  src b := (![if b then 1 else 0], 0)
  hlayer := fun _ => rfl
  hinj a b h := by
    have h0 := congrArg (fun w => w 0) h
    cases a <;> cases b <;> simp at h0 ⊢

example :
    (wrappedDeBruijnScheduledRoute (wrappedDeBruijnSwitchSchedule_of_downSchedule_width_one 1 swap)
      (sources.src false) 1).1 = ![1] := by
  rw [wrappedDeBruijnScheduledRoute_fst_eq_perm_width_one swap sources false]
  dsimp [sources, swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rfl

example :
    ∃ sched : WrappedDeBruijnSwitchSchedule 0 1,
      (wrappedDeBruijnScheduledRoute sched (sources.src true) 1).1 = ![0] := by
  refine exists_wrappedDeBruijnSwitchSchedule_routing_width_one swap sources true

example : ∃ color : V → Bool, color = (fun (v : V) => v.1 0 = 0) ∧
    ∀ v, (wrappedDeBruijnWireInstance Bool 0 1 fun _ => none).Valid color v := by
  obtain ⟨color, hc, hvalid⟩ :=
    exists_wrappedDeBruijnWireColoring_of_schedule_routing_width_one (A := Bool) (m := 1)
      (val := fun v => v.1 0 = 0)
  exact ⟨color, hc, hvalid⟩

end CslibFrontierTests.PCPWrappedDeBruijnSwitchSchedule

