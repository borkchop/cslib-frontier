/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Satisfiable
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Size

/-!
# The quasilinear formula of a linear-time machine

For a machine running in at most `C n + C` steps, the formula over the linear-time layout
`linLayout k State C n` is satisfiable exactly when the machine accepts
(`Layout.sat_iff_accepts_linLayout`), and it has `n · polylog n` variables and clauses
(`Layout.size_linLayout`).
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing

namespace Layout

variable {k : ℕ} {State : Type} [Fintype State] {ntm : MultiTapeNTM k Bool State}
  {x : List Bool}

/-- The linear-time layout has room for the input in the binary input head. -/
theorem linLayout_room {C : ℕ} (hC : 1 ≤ C) :
    x.length + 2 < 2 ^ (linLayout k State C x.length).I ∧
      x.length + 2 ≤ (linLayout k State C x.length).N := by
  have hN := n_add_two_le_N_linLayout (k := k) (State := State) (n := x.length) hC
  refine ⟨?_, hN⟩
  change x.length + 2 < 2 ^ ((linLayout k State C x.length).τ + 2)
  have : 2 ^ ((linLayout k State C x.length).τ + 2) = 4 * (linLayout k State C x.length).N := by
    change 2 ^ ((linLayout k State C x.length).τ + 2) = 4 * 2 ^ (linLayout k State C x.length).τ
    rw [pow_add]; ring
  omega

/-- **The linear-time formula is satisfiable exactly when the machine accepts**, for a machine
running in at most `C n + C` steps. -/
theorem sat_iff_accepts_linLayout {C T : ℕ} (hC : 1 ≤ C) (hT : ntm.RunsInTime x T)
    (hTC : T ≤ C * x.length + C) :
    (∃ σ : ℕ → Bool, (linLayout k State C x.length).Sat (machineData ntm) x σ) ↔
      ntm.Accepts x := by
  have he : linLayout k State C x.length =
      layoutT k State x.length (Nat.clog 2 (C * x.length + C)) := rfl
  have hroom := linLayout_room (k := k) (State := State) (x := x) hC
  have hlt := lt_N_linLayout (k := k) (State := State) hTC
  rw [he] at hroom hlt ⊢
  exact sat_iff_accepts hroom.1 hroom.2 hT hlt

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
