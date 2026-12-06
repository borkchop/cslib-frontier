/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.FixedWidth
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.LinearLayout
public import CslibFrontier.Computability.Complexity.Problems.SAT
import Mathlib.Data.Nat.Size

/-!
# The fixed-width formula of a linear-time machine

For a machine running in at most `C n + C` steps, `Layout.linFormulaFW` is the fixed-width formula
of the linear-time layout. It is satisfiable exactly when the machine accepts, and its encoding has
at most `K (n + 1) (log n + 1) ^ 6` bits (`Layout.linFormulaFW_spec`). This is the size half of a
quasi-linear reduction to SAT (T1); the time to write the formula is a separate statement.

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.linFormulaFW`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.linFormulaFW_spec`.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Cslib.Logic.PL Cslib.Encoding

namespace Layout

variable {k : ℕ} {State : Type} [Fintype State]

/-- The fixed-width formula of the linear-time layout of `ntm` on the input `x`. -/
@[expose] noncomputable def linFormulaFW (ntm : MultiTapeNTM k Bool State) (C : ℕ)
    (x : List Bool) : CNF ℕ :=
  (linLayout k State C x.length).formulaFW (machineData ntm) x

/-- A power of two rounding up `X` is at most `2 X + 1`. -/
private theorem two_pow_clog_le_succ (X : ℕ) : 2 ^ Nat.clog 2 X ≤ 2 * X + 1 := by
  rcases Nat.lt_or_ge X 2 with hX | hX
  · rw [Nat.clog_of_right_le_one (by omega)]; omega
  · have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
    have h2 := Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
    have h3 : Nat.clog 2 X ≤ Nat.log 2 X + 1 := Nat.clog_le_of_le_pow h1.le
    calc 2 ^ Nat.clog 2 X ≤ 2 ^ (Nat.log 2 X + 1) := Nat.pow_le_pow_right (by norm_num) h3
      _ = 2 * 2 ^ Nat.log 2 X := by rw [pow_succ]; ring
      _ ≤ 2 * X + 1 := by omega

/-- `n · polylog n` with exponent `5` is below `2 ^ (size D + 6 size n)`. -/
private theorem le_two_pow_of_le_polylog {D n X : ℕ}
    (hX : X ≤ D * (n + 1) * (Nat.clog 2 (n + 1) + 1) ^ 5) :
    X ≤ 2 ^ (Nat.size D + 6 * Nat.size n) := by
  have hn : n + 1 ≤ 2 ^ Nat.size n := Nat.lt_size_self n
  have hc : Nat.clog 2 (n + 1) + 1 ≤ 2 ^ Nat.size n := by
    have h1 : Nat.clog 2 (n + 1) ≤ Nat.size n := Nat.clog_le_of_le_pow hn
    have h2 := Nat.lt_two_pow_self (n := Nat.size n)
    omega
  have hD : D ≤ 2 ^ Nat.size D := (Nat.lt_size_self D).le
  calc X ≤ D * (n + 1) * (Nat.clog 2 (n + 1) + 1) ^ 5 := hX
    _ ≤ 2 ^ Nat.size D * 2 ^ Nat.size n * (2 ^ Nat.size n) ^ 5 :=
        Nat.mul_le_mul (Nat.mul_le_mul hD hn) (Nat.pow_le_pow_left hc 5)
    _ = 2 ^ (Nat.size D + 6 * Nat.size n) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf

/-- The arithmetic closing the size bound. -/
private theorem size_arith {D s n P V Z : ℕ} (hZ : Z ≤ D * ((n + 1) * (s + 1) ^ 5))
    (hP : P ≤ 2 * Z + 1) (hV : V ≤ Nat.size D + 6 * s) :
    P * (2 * (3 * (4 * V + 9)) + 1) ≤
      (2 * D + 1) * (24 * Nat.size D + 199) * (n + 1) * (s + 1) ^ 6 := by
  set A := (n + 1) * (s + 1) ^ 5 with hA
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : P ≤ (2 * D + 1) * A := by nlinarith
  have h2 : 2 * (3 * (4 * V + 9)) + 1 ≤ (24 * Nat.size D + 199) * (s + 1) := by nlinarith
  calc P * (2 * (3 * (4 * V + 9)) + 1)
        ≤ ((2 * D + 1) * A) * ((24 * Nat.size D + 199) * (s + 1)) := Nat.mul_le_mul h1 h2
    _ = (2 * D + 1) * (24 * Nat.size D + 199) * (n + 1) * (s + 1) ^ 6 := by rw [hA]; ring

/-- **T1 for the linear-time layout.** For a machine running in at most `C n + C` steps on every
input, the fixed-width formula of the linear-time layout is satisfiable exactly when the machine
accepts, and its encoding has at most `K (n + 1) (log n + 1) ^ 6` bits. -/
theorem linFormulaFW_spec (ntm : MultiTapeNTM k Bool State) {C : ℕ} (hC : 1 ≤ C)
    (hrun : ∀ x, ntm.RunsInTime x (C * x.length + C)) :
    ∃ K, ∀ x, (ntm.Accepts x ↔ linFormulaFW ntm C x ∈ Complexity.SAT) ∧
      (Complexity.encCNF (linFormulaFW ntm C x)).length ≤
        K * (x.length + 1) * (Nat.size x.length + 1) ^ 6 := by
  obtain ⟨D, hD⟩ := size_linLayout (k := k) (State := State) C (machineData ntm).pairs.length hC
  refine ⟨(2 * D + 1) * (24 * Nat.size D + 199), fun x => ⟨?_, ?_⟩⟩
  · have hfits : (machineData ntm).Fits (linLayout k State C x.length) :=
      machineData_fits ntm x.length (Nat.clog 2 (C * x.length + C))
    change _ ↔ (linFormulaFW ntm C x).Satisfiable
    rw [linFormulaFW, satisfiable_formulaFW_iff _ _ _ hfits]
    exact (sat_iff_accepts_linLayout hC (hrun x) le_rfl).symm
  · have hfits : (machineData ntm).Fits (linLayout k State C x.length) :=
      machineData_fits ntm x.length (Nat.clog 2 (C * x.length + C))
    change (encCNFOver encNat (linFormulaFW ntm C x)).length ≤ _
    rw [linFormulaFW, length_encCNFOver_formulaFW _ _ _ hfits]
    set L := linLayout k State C x.length
    set R := (machineData ntm).pairs.length
    obtain ⟨hY, hX⟩ := hD x.length
    have hc : Nat.clog 2 (x.length + 1) ≤ Nat.size x.length :=
      Nat.clog_le_of_le_pow (Nat.lt_size_self x.length)
    have hpow : (Nat.clog 2 (x.length + 1) + 1) ^ 5 ≤ (Nat.size x.length + 1) ^ 5 :=
      Nat.pow_le_pow_left (by omega) 5
    have hZ : 36 * L.MAXI * L.G R ≤ D * ((x.length + 1) * (Nat.size x.length + 1) ^ 5) :=
      hY.trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpow)
    have hP : 2 ^ L.addressBits R ≤
        2 * (D * ((x.length + 1) * (Nat.size x.length + 1) ^ 5)) + 1 :=
      (two_pow_clog_le_succ _).trans (by omega)
    have hV : L.variableBits R ≤ Nat.size D + 6 * Nat.size x.length :=
      Nat.clog_le_of_le_pow (le_two_pow_of_le_polylog hX)
    exact size_arith le_rfl hP hV

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
