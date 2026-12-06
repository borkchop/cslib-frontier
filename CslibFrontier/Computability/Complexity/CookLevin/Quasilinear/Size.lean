/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Clause

/-!
# The size of the clause indices and variables of the quasilinear formula

The clause indices and the variables of the quasilinear formula are written with
`Layout.addressBits` and `Layout.variableBits` bits. Every quantity of the layout is `2 ^ n`
times a polynomial in `n` (the number of records is `2 ^ (n + κ + 1)`, the other parameters are
polynomial in `n`), so both numbers of bits are `n + O (log n)`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Layout.exists_addressBits_le`: the clause indices
  take `n + 5 log (n + 2) + c` bits.
* `Cslib.Complexity.CookLevin.Quasilinear.Layout.exists_variableBits_le`: the variables take
  `n + 5 log (n + 2) + c` bits.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.BitonicSort

/-- The number of layers of the sorting network on `2 ^ τ` positions is at most `(τ + 1) ^ 2`. -/
private theorem schedule_length_le (τ : ℕ) : (schedule τ).length ≤ (τ + 1) ^ 2 := by
  induction τ with
  | zero => simp [schedule]
  | succ τ ih =>
    rw [schedule_succ, List.length_append]
    have h : (mergeLayers (τ + 1) (τ + 1)).length = τ + 1 := by simp [mergeLayers]
    rw [h]
    linarith

/-- A number below `2 ^ n * (D * (n + 2) ^ d)` takes `n + d log (n + 2) + D + d` bits. -/
private theorem clog_le_of_le_mul (D d n x : ℕ) (h : x ≤ 2 ^ n * (D * (n + 2) ^ d)) :
    Nat.clog 2 x ≤ n + d * Nat.log 2 (n + 2) + (D + d) := by
  have h1 : D < 2 ^ D := Nat.lt_two_pow_self
  have h2 : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : (n + 2) ^ d ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d := Nat.pow_le_pow_left h2.le d
  have h4 : x ≤ 2 ^ (n + d * Nat.log 2 (n + 2) + (D + d)) := by
    calc x ≤ 2 ^ n * (D * (n + 2) ^ d) := h
      _ ≤ 2 ^ n * (2 ^ D * (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d) :=
        Nat.mul_le_mul le_rfl (Nat.mul_le_mul h1.le h3)
      _ = 2 ^ (n + D + (Nat.log 2 (n + 2) + 1) * d) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num)
        (by linarith)
  exact Nat.clog_le_of_le_pow h4

namespace Layout

/-- The common facts on the widths: each is at most `q = B * (τ + 2)`. -/
private theorem widths_le (Λ : Layout) {B q : ℕ} (hB : B = Λ.S + 8 * Λ.k + 10)
    (hq : q = B * (Λ.τ + 2)) :
    Λ.τ + 1 + 1 ≤ q ∧ Λ.W ≤ q ∧ Λ.I + 4 + Λ.τ + 2 ≤ q ∧ Λ.C ≤ q ∧ Λ.P + 1 ≤ q ∧ Λ.S ≤ q ∧
      0 < q := by
  have hBt : 10 * Λ.τ ≤ B * Λ.τ := Nat.mul_le_mul_right _ (by omega)
  have hqe : q = B * Λ.τ + 2 * B := by rw [hq]; ring
  refine ⟨by omega, by change Λ.τ + 2 ≤ q; omega, by change Λ.τ + 2 + 4 + Λ.τ + 2 ≤ q; omega,
    by change Λ.S + 8 + 8 * Λ.k ≤ q; omega,
    by change Λ.τ + (Λ.τ + 2) + 4 + 1 ≤ q; omega, by omega, by omega⟩

/-- The first fresh variable is below `24 (k + 4) N q ^ 3`. -/
private theorem AUX_le (Λ : Layout) {B q : ℕ} (hB : B = Λ.S + 8 * Λ.k + 10)
    (hq : q = B * (Λ.τ + 2)) : Λ.AUX ≤ Λ.N * (24 * (Λ.k + 4) * q ^ 3) := by
  obtain ⟨hτq, hWq, hIq, hCq, hPq, -, hq1⟩ := widths_le Λ hB hq
  have hN1 : 0 < Λ.N := Nat.two_pow_pos _
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq1
  have hq3 : q ≤ q ^ 3 := by
    simpa using Nat.pow_le_pow_right hq1 (show 1 ≤ 3 by norm_num)
  have hLq : Λ.L ≤ q ^ 2 :=
    (schedule_length_le Λ.τ).trans (Nat.pow_le_pow_left (by omega) 2)
  have hRB : Λ.RB ≤ (Λ.k + 2) * q := by
    have h := Nat.mul_le_mul_left Λ.k hWq
    change Λ.C + Λ.I + Λ.k * Λ.W ≤ _
    have : Λ.I ≤ q := by omega
    nlinarith
  have hkL : Λ.k * Λ.L + 1 ≤ (Λ.k + 2) * q ^ 2 := by
    have h := Nat.mul_le_mul_left Λ.k hLq
    nlinarith
  have hLI : Λ.LI + 1 ≤ 2 * q ^ 2 := by
    have := (schedule_length_le Λ.sbI).trans (Nat.pow_le_pow_left (show Λ.sbI + 1 ≤ q by
      change Λ.τ + 1 + 1 ≤ q; omega) 2)
    change (schedule Λ.sbI).length + 1 ≤ _
    omega
  have hPIq : Λ.PI + 1 ≤ q := by change Λ.τ + 1 + Λ.I + 4 + 1 ≤ q; omega
  have hNI : Λ.NI = 2 * Λ.N := by change 2 ^ (Λ.τ + 1) = 2 * 2 ^ Λ.τ; ring
  have hinner : Λ.inner ≤ Λ.N * (2 * (Λ.k + 4) * q ^ 3) := by
    have h1 : Λ.inner ≤ Λ.N * ((Λ.k + 2) * q) + ((Λ.k + 2) * q ^ 2) * Λ.N * q +
        (2 * q ^ 2) * (2 * Λ.N) * q := by
      change Λ.N * Λ.RB + (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) +
        (Λ.LI + 1) * Λ.NI * (Λ.PI + 1) ≤ _
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hRB)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hkL) hPq))
        (Nat.mul_le_mul (Nat.mul_le_mul hLI hNI.le) hPIq)
    nlinarith [Nat.mul_le_mul_left (Λ.N * (Λ.k + 2)) hq3]
  have hpos : 0 < Λ.N * ((Λ.k + 4) * q ^ 3) :=
    Nat.mul_pos hN1 (Nat.mul_pos (by omega) (Nat.pow_pos hq1))
  change 8 * Λ.inner + 8 ≤ _
  nlinarith

/-- The bounds on `MAXI`, `A R` and `G R` in terms of `q`. -/
private theorem MAXI_A_G_le (Λ : Layout) (R : ℕ) {B q : ℕ} (hB : B = Λ.S + 8 * Λ.k + 10)
    (hq : q = B * (Λ.τ + 2)) :
    Λ.MAXI ≤ 6 * Λ.N * (Λ.k + 2) * q ^ 4 ∧ Λ.A R ≤ (2 * Λ.k + 5 * R + 68) * q ∧
      Λ.G R ≤ (2 * Λ.k + 5 * R + 76) * q := by
  obtain ⟨hτq, hWq, hIq, hCq, hPq, hSq, hq1⟩ := widths_le Λ hB hq
  have hA : Λ.A R ≤ (2 * Λ.k + 5 * R + 68) * q := by
    have h1 := Nat.mul_le_mul_left Λ.k hWq
    have h2 := Nat.mul_le_mul_right R hCq
    have h3 : R ≤ R * q := Nat.le_mul_of_pos_right R hq1
    have h4 : Λ.PI ≤ q := by change Λ.τ + 1 + Λ.I + 4 ≤ q; omega
    have h5 : Λ.I ≤ q := by omega
    change 2 * (Λ.S + Λ.I + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 13 * Λ.I + 4 + 5 * Λ.PI +
      2 * Λ.I + 2 + 9 * Λ.W + 5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 ≤ _
    nlinarith
  refine ⟨?_, hA, by change Λ.A R + 8 ≤ _; nlinarith⟩
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq1
  have hLI : Λ.LI + 1 ≤ 2 * q ^ 2 := by
    have := (schedule_length_le Λ.sbI).trans (Nat.pow_le_pow_left (show Λ.sbI + 1 ≤ q by
      change Λ.τ + 1 + 1 ≤ q; omega) 2)
    change (schedule Λ.sbI).length + 1 ≤ _
    omega
  have hPIq : Λ.PI + 1 ≤ q := by change Λ.τ + 1 + Λ.I + 4 + 1 ≤ q; omega
  have hq34 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right hq1 (by norm_num)
  calc Λ.MAXI ≤ 3 * Λ.N * (Λ.k + 2) * (2 * q ^ 2) * q := by
        change 3 * Λ.N * (Λ.k + 1) * (Λ.LI + 1) * (Λ.PI + 1) ≤ _
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) hLI) hPIq
    _ = 6 * Λ.N * (Λ.k + 2) * q ^ 3 := by ring
    _ ≤ 6 * Λ.N * (Λ.k + 2) * q ^ 4 := Nat.mul_le_mul_left _ hq34

/-- The constant of the size bound, for `k` tapes and `R` allowed pairs. -/
def sizeConst (k R : ℕ) : ℕ :=
  216 * (k + 2) * (2 * k + 5 * R + 76) + 24 * (k + 4) + 54 * (k + 2) * (2 * k + 5 * R + 68) + 1

/-- **The size of the formula in terms of the time bits.** Both counted quantities are at most
`N · sizeConst k R · (S + 8 k + 10) ^ 5 · (τ + 2) ^ 5`. -/
theorem size_le_tau (Λ : Layout) (R : ℕ) :
    36 * Λ.MAXI * Λ.G R ≤ Λ.N * (sizeConst Λ.k R * (Λ.S + 8 * Λ.k + 10) ^ 5 * (Λ.τ + 2) ^ 5) ∧
      Λ.AUX + 9 * Λ.MAXI * Λ.A R + 1 ≤
        Λ.N * (sizeConst Λ.k R * (Λ.S + 8 * Λ.k + 10) ^ 5 * (Λ.τ + 2) ^ 5) := by
  obtain ⟨B, hB⟩ : ∃ B, B = Λ.S + 8 * Λ.k + 10 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = B * (Λ.τ + 2) := ⟨_, rfl⟩
  have hq1 := (widths_le Λ hB hq).2.2.2.2.2.2
  have hq35 : q ^ 3 ≤ q ^ 5 := Nat.pow_le_pow_right hq1 (by norm_num)
  have hAUX := AUX_le Λ hB hq
  obtain ⟨hMAXI, hA, hG⟩ := MAXI_A_G_le Λ R hB hq
  have hpos5 : 0 < Λ.N * q ^ 5 := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hq1)
  have hfin : Λ.N * (sizeConst Λ.k R * (Λ.S + 8 * Λ.k + 10) ^ 5 * (Λ.τ + 2) ^ 5) =
      Λ.N * q ^ 5 * sizeConst Λ.k R := by rw [hq, hB]; ring
  rw [hfin]
  unfold sizeConst
  constructor
  · calc 36 * Λ.MAXI * Λ.G R ≤ 36 * (6 * Λ.N * (Λ.k + 2) * q ^ 4) *
          ((2 * Λ.k + 5 * R + 76) * q) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hMAXI) hG
      _ = Λ.N * q ^ 5 * (216 * (Λ.k + 2) * (2 * Λ.k + 5 * R + 76)) := by ring
      _ ≤ _ := Nat.mul_le_mul le_rfl (by omega)
  · have e1 : Λ.N * (24 * (Λ.k + 4) * q ^ 3) ≤ Λ.N * q ^ 5 * (24 * (Λ.k + 4)) := by
      nlinarith [Nat.mul_le_mul_left (Λ.N * (24 * (Λ.k + 4))) hq35]
    have e2 : 9 * Λ.MAXI * Λ.A R ≤
        Λ.N * q ^ 5 * (54 * (Λ.k + 2) * (2 * Λ.k + 5 * R + 68)) := by
      calc 9 * Λ.MAXI * Λ.A R ≤ 9 * (6 * Λ.N * (Λ.k + 2) * q ^ 4) *
            ((2 * Λ.k + 5 * R + 68) * q) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hMAXI) hA
        _ = _ := by ring
    calc Λ.AUX + 9 * Λ.MAXI * Λ.A R + 1 ≤ Λ.N * q ^ 5 * (24 * (Λ.k + 4)) +
          Λ.N * q ^ 5 * (54 * (Λ.k + 2) * (2 * Λ.k + 5 * R + 68)) + Λ.N * q ^ 5 * 1 := by
          nlinarith [hAUX.trans e1]
      _ = Λ.N * q ^ 5 * (24 * (Λ.k + 4) + 54 * (Λ.k + 2) * (2 * Λ.k + 5 * R + 68) + 1) := by
          ring
      _ ≤ _ := Nat.mul_le_mul le_rfl (by omega)

/-- Both counted quantities are below `2 ^ n` times a constant times `(n + 2) ^ 5`. -/
private theorem exists_bounds (k S κ R : ℕ) : ∃ D : ℕ, ∀ n : ℕ,
    36 * (Layout.mk k S n (n + κ)).MAXI * (Layout.mk k S n (n + κ)).G R ≤
      2 ^ n * (D * (n + 2) ^ 5) ∧
    (Layout.mk k S n (n + κ)).AUX +
        9 * (Layout.mk k S n (n + κ)).MAXI * (Layout.mk k S n (n + κ)).A R + 1 ≤
      2 ^ n * (D * (n + 2) ^ 5) := by
  refine ⟨2 ^ (κ + 1) * (sizeConst k R * (S + 8 * k + 10) ^ 5 * (κ + 3) ^ 5), fun n => ?_⟩
  have h := size_le_tau (Layout.mk k S n (n + κ)) R
  have hN : (Layout.mk k S n (n + κ)).N = 2 ^ n * 2 ^ (κ + 1) := by
    change 2 ^ (n + κ + 1) = 2 ^ n * 2 ^ (κ + 1)
    rw [← pow_add, Nat.add_assoc]
  have hτ : (Layout.mk k S n (n + κ)).τ = n + κ + 1 := rfl
  have hk : (Layout.mk k S n (n + κ)).k = k := rfl
  have hS : (Layout.mk k S n (n + κ)).S = S := rfl
  rw [hN, hτ, hk, hS] at h
  have h5 : (n + κ + 1 + 2) ^ 5 ≤ (κ + 3) ^ 5 * (n + 2) ^ 5 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by ring_nf; omega) 5
  generalize sizeConst k R * (S + 8 * k + 10) ^ 5 = c at h ⊢
  have hle : 2 ^ n * 2 ^ (κ + 1) * (c * (n + κ + 1 + 2) ^ 5) ≤
      2 ^ n * (2 ^ (κ + 1) * (c * (κ + 3) ^ 5) * (n + 2) ^ 5) := by
    calc 2 ^ n * 2 ^ (κ + 1) * (c * (n + κ + 1 + 2) ^ 5)
        ≤ 2 ^ n * 2 ^ (κ + 1) * (c * ((κ + 3) ^ 5 * (n + 2) ^ 5)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
      _ = _ := by ring
  exact ⟨h.1.trans hle, h.2.trans hle⟩

/-! ### The linear-time layout -/

/-- The linear-time layout: enough time bits for `C * n + C` steps, `τ₀ = ⌈log₂ (C n + C)⌉`. -/
@[expose] def linLayout (k : ℕ) (State : Type) [Fintype State] (C n : ℕ) : Layout :=
  ⟨k, stWidth State, n, Nat.clog 2 (C * n + C)⟩

variable {k : ℕ} {State : Type} [Fintype State]

/-- **A run of at most `C n + C` steps fits in the linear-time layout.** -/
theorem lt_N_linLayout {C n T : ℕ} (hT : T ≤ C * n + C) : T < (linLayout k State C n).N := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (C * n + C)
  have h0 := Nat.two_pow_pos (Nat.clog 2 (C * n + C))
  change T < 2 ^ (Nat.clog 2 (C * n + C) + 1)
  rw [pow_succ]
  omega

/-- The linear-time layout has room for the input and its two end cells. -/
theorem n_add_two_le_N_linLayout {C n : ℕ} (hC : 1 ≤ C) : n + 2 ≤ (linLayout k State C n).N := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (C * n + C)
  have hn : n ≤ C * n := Nat.le_mul_of_pos_left n hC
  change n + 2 ≤ 2 ^ (Nat.clog 2 (C * n + C) + 1)
  rw [pow_succ]
  omega

/-- A power of two rounding up `X ≥ 1` is at most `2 X`. -/
private theorem two_pow_clog_le {X : ℕ} (hX : 1 ≤ X) : 2 ^ Nat.clog 2 X ≤ 2 * X := by
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
  have h2 := Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  have h3 : Nat.clog 2 X ≤ Nat.log 2 X + 1 := Nat.clog_le_of_le_pow h1.le
  calc 2 ^ Nat.clog 2 X ≤ 2 ^ (Nat.log 2 X + 1) := Nat.pow_le_pow_right (by norm_num) h3
    _ = 2 * 2 ^ Nat.log 2 X := by rw [pow_succ]; ring
    _ ≤ 2 * X := by omega

/-- The time bits of the linear-time layout are `log₂ n` plus a constant. -/
private theorem tau_linLayout_le {C n : ℕ} :
    (linLayout k State C n).τ + 2 ≤ Nat.clog 2 (n + 1) + (Nat.clog 2 C + 3) := by
  have h : C * n + C ≤ 2 ^ (Nat.clog 2 C + Nat.clog 2 (n + 1)) := by
    rw [pow_add, show C * n + C = C * (n + 1) by ring]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) _) (Nat.le_pow_clog (by norm_num) _)
  have := Nat.clog_le_of_le_pow h
  change Nat.clog 2 (C * n + C) + 1 + 2 ≤ _
  omega

/-- **The size of the linear-time formula is `n · polylog n`.** For fixed `C ≥ 1`, machine width
and number of allowed pairs, both counted quantities are at most
`D (n + 1) (⌈log₂ (n + 1)⌉ + 1)⁵`. -/
theorem size_linLayout (C R : ℕ) (hC : 1 ≤ C) : ∃ D : ℕ, ∀ n : ℕ,
    36 * (linLayout k State C n).MAXI * (linLayout k State C n).G R ≤
        D * (n + 1) * (Nat.clog 2 (n + 1) + 1) ^ 5 ∧
      (linLayout k State C n).AUX + 9 * (linLayout k State C n).MAXI *
        (linLayout k State C n).A R + 1 ≤ D * (n + 1) * (Nat.clog 2 (n + 1) + 1) ^ 5 := by
  set c := sizeConst k R * (stWidth State + 8 * k + 10) ^ 5 with hc
  refine ⟨4 * C * c * (Nat.clog 2 C + 3) ^ 5, fun n => ?_⟩
  have h := size_le_tau (linLayout k State C n) R
  change _ ≤ (linLayout k State C n).N * (c * _) ∧ _ ≤ (linLayout k State C n).N * (c * _) at h
  have hN : (linLayout k State C n).N ≤ 4 * C * (n + 1) := by
    change 2 ^ (Nat.clog 2 (C * n + C) + 1) ≤ _
    rw [pow_succ]
    have := two_pow_clog_le (X := C * n + C) (by nlinarith)
    nlinarith
  have hτ : ((linLayout k State C n).τ + 2) ^ 5 ≤
      (Nat.clog 2 C + 3) ^ 5 * (Nat.clog 2 (n + 1) + 1) ^ 5 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (tau_linLayout_le.trans (by ring_nf; omega)) 5
  have hle : (linLayout k State C n).N * (c * ((linLayout k State C n).τ + 2) ^ 5) ≤
      4 * C * c * (Nat.clog 2 C + 3) ^ 5 * (n + 1) * (Nat.clog 2 (n + 1) + 1) ^ 5 :=
    calc _ ≤ (4 * C * (n + 1)) * (c * ((Nat.clog 2 C + 3) ^ 5 *
          (Nat.clog 2 (n + 1) + 1) ^ 5)) := Nat.mul_le_mul hN (Nat.mul_le_mul_left _ hτ)
      _ = _ := by ring
  exact ⟨h.1.trans hle, h.2.trans hle⟩

/-- The clause indices of the formula take `n + 5 log (n + 2) + c` bits, with `c` depending on the
machine only. -/
theorem exists_addressBits_le (k S κ R : ℕ) : ∃ c : ℕ, ∀ n : ℕ,
    (Layout.mk k S n (n + κ)).addressBits R ≤ n + 5 * Nat.log 2 (n + 2) + c := by
  obtain ⟨D, hD⟩ := exists_bounds k S κ R
  exact ⟨D + 5, fun n => clog_le_of_le_mul D 5 n _ (hD n).1⟩

/-- The variables of the formula take `n + 5 log (n + 2) + c` bits, with `c` depending on the
machine only. -/
theorem exists_variableBits_le (k S κ R : ℕ) : ∃ c : ℕ, ∀ n : ℕ,
    (Layout.mk k S n (n + κ)).variableBits R ≤ n + 5 * Nat.log 2 (n + 2) + c := by
  obtain ⟨D, hD⟩ := exists_bounds k S κ R
  exact ⟨D + 5, fun n => clog_le_of_le_mul D 5 n _ (hD n).2⟩

/-- Every clause index fits in `addressBits` bits. -/
theorem le_two_pow_addressBits (Λ : Layout) (R : ℕ) :
    36 * Λ.MAXI * Λ.G R ≤ 2 ^ Λ.addressBits R :=
  Nat.le_pow_clog (by norm_num) _

/-- Every variable fits in `variableBits` bits. -/
theorem lt_two_pow_variableBits (Λ : Layout) (R : ℕ) :
    Λ.AUX + 9 * Λ.MAXI * Λ.A R < 2 ^ Λ.variableBits R :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by norm_num) _)

end Layout

end Cslib.Complexity.CookLevin.Quasilinear
