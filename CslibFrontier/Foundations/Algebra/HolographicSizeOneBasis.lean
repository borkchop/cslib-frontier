/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Size-one matchgate bases for equality and `OR₃`

Cai and Lu [CaiLu2011, Theorem 5.1] show that a holographic algorithm for
`#_{2^k-1}Pl-Rtw-Mon-kCNF` exists, and that any modulus for which the generator `[1, 0, 1]` and the
recognizer `[0, 1, …, 1]` (`k` ones) are simultaneously realizable on a size-one basis must divide
`2^k - 1`. For `k = 3` the recognizer is `OR₃ = [0, 1, 1, 1]` and `2^3 - 1 = 7`. The same
signature pair is the one Valiant realized modulo `7` [Valiant2006].

This file records only the field algebra of that modulus restriction. It does not construct
matchgrids, does not prove the Holant theorem, and does not prove the polynomial-time algorithm in
[CaiLu2011, Theorem 5.1].

A size-one basis is an invertible `2 × 2` matrix `B`, with columns the basis vectors. Following
[CaiLu2011, §4–5] (and [Valiant2006] for the mod-`7` signature pair):

* the generator `[1, 0, 1]` has standard signature `B^{⊗2}` applied to `e₀⊗e₀ + e₁⊗e₁`, whose
  value at `(i, j)` is `B i 0 * B j 0 + B i 1 * B j 1`;
* the recognizer `[0, 1, 1, 1]` has standard signature `(B⁻ᵀ)^{⊗3}` applied to
  `(e₀ + e₁)^{⊗3} - e₀^{⊗3}`. The predicate below uses the polynomial
  `det(B)^3 •` that signature, namely `A^{⊗3}` applied to the same tensor, where `A` is the
  adjugate of `Bᵀ` (`A = det(B) • (Bᵀ)⁻¹`). Vanishing is unaffected by the nonzero scalar
  `det(B)^3`.

For arity `2` and `3`, Cai–Lu use the parity constraint alone (even support or odd support). An
even-support signature vanishes on odd-weight inputs; an odd-support signature vanishes on
even-weight inputs. `IsCommonSizeOneMatchgateBasis` is exactly those two parity conditions together
with `B.det ≠ 0`.

## Main results

* `seven_eq_zero_of_omega_sq_eq_two`: `ω² = 2` and `ω³ = ±1` force `7 = 0`.
* `seven_eq_zero_of_isCommonSizeOneMatchgateBasis`: a common size-one basis over a field forces
  `7 = 0`.
* `eq_seven_of_isCommonSizeOneMatchgateBasis`: over `ZMod p` with `p` prime, the only possibility
  is `p = 7`.
* `isCommonSizeOneMatchgateBasis_zmod_seven`: `!![1, 2; 1, 3]` over `ZMod 7` is such a basis.

## References

* [CaiLu2011], Theorem 5.1 and §§4–5.
* [Valiant2006].
-/

public section

namespace Cslib.Holographic

variable {F : Type*} [Field F]

/-- Standard signature of the equality generator `[1, 0, 1]` on the size-one basis `B`. -/
def equalityGenStd (B : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) : F :=
  B i 0 * B j 0 + B i 1 * B j 1

/-- Adjugate of `Bᵀ`, equal to `B.det • (Bᵀ)⁻¹` whenever `B` is invertible. -/
def basisAdjTranspose (B : Matrix (Fin 2) (Fin 2) F) : Fin 2 → Fin 2 → F
  | 0, 0 => B 1 1
  | 0, 1 => -B 1 0
  | 1, 0 => -B 0 1
  | 1, 1 => B 0 0

/-- `det(B)^3` times the standard signature of the recognizer `[0, 1, 1, 1]` on `B`. -/
def orRecognizerClear (B : Matrix (Fin 2) (Fin 2) F) (i j k : Fin 2) : F :=
  let A := basisAdjTranspose B
  let s (x : Fin 2) := A x 0 + A x 1
  s i * s j * s k - A i 0 * A j 0 * A k 0

/-- Even support: the odd-weight entries vanish. -/
def EvenGenParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  equalityGenStd B 0 1 = 0 ∧ equalityGenStd B 1 0 = 0

/-- Odd support: the even-weight entries vanish. -/
def OddGenParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  equalityGenStd B 0 0 = 0 ∧ equalityGenStd B 1 1 = 0

/-- Even support on three bits. -/
def EvenRecParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  orRecognizerClear B 0 0 1 = 0 ∧ orRecognizerClear B 0 1 0 = 0 ∧
    orRecognizerClear B 1 0 0 = 0 ∧ orRecognizerClear B 1 1 1 = 0

/-- Odd support on three bits. -/
def OddRecParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  orRecognizerClear B 0 0 0 = 0 ∧ orRecognizerClear B 0 1 1 = 0 ∧
    orRecognizerClear B 1 0 1 = 0 ∧ orRecognizerClear B 1 1 0 = 0

/-- `B` realizes both `[1, 0, 1]` as a generator and `[0, 1, 1, 1]` as a recognizer by arity-`2`
and arity-`3` matchgate signatures, in the sense that the standard signatures above have parity.
This is the algebraic condition Cai–Lu use for a common size-one basis; see the module docstring. -/
def IsCommonSizeOneMatchgateBasis (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  B.det ≠ 0 ∧ (EvenGenParity B ∨ OddGenParity B) ∧ (EvenRecParity B ∨ OddRecParity B)

/-- `ω² = 2` and `ω³ = ±1` force `8 = 1`, hence `7 = 0`.

This is the characteristic-free step of [CaiLu2011, §5.1] for `k = 3`:
`(ω²)³ = 2³` and `(ω³)² = 1`. -/
theorem seven_eq_zero_of_omega_sq_eq_two {ω : F} (hsq : ω ^ 2 = 2)
    (hcu : ω ^ 3 = 1 ∨ ω ^ 3 = -1) : (7 : F) = 0 := by
  have h6 : ω ^ 6 = 8 := by
    calc
      ω ^ 6 = (ω ^ 2) ^ 3 := by ring
      _ = 2 ^ 3 := by rw [hsq]
      _ = 8 := by norm_num
  have h1 : ω ^ 6 = 1 := by
    rcases hcu with h | h
    · calc
        ω ^ 6 = (ω ^ 3) ^ 2 := by ring
        _ = 1 := by rw [h]; ring
    · calc
        ω ^ 6 = (ω ^ 3) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h]
        _ = 1 := by ring
  have h81 : (8 : F) = 1 := by rw [← h6, h1]
  linear_combination h81

private lemma genCross_eq {B : Matrix (Fin 2) (Fin 2) F} :
    equalityGenStd B 0 1 = B 0 0 * B 1 0 + B 0 1 * B 1 1 := rfl

private lemma genSymm {B : Matrix (Fin 2) (Fin 2) F} :
    equalityGenStd B 1 0 = equalityGenStd B 0 1 := by
  simp [equalityGenStd, mul_comm]

private lemma orClear_111 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 1 1 1 = (B 0 0 - B 0 1) ^ 3 + B 0 1 ^ 3 := by
  simp only [orRecognizerClear, basisAdjTranspose]
  ring

private lemma orClear_001 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 0 0 1 =
      (B 1 1 - B 1 0) ^ 2 * (B 0 0 - B 0 1) + B 0 1 * B 1 1 ^ 2 := by
  simp only [orRecognizerClear, basisAdjTranspose]
  ring

private lemma orClear_010 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 0 1 0 =
      (B 1 1 - B 1 0) ^ 2 * (B 0 0 - B 0 1) + B 0 1 * B 1 1 ^ 2 := by
  simp only [orRecognizerClear, basisAdjTranspose]
  ring

private lemma orClear_100 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 1 0 0 =
      (B 1 1 - B 1 0) ^ 2 * (B 0 0 - B 0 1) + B 0 1 * B 1 1 ^ 2 := by
  simp only [orRecognizerClear, basisAdjTranspose]
  ring

private lemma orClear_000 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 0 0 0 = (B 1 1 - B 1 0) ^ 3 - B 1 1 ^ 3 := by
  simp only [orRecognizerClear, basisAdjTranspose]
  ring

private lemma orClear_011 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 0 1 1 =
      (B 1 1 - B 1 0) * (B 0 0 - B 0 1) ^ 2 - B 1 1 * B 0 1 ^ 2 := by
  simp only [orRecognizerClear, basisAdjTranspose]
  ring

private lemma gen00_eq {B : Matrix (Fin 2) (Fin 2) F} :
    equalityGenStd B 0 0 = B 0 0 ^ 2 + B 0 1 ^ 2 := by
  simp only [equalityGenStd]
  ring

private lemma gen11_eq {B : Matrix (Fin 2) (Fin 2) F} :
    equalityGenStd B 1 1 = B 1 0 ^ 2 + B 1 1 ^ 2 := by
  simp only [equalityGenStd]
  ring

/-- In characteristic `3`, the cross-term generator together with an even recognizer forces the
basis to be singular. -/
private lemma three_ne_zero_of_cross_even {a b c d : F}
    (hg : a * c + b * d = 0) (hr3 : (a - b) ^ 3 + b ^ 3 = 0)
    (hr1 : (d - c) ^ 2 * (a - b) + b * d ^ 2 = 0) (hdet : a * d - b * c ≠ 0) :
    (3 : F) ≠ 0 := by
  intro h3
  have ha3 : a ^ 3 = 0 := by
    calc
      a ^ 3 = (a - b) ^ 3 + b ^ 3 - 3 * a * b * (b - a) := by ring
      _ = 0 - 3 * a * b * (b - a) := by rw [hr3]
      _ = 0 := by rw [h3]; ring
  have ha : a = 0 := eq_zero_of_pow_eq_zero ha3
  have hbd : b * d = 0 := by simpa [ha] using hg
  rcases mul_eq_zero.mp hbd with hb | hd
  · exact hdet (by simp [ha, hb])
  · have hbc : -(b * c ^ 2) = 0 := by
      have hr1' := hr1
      rw [hd, ha] at hr1'
      linear_combination hr1'
    rcases mul_eq_zero.mp (neg_eq_zero.mp hbc) with hb | hc
    · exact hdet (by simp [ha, hb, hd])
    · exact hdet (by simp [ha, hd, eq_zero_of_pow_eq_zero hc])

private lemma omega_sq_and_cube_of_cross_even {a b c d : F}
    (hg : a * c + b * d = 0) (hr3 : (a - b) ^ 3 + b ^ 3 = 0)
    (hr1 : (d - c) ^ 2 * (a - b) + b * d ^ 2 = 0) (hdet : a * d - b * c ≠ 0) :
    ∃ ω : F, ω ^ 2 = 2 ∧ ω ^ 3 = -1 := by
  have h3 : (3 : F) ≠ 0 := three_ne_zero_of_cross_even hg hr3 hr1 hdet
  have hb : b ≠ 0 := by
    intro hb
    have ha3 : a ^ 3 = 0 := by simpa [hb] using hr3
    exact hdet (by simp [eq_zero_of_pow_eq_zero ha3, hb])
  have hcert :
      3 * (a * d - b * c) ^ 2 * ((a - b) ^ 2 - 2 * b ^ 2) = 0 := by
    linear_combination
      (-2 * a ^ 3 * c - 3 * a ^ 3 * d + 6 * a ^ 2 * b * c + 3 * a ^ 2 * b * d
        - 3 * a * b ^ 2 * d - 6 * b ^ 3 * c) * hg +
      (7 * a * c * d + a * d ^ 2 - 4 * b * c ^ 2 + 10 * b * c * d) * hr3 +
      (2 * a ^ 3 - 9 * a * b ^ 2 + 3 * b ^ 3) * hr1
  have hdiff : (a - b) ^ 2 = 2 * b ^ 2 := by
    have hzero : (a - b) ^ 2 - 2 * b ^ 2 = 0 :=
      (mul_eq_zero.mp hcert).resolve_left (mul_ne_zero h3 (pow_ne_zero 2 hdet))
    linear_combination hzero
  let ω : F := (a - b) * b⁻¹
  have hwb : ω * b = a - b := by
    simp only [ω]
    rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
  refine ⟨ω, ?_, ?_⟩
  · have hsqmul : ω ^ 2 * b ^ 2 = 2 * b ^ 2 := by
      calc
        ω ^ 2 * b ^ 2 = (ω * b) ^ 2 := by ring
        _ = (a - b) ^ 2 := by rw [hwb]
        _ = 2 * b ^ 2 := hdiff
    exact mul_right_cancel₀ (pow_ne_zero 2 hb) hsqmul
  · have hcumul : ω ^ 3 * b ^ 3 = (-1) * b ^ 3 := by
      calc
        ω ^ 3 * b ^ 3 = (ω * b) ^ 3 := by ring
        _ = (a - b) ^ 3 := by rw [hwb]
        _ = -b ^ 3 := by linear_combination hr3
        _ = (-1) * b ^ 3 := by ring
    exact mul_right_cancel₀ (pow_ne_zero 3 hb) hcumul

private lemma seven_eq_zero_cross_even {a b c d : F}
    (hg : a * c + b * d = 0) (hr3 : (a - b) ^ 3 + b ^ 3 = 0)
    (hr1 : (d - c) ^ 2 * (a - b) + b * d ^ 2 = 0) (hdet : a * d - b * c ≠ 0) :
    (7 : F) = 0 := by
  obtain ⟨ω, hsq, hcu⟩ := omega_sq_and_cube_of_cross_even hg hr3 hr1 hdet
  exact seven_eq_zero_of_omega_sq_eq_two hsq (Or.inr hcu)

private lemma seven_eq_zero_cross_odd {a b c d : F}
    (hg : a * c + b * d = 0) (he0 : (d - c) ^ 3 - d ^ 3 = 0)
    (he2 : (d - c) * (a - b) ^ 2 - d * b ^ 2 = 0) (hdet : a * d - b * c ≠ 0) :
    (7 : F) = 0 := by
  have hcert : 7 * (a * d - b * c) ^ 3 = 0 := by
    linear_combination
      (-4 * a ^ 2 * c ^ 2 + 12 * a ^ 2 * c * d - 5 * a ^ 2 * d ^ 2 + 24 * a * b * c ^ 2
        - 64 * a * b * c * d + 38 * a * b * d ^ 2 - 15 * b ^ 2 * c ^ 2 + 34 * b ^ 2 * c * d) * hg +
      (-4 * a ^ 3 + 22 * a ^ 2 * b - 11 * a * b ^ 2 + 5 * b ^ 3) * he0 +
      (7 * a * d ^ 2 + 2 * b * c ^ 2 + 19 * b * d ^ 2) * he2
  rcases mul_eq_zero.mp hcert with h7 | hd
  · exact h7
  · exact absurd (eq_zero_of_pow_eq_zero hd) hdet

private lemma false_of_sq_even {a b c d : F}
    (hs0 : a ^ 2 + b ^ 2 = 0) (hs1 : c ^ 2 + d ^ 2 = 0)
    (hr3 : (a - b) ^ 3 + b ^ 3 = 0)
    (hr1 : (d - c) ^ 2 * (a - b) + b * d ^ 2 = 0) (hdet : a * d - b * c ≠ 0) : False := by
  have hcert : (a * d - b * c) ^ 3 = 0 := by
    linear_combination
      (4 * a * c ^ 3 - 5 * a * c ^ 2 * d - 6 * a * d ^ 3 - 4 * b * c ^ 3 - 3 * b * c * d ^ 2) * hs0
        + (-4 * a ^ 3 * c + 7 * a ^ 3 * d + 6 * a ^ 2 * b * d + 3 * b ^ 3 * c) * hs1 +
        (2 * d ^ 3) * hr3 + (-2 * a * (a * d - 2 * b * c)) * hr1
  exact hdet (eq_zero_of_pow_eq_zero hcert)

private lemma false_of_sq_odd {a b c d : F}
    (hs0 : a ^ 2 + b ^ 2 = 0) (hs1 : c ^ 2 + d ^ 2 = 0)
    (he0 : (d - c) ^ 3 - d ^ 3 = 0)
    (he2 : (d - c) * (a - b) ^ 2 - d * b ^ 2 = 0) (hdet : a * d - b * c ≠ 0) : False := by
  have hcert : (a * d - b * c) ^ 3 = 0 := by
    linear_combination
      (c * d * (11 * a * c - 8 * a * d - 4 * b * c + b * d)) * hs0 +
        (-4 * a ^ 3 * c + a ^ 3 * d - b ^ 3 * c) * hs1 +
        (-4 * a ^ 3) * he0 + (-4 * b * c * d) * he2
  exact hdet (eq_zero_of_pow_eq_zero hcert)

/-- A common size-one matchgate basis for the generator `[1, 0, 1]` and the recognizer
`[0, 1, 1, 1]` forces `7 = 0` in `F`.

The even-recognizer branch produces `ω` with `ω² = 2` and `ω³ = -1` and applies
`seven_eq_zero_of_omega_sq_eq_two`. The odd-recognizer branch is the same ideal membership
`7 det³ = 0`. The odd generator (both diagonal standard-signature entries zero) makes `B`
singular, which is the impossible first alternative in [CaiLu2011, §5.1]. -/
theorem seven_eq_zero_of_isCommonSizeOneMatchgateBasis {B : Matrix (Fin 2) (Fin 2) F}
    (hB : IsCommonSizeOneMatchgateBasis B) : (7 : F) = 0 := by
  rcases hB with ⟨hdet, hgen, hrec⟩
  have hdet' : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  rcases hgen with hge | hgo
  · have hg : B 0 0 * B 1 0 + B 0 1 * B 1 1 = 0 := by
      simpa [genCross_eq] using hge.1
    rcases hrec with hre | hro
    · exact seven_eq_zero_cross_even hg (by simpa [orClear_111] using hre.2.2.2)
        (by simpa [orClear_001] using hre.1) hdet'
    · exact seven_eq_zero_cross_odd hg (by simpa [orClear_000] using hro.1)
        (by simpa [orClear_011] using hro.2.1) hdet'
  · have hs0 : B 0 0 ^ 2 + B 0 1 ^ 2 = 0 := by simpa [gen00_eq] using hgo.1
    have hs1 : B 1 0 ^ 2 + B 1 1 ^ 2 = 0 := by simpa [gen11_eq] using hgo.2
    rcases hrec with hre | hro
    · exact False.elim (false_of_sq_even hs0 hs1 (by simpa [orClear_111] using hre.2.2.2)
        (by simpa [orClear_001] using hre.1) hdet')
    · exact False.elim (false_of_sq_odd hs0 hs1 (by simpa [orClear_000] using hro.1)
        (by simpa [orClear_011] using hro.2.1) hdet')

/-- Over the prime field `ZMod p`, a common size-one basis exists only for `p = 7`. -/
theorem eq_seven_of_isCommonSizeOneMatchgateBasis {p : ℕ} [Fact p.Prime]
    {B : Matrix (Fin 2) (Fin 2) (ZMod p)} (hB : IsCommonSizeOneMatchgateBasis B) : p = 7 := by
  have h7 : (7 : ZMod p) = 0 := seven_eq_zero_of_isCommonSizeOneMatchgateBasis hB
  have hp : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp h7
  rcases Nat.prime_seven.eq_one_or_self_of_dvd p hp with h1 | h7p
  · exact absurd h1 (Nat.Prime.ne_one (Fact.out : Nat.Prime p))
  · exact h7p

/-- The basis `[[1, 2], [1, 3]]` over `ZMod 7` realizes both signatures with parity.

Its determinant is `1`, so the cleared recognizer signature is the standard signature
`(B⁻ᵀ)^{⊗3}` applied to `OR₃`. The generator has even parity and the recognizer has even parity. -/
instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

theorem isCommonSizeOneMatchgateBasis_zmod_seven :
    IsCommonSizeOneMatchgateBasis (!![1, 2; 1, 3] : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  refine ⟨?_, Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [Matrix.det_fin_two]; decide
  · rw [genCross_eq]; decide
  · rw [genSymm, genCross_eq]; decide
  · rw [orClear_001]; decide
  · rw [orClear_010]; decide
  · rw [orClear_100]; decide
  · rw [orClear_111]; decide

end Cslib.Holographic
