/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Size-one matchgate bases for equality and `OR₃`

In the Journal of Computer and System Sciences 77 (2011) 41–61 text of [CaiLu2011], Theorem 5.1
gives a polynomial-time algorithm for `#_{2^k-1}Pl-Rtw-Mon-kCNF` and states that any modulus
admitting a size-one basis for the generator `[1, 0, 1]` and the recognizer `[0, 1, …, 1]`
(`k` ones) divides `2^k - 1`. For `k = 3` the recognizer is `OR₃ = [0, 1, 1, 1]` and that divisor
is `7`. Section 5.1 of the same text derives the restriction from `ω² = 2` and `ω^k = ±1`.
Valiant [Valiant2006] uses this signature pair for the count modulo `7`.

The theorem proved here is that restriction for `k = 3`, over an integral domain: a common
size-one basis forces `7 = 0`. The counting algorithm of [CaiLu2011, Theorem 5.1] is a separate
statement.

A size-one basis is an invertible `2 × 2` matrix `B`, with columns the basis vectors. The
standard signatures are those of [CaiLu2011, Section 5.1]:

* the generator `[1, 0, 1]` has standard signature `B^{⊗2}` applied to `e₀⊗e₀ + e₁⊗e₁`, whose
  value at `(i, j)` is `B i 0 * B j 0 + B i 1 * B j 1`;
* the recognizer `[0, 1, 1, 1]` has standard signature `(B⁻ᵀ)^{⊗3}` applied to
  `(e₀ + e₁)^{⊗3} - e₀^{⊗3}`. The predicate below uses the polynomial
  `det(B)^3 •` that signature, namely `A^{⊗3}` applied to the same tensor, where `A` is the
  adjugate of `Bᵀ` (`basisAdjTranspose B = (Bᵀ).adjugate`, so
  `Bᵀ * basisAdjTranspose B = det(B) • 1`). Vanishing is unaffected by the nonzero scalar
  `det(B)^3`.

For arity `2` and `3`, Cai–Lu use the parity constraint alone (even support or odd support). An
even-support signature vanishes on odd-weight inputs; an odd-support signature vanishes on
even-weight inputs. `IsCommonSizeOneMatchgateBasis` is exactly those two parity conditions together
with `B.det ≠ 0`.

The eight definitions are `@[expose]`d so a `module` client can unfold them.

## Main results

* `seven_eq_zero_of_isCommonSizeOneMatchgateBasis`: a common size-one basis over an integral domain
  forces `7 = 0`.
* `eq_seven_of_isCommonSizeOneMatchgateBasis`: over `ZMod p` with `p` prime, such a basis exists
  only for `p = 7`.
* `isCommonSizeOneMatchgateBasis_zmod_seven`: `!![1, 2; 1, 3]` over `ZMod 7` is such a basis.

## References

* [CaiLu2011], Theorem 5.1 and Section 5.1 of J. Comput. System Sci. 77 (2011) 41–61.
* [Valiant2006], cited as a whole.
-/

public section

namespace Cslib.Holographic

open scoped Matrix

variable {F : Type*}

section CommRing

variable [CommRing F]

/-- Standard signature of the equality generator `[1, 0, 1]` on the size-one basis `B`. -/
@[expose] def equalityGenStd (B : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) : F :=
  B i 0 * B j 0 + B i 1 * B j 1

/-- Adjugate of `Bᵀ`. The entries are the `2 × 2` cofactors; `basisAdjTranspose_eq_adjugate`
identifies this matrix with `(Bᵀ).adjugate`. -/
@[expose] def basisAdjTranspose (B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F
  | 0, 0 => B 1 1
  | 0, 1 => -B 1 0
  | 1, 0 => -B 0 1
  | 1, 1 => B 0 0

/-- `basisAdjTranspose B` is `Matrix.adjugate` of `Bᵀ`. -/
lemma basisAdjTranspose_eq_adjugate (B : Matrix (Fin 2) (Fin 2) F) :
    basisAdjTranspose B = (Bᵀ).adjugate := by
  ext i j
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [basisAdjTranspose, Matrix.transpose_apply]

/-- `Bᵀ * basisAdjTranspose B = det(B) • 1`, the adjugate form of `det(B) • (Bᵀ)⁻¹`. -/
lemma transpose_mul_basisAdjTranspose (B : Matrix (Fin 2) (Fin 2) F) :
    Bᵀ * basisAdjTranspose B = B.det • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [basisAdjTranspose_eq_adjugate, Matrix.mul_adjugate, Matrix.det_transpose]

/-- `det(B)^3` times the standard signature of the recognizer `[0, 1, 1, 1]` on `B`. -/
@[expose] def orRecognizerClear (B : Matrix (Fin 2) (Fin 2) F) (i j k : Fin 2) : F :=
  let A := basisAdjTranspose B
  let s (x : Fin 2) := A x 0 + A x 1
  s i * s j * s k - A i 0 * A j 0 * A k 0

/-- Even support: the odd-weight entries vanish. -/
@[expose] def EvenGenParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  equalityGenStd B 0 1 = 0 ∧ equalityGenStd B 1 0 = 0

/-- Odd support: the even-weight entries vanish. -/
@[expose] def OddGenParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  equalityGenStd B 0 0 = 0 ∧ equalityGenStd B 1 1 = 0

/-- Even support on three bits. -/
@[expose] def EvenRecParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  orRecognizerClear B 0 0 1 = 0 ∧ orRecognizerClear B 0 1 0 = 0 ∧
    orRecognizerClear B 1 0 0 = 0 ∧ orRecognizerClear B 1 1 1 = 0

/-- Odd support on three bits. -/
@[expose] def OddRecParity (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  orRecognizerClear B 0 0 0 = 0 ∧ orRecognizerClear B 0 1 1 = 0 ∧
    orRecognizerClear B 1 0 1 = 0 ∧ orRecognizerClear B 1 1 0 = 0

/-- `B` realizes both `[1, 0, 1]` as a generator and `[0, 1, 1, 1]` as a recognizer by arity-`2`
and arity-`3` matchgate signatures, in the sense that the standard signatures above have parity.
This is the algebraic condition Cai–Lu use for a common size-one basis; see the module docstring. -/
@[expose] def IsCommonSizeOneMatchgateBasis (B : Matrix (Fin 2) (Fin 2) F) : Prop :=
  B.det ≠ 0 ∧ (EvenGenParity B ∨ OddGenParity B) ∧ (EvenRecParity B ∨ OddRecParity B)

/-- `ω² = 2` and `ω³ = ±1` force `8 = 1`, hence `7 = 0`.

For `k = 3` this is the equational step of [CaiLu2011, Section 5.1]: `(ω²)³ = 2³` and
`(ω³)² = 1`. -/
private lemma seven_eq_zero_of_omega_sq_eq_two {ω : F} (hsq : ω ^ 2 = 2)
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
  simp only [equalityGenStd, mul_comm]

private lemma orClear_111 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 1 1 1 = (B 0 0 - B 0 1) ^ 3 + B 0 1 ^ 3 := by
  simp only [orRecognizerClear, basisAdjTranspose]
  ring

private lemma orClear_001 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 0 0 1 =
      (B 1 1 - B 1 0) ^ 2 * (B 0 0 - B 0 1) + B 0 1 * B 1 1 ^ 2 := by
  simp only [orRecognizerClear, basisAdjTranspose]
  ring

/-- The recognizer polynomial is symmetric in its three bit positions. -/
private lemma orRecognizerClear_swap01 (B : Matrix (Fin 2) (Fin 2) F) (i j k : Fin 2) :
    orRecognizerClear B i j k = orRecognizerClear B j i k := by
  simp only [orRecognizerClear]
  ring

private lemma orRecognizerClear_swap12 (B : Matrix (Fin 2) (Fin 2) F) (i j k : Fin 2) :
    orRecognizerClear B i j k = orRecognizerClear B i k j := by
  simp only [orRecognizerClear]
  ring

private lemma orClear_010 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 0 1 0 = orRecognizerClear B 0 0 1 :=
  (orRecognizerClear_swap12 B 0 0 1).symm

private lemma orClear_100 {B : Matrix (Fin 2) (Fin 2) F} :
    orRecognizerClear B 1 0 0 = orRecognizerClear B 0 0 1 := by
  rw [orRecognizerClear_swap01 B 1 0 0, orClear_010]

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

end CommRing

section Domain

variable [CommRing F] [IsDomain F]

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

private lemma sq_of_cross_even {a b c d : F}
    (hg : a * c + b * d = 0) (hr3 : (a - b) ^ 3 + b ^ 3 = 0)
    (hr1 : (d - c) ^ 2 * (a - b) + b * d ^ 2 = 0) (hdet : a * d - b * c ≠ 0) :
    (a - b) ^ 2 = 2 * b ^ 2 ∧ b ≠ 0 := by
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
  have hzero : (a - b) ^ 2 - 2 * b ^ 2 = 0 :=
    (mul_eq_zero.mp hcert).resolve_left (mul_ne_zero h3 (pow_ne_zero 2 hdet))
  exact ⟨by linear_combination hzero, hb⟩

private lemma seven_eq_zero_cross_even {a b c d : F}
    (hg : a * c + b * d = 0) (hr3 : (a - b) ^ 3 + b ^ 3 = 0)
    (hr1 : (d - c) ^ 2 * (a - b) + b * d ^ 2 = 0) (hdet : a * d - b * c ≠ 0) :
    (7 : F) = 0 := by
  obtain ⟨hsq, hb⟩ := sq_of_cross_even hg hr3 hr1 hdet
  have hcu : (a - b) ^ 3 = -b ^ 3 := by linear_combination hr3
  let K := FractionRing F
  have hinj : Function.Injective (algebraMap F K) := IsFractionRing.injective F K
  have hb0 : algebraMap F K b ≠ 0 := fun h => hb (hinj (h.trans (map_zero _).symm))
  let ω : K := algebraMap F K (a - b) * (algebraMap F K b)⁻¹
  have hwb : ω * algebraMap F K b = algebraMap F K (a - b) := by
    rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one]
  have hsqω : ω ^ 2 = 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hb0)
    calc
      ω ^ 2 * (algebraMap F K b) ^ 2 = (ω * algebraMap F K b) ^ 2 := by ring
      _ = (algebraMap F K (a - b)) ^ 2 := by rw [hwb]
      _ = algebraMap F K ((a - b) ^ 2) := by rw [map_pow]
      _ = algebraMap F K (2 * b ^ 2) := by rw [hsq]
      _ = algebraMap F K 2 * (algebraMap F K b) ^ 2 := by rw [map_mul, map_pow]
      _ = 2 * (algebraMap F K b) ^ 2 := by rw [map_ofNat]
  have hcuω : ω ^ 3 = -1 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hb0)
    calc
      ω ^ 3 * (algebraMap F K b) ^ 3 = (ω * algebraMap F K b) ^ 3 := by ring
      _ = (algebraMap F K (a - b)) ^ 3 := by rw [hwb]
      _ = algebraMap F K ((a - b) ^ 3) := by rw [map_pow]
      _ = algebraMap F K (-b ^ 3) := by rw [hcu]
      _ = -(algebraMap F K b) ^ 3 := by rw [map_neg, map_pow]
      _ = (-1) * (algebraMap F K b) ^ 3 := by ring
  have h7K : (7 : K) = 0 := seven_eq_zero_of_omega_sq_eq_two hsqω (Or.inr hcuω)
  have h70 : algebraMap F K (7 : F) = algebraMap F K 0 := by
    rw [map_zero, map_ofNat (algebraMap F K) 7]
    exact h7K
  exact hinj h70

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
`[0, 1, 1, 1]` forces `7 = 0` in an integral domain.

The even-recognizer branch produces `x = a - b` and `y = b ≠ 0` with `x² = 2 y²` and
`x³ = -y³`. In the fraction field, `ω = x / y` satisfies `ω² = 2` and `ω³ = -1`, and
[CaiLu2011, Section 5.1] then forces `7 = 0`. The odd-recognizer branch is the ideal membership
`7 det³ = 0`. An odd generator, with both diagonal standard-signature entries zero, makes `B`
singular. -/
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

end Domain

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
theorem isCommonSizeOneMatchgateBasis_zmod_seven :
    IsCommonSizeOneMatchgateBasis (!![1, 2; 1, 3] : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  refine ⟨?_, Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [Matrix.det_fin_two]; decide
  · rw [genCross_eq]; decide
  · rw [genSymm, genCross_eq]; decide
  · rw [orClear_001]; decide
  · rw [orClear_010, orClear_001]; decide
  · rw [orClear_100, orClear_001]; decide
  · rw [orClear_111]; decide

end Cslib.Holographic
