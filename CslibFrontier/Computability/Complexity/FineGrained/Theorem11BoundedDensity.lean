/-
Copyright (c) 2026 Samuel Schlesinger, borkchop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, borkchop
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.BoundedDensityExponent
public import CslibFrontier.Computability.Complexity.FineGrained.Theorem11Counter
import CslibFrontier.Computability.Complexity.FineGrained.ContractionCounting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.PolyTime.CNF.DeclaredInput
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Tactic.PolyTime

/-!
# Both resource bounds of Theorem 1.1

Theorem 1.1 of [OpenAI2026ETH] (`main_full_version.tex`, lines 73–84, at `7ef5c0cc5c`) gives one
deterministic counter two running times. On every `k`-CNF with `n ≥ 20` declared variables and
`m` clauses the time is `(n + m) ^ O_k(1) · 2 ^ O_k(n log log n / √log n)`. For each fixed
`D`, on the inputs with `m ≤ D n` the same counter runs in
`(n + m) ^ O_{k,D}(1) · 2 ^ O_{k,D}(n / √log n)`. The last paragraph of
`quantitative-reduction.tex` (lines 363–369) obtains both bounds from one branch: use the clause
network when `m ≤ n ⌈log₂ ⌈log₂ n⌉⌉`, and parity queries otherwise. For each fixed `D` and all
large `n`, every `m ≤ D n` takes the clause-network branch, whose size is `O_D(n)`. If
`m ≤ D n` but that test fails, then `⌈log₂ ⌈log₂ n⌉⌉ < D`, so `n ≤ 2 ^ (2 ^ (D - 1))` and the
parity-query exponent is at most a `D`-dependent multiple of `n / √log n`.

`exists_theorem11Counter_boundedDensity` is that branch. The clause-network arm is
`ContractionCounting.exists_modelCounter_occurrences`, multiplied by `2 ^ (n - numVars)` so the
result counts declared variables. The other arm is `Theorem11Counter.exists_theorem11Counter`.
`boundedDensityExponent` is the shifted `n / √log n`, with defining equation
`boundedDensityExponent_mul_sqrt_eq`.

To our knowledge this is a formalization of OpenAI's argument. Fabio Dias and Yvens Lima,
arXiv:2611.00517, extract constants from the same bounded-density exponent; those constants are
not claimed here.

The statement differs from the paper in ways the `O_{k,D}` absorbs, and in the following ways it
does not hide: `n ≥ 20`; an input that fails `validDeclaredInput` returns `0`; logarithms are
natural and shifted by sixteen; the machine is a multi-tape Turing machine, as in
`exists_theorem11Counter`, rather than a bit-operation RAM; the clause network is the library
contraction (truncation `ℓ = 1`, modulus `2 ^ (3 N)`, exponent in the number of literal
occurrences), not a re-proof of Theorem D.1 at truncation `ℓ = n + 1`. The polynomial degree
does not depend on `D`.

## Main results

* `Cslib.Complexity.Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem 1.1 and the last
  paragraph of Appendix D.3 (`quantitative-reduction.tex`, lines 363–369, at `7ef5c0cc5c`).
-/

public section

namespace Cslib.Complexity.Theorem11BoundedDensity

open Cslib.Logic.PL Cslib.Logic.PL.CNF Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime SubexponentialSAT ContractionCounting

/-- Clause-network test of the single algorithm: a valid declared `k`-CNF with at most
`n ⌈log₂ ⌈log₂ n⌉⌉` clauses. -/
def clauseNetworkBranch (k : ℕ) (x : ℕ × CNF ℕ) : Bool :=
  validDeclaredInput k x.1 x.2 &&
    decide (x.2.length ≤ x.1 * Nat.clog 2 (Nat.clog 2 x.1))

private theorem computableInPolyTime_clauseNetworkBranch (k : ℕ) :
    ComputableInPolyTime (clauseNetworkBranch k) (encProd encUnary encCNF) encBool := by
  have hvalid := computableInPolyTime_validDeclaredInput (P := ℕ) (encP := encUnary) k
    (id' (α := ℕ) (encIn := encUnary))
  have hrest : ComputableInPolyTime
      (fun x : ℕ × CNF ℕ =>
        decide (x.2.length ≤ x.1 * Nat.clog 2 (Nat.clog 2 x.1)))
      (encProd encUnary encCNF) encBool := by
    fun_prop
  unfold clauseNetworkBranch
  exact hvalid.bool_and' hrest

/-- `2 ^ (n - numVars φ)`, the factor from unused declared variables. -/
private def declaredShift (x : ℕ × CNF ℕ) : ℕ :=
  2 ^ (x.1 - x.2.numVars)

private theorem computableInPolyTime_declaredShift :
    ComputableInPolyTime declaredShift (encProd encUnary encCNF) encNat := by
  have hfst := ComputableInPolyTime.fst (α := ℕ) (β := CNF ℕ) encUnary encCNF
  have hnum := SAT.computableInPolyTime_numVars.comp
    (ComputableInPolyTime.snd (α := ℕ) (β := CNF ℕ) encUnary encCNF)
  unfold declaredShift
  exact binary_two_pow.comp (unary_sub' hfst hnum)

private theorem const_mul_le_pow {c d N : ℕ} (hN : 2 ≤ N) : c * N ^ d ≤ N ^ (c + d) := by
  have hc : c ≤ N ^ c :=
    (Nat.lt_two_pow_self.le : c ≤ 2 ^ c).trans (Nat.pow_le_pow_left hN c)
  calc c * N ^ d ≤ N ^ c * N ^ d := Nat.mul_le_mul_right _ hc
    _ = N ^ (c + d) := by rw [← Nat.pow_add]

private theorem two_le_size {n m : ℕ} (hn : 20 ≤ n) : 2 ≤ n + m + 1 := by
  omega

private theorem cast_two_pow_le {e : ℕ} {r : ℝ} (hr : (e : ℝ) ≤ r) :
    ((2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
  calc ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (e : ℕ) := by simp [Nat.cast_pow]
    _ = (2 : ℝ) ^ (e : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr

private theorem cast_occurrence_pow_le {A N : ℕ} {bound : ℝ}
    (h : ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) ≤ bound) :
    ((2 ^ (A * ((N + 1) / Nat.sqrt (Nat.log 2 (N + 2)))) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((A : ℝ) * bound) := by
  set q := (N + 1) / Nat.sqrt (Nat.log 2 (N + 2))
  have hdiv : ((q : ℕ) : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2))) :=
    Nat.cast_div_le
  have hcast : ((A * q : ℕ) : ℝ) ≤ (A : ℝ) * bound := by
    calc ((A * q : ℕ) : ℝ) = (A : ℝ) * (q : ℝ) := by simp [Nat.cast_mul]
      _ ≤ (A : ℝ) * (((N + 1 : ℕ) : ℝ) / ↑(Nat.sqrt (Nat.log 2 (N + 2)))) := by
          gcongr
      _ ≤ (A : ℝ) * bound := by gcongr
  exact cast_two_pow_le hcast

private theorem encPow_le {k d n : ℕ} {φ : CNF ℕ} (hn : 20 ≤ n)
    (hv : validDeclaredInput k n φ = true) :
    ((encProd encUnary encCNF (n, φ)).length + 1) ^ d ≤
      (n + φ.length + 1) ^
        (30 ^ d * (k + 1) ^ ((k + 4) * d) + (k + 4) * d) := by
  set L := n + φ.length + 1
  have hL : 2 ≤ L := two_le_size hn
  have henc := Theorem11Counter.enc_valid_le hv
  have hB : n + φ.length + k + 1 ≤ (k + 1) * L := by
    dsimp [L]
    have hk : k ≤ k * (n + φ.length + 1) :=
      Nat.le_mul_of_pos_right k (by omega)
    calc n + φ.length + k + 1 = (n + φ.length + 1) + k := by omega
      _ ≤ (n + φ.length + 1) + k * (n + φ.length + 1) := Nat.add_le_add_left hk _
      _ = (k + 1) * (n + φ.length + 1) := by ring
  have hbound : (encProd encUnary encCNF (n, φ)).length + 1 ≤
      30 * (k + 1) ^ (k + 4) * L ^ (k + 4) := by
    calc (encProd encUnary encCNF (n, φ)).length + 1
        ≤ 30 * (n + φ.length + k + 1) ^ (k + 4) := henc
      _ ≤ 30 * ((k + 1) * L) ^ (k + 4) := by gcongr
      _ = 30 * ((k + 1) ^ (k + 4) * L ^ (k + 4)) := by rw [Nat.mul_pow]
      _ = 30 * (k + 1) ^ (k + 4) * L ^ (k + 4) := by rw [← Nat.mul_assoc]
  have hpow : ((encProd encUnary encCNF (n, φ)).length + 1) ^ d ≤
      (30 * (k + 1) ^ (k + 4)) ^ d * L ^ ((k + 4) * d) := by
    calc ((encProd encUnary encCNF (n, φ)).length + 1) ^ d
        ≤ (30 * (k + 1) ^ (k + 4) * L ^ (k + 4)) ^ d := Nat.pow_le_pow_left hbound d
      _ = (30 * (k + 1) ^ (k + 4)) ^ d * (L ^ (k + 4)) ^ d := Nat.mul_pow _ _ _
      _ = (30 * (k + 1) ^ (k + 4)) ^ d * L ^ ((k + 4) * d) := by rw [← Nat.pow_mul]
  have hc : (30 * (k + 1) ^ (k + 4)) ^ d =
      30 ^ d * (k + 1) ^ ((k + 4) * d) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  rw [hc] at hpow
  exact hpow.trans (const_mul_le_pow hL)

private theorem mul_div_le_mul_div_add {A n s : ℕ} (hs : 0 < s) :
    A * n / s ≤ A * (n / s) + A := by
  have hsplit : n = s * (n / s) + n % s := (Nat.div_add_mod n s).symm
  have hrewrite : A * n = A * (s * (n / s) + n % s) := congrArg (fun t => A * t) hsplit
  have hmul : A * n ≤ s * (A * (n / s) + A) := by
    calc A * n = A * (s * (n / s) + n % s) := hrewrite
      _ = A * s * (n / s) + A * (n % s) := by ring
      _ ≤ A * s * (n / s) + A * s := by
          gcongr
          exact Nat.le_of_lt (Nat.mod_lt n hs)
      _ = s * (A * (n / s) + A) := by ring
  exact Nat.div_le_of_le_mul hmul

private theorem nat_le_add10 (a b c d e f g h i j : ℕ) :
    a ≤ a + b + c + d + e + f + g + h + i + j ∧
    b ≤ a + b + c + d + e + f + g + h + i + j ∧
    c ≤ a + b + c + d + e + f + g + h + i + j ∧
    d ≤ a + b + c + d + e + f + g + h + i + j ∧
    e ≤ a + b + c + d + e + f + g + h + i + j ∧
    f ≤ a + b + c + d + e + f + g + h + i + j ∧
    g ≤ a + b + c + d + e + f + g + h + i + j ∧
    h + i ≤ a + b + c + d + e + f + g + h + i + j := by
  omega

private theorem nat_time_le_rpow {T L E e : ℕ} {r C : ℝ} (hT : T ≤ L ^ E * 2 ^ e)
    (hpow : ((2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ r) (hr : r ≤ C) :
    (T : ℝ) ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ C := by
  calc (T : ℝ) ≤ ((L ^ E * 2 ^ e : ℕ) : ℝ) := by exact_mod_cast hT
    _ = ((L ^ E : ℕ) : ℝ) * ((2 ^ e : ℕ) : ℝ) := by simp [Nat.cast_mul]
    _ = ((L : ℕ) : ℝ) ^ E * ((2 ^ e : ℕ) : ℝ) := by simp [Nat.cast_pow]
    _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ C :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr)
          (by positivity)

/-- **Theorem 1.1, both densities.** One machine returns `modelCountOn (Finset.range n)` on a
valid declared `k`-CNF and `0` otherwise. For `n ≥ 20` its time is
`(n + m) ^ O_k(1) · 2 ^ O_k(sharpCountingExponent n)` and its space is `(n + m) ^ O_k(1)`.
For each `D`, on `m ≤ D n` the same time is
`(n + m) ^ O_k(1) · 2 ^ O_{k,D}(boundedDensityExponent n)`. The degree does not depend on `D`. -/
theorem exists_theorem11Counter_boundedDensity (k : ℕ) (hk : 2 ≤ k) :
    ∃ (count : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (C e a b : ℕ),
      ComputableInO count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        x.2.modelCountOn (Finset.range x.1) else 0) ∧
      (∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
        (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1)) ∧
      (∀ D : ℕ, ∃ C' : ℕ, ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
        x.2.length ≤ D * x.1 →
        (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C' : ℝ) * boundedDensityExponent x.1)) ∧
      (∀ x, validDeclaredInput k x.1 x.2 = true →
        20 ≤ x.1 → S x ≤ a * (x.1 + x.2.length + 1) ^ b) := by
  obtain ⟨count11, T11, S11, C11, e11, a11, b11, h11, hval11, htime11, hspace11⟩ :=
    Theorem11Counter.exists_theorem11Counter k hk
  obtain ⟨countC, AC, eC, bC, hcountC, hC⟩ := exists_modelCounter_occurrences k
  obtain ⟨dG, _, hG⟩ := (computableInPolyTime_clauseNetworkBranch k).exists_degree
  obtain ⟨dS, _, hS⟩ := computableInPolyTime_declaredShift.exists_degree
  obtain ⟨dM, _, hM⟩ := binary_mul.exists_degree
  let encIn := encProd encUnary encCNF
  let encLen (x : ℕ × CNF ℕ) : ℕ := (encIn x).length + 1
  let raw (x : ℕ × CNF ℕ) : ℕ := countC x.2
  have hraw : ComputableInO raw encIn encNat
      (fun x => (encIn x).length +
        2 ^ (AC * (x.2.vars.length + 1) / Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) *
          ((encCNF x.2).length + 1) ^ eC)
      (fun x => (encIn x).length + ((encCNF x.2).length + 1) ^ bC) :=
    hC.comp (ComputableInO.snd encUnary encCNF)
  let clause (x : ℕ × CNF ℕ) : ℕ := declaredShift x * raw x
  have hpair := hS.inO.prod hraw
  have hclause : ComputableInO clause encIn encNat
      (fun x => encLen x ^ dS +
          ((encIn x).length +
            2 ^ (AC * (x.2.vars.length + 1) / Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) *
              ((encCNF x.2).length + 1) ^ eC) +
          ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM)
      (fun x => encLen x ^ dS +
          ((encIn x).length + ((encCNF x.2).length + 1) ^ bC) +
          ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM) := by
    simpa only [clause, Function.comp_def] using hM.inO.comp hpair
  let count (x : ℕ × CNF ℕ) : ℕ :=
    if clauseNetworkBranch k x then clause x else count11 x
  let T (x : ℕ × CNF ℕ) : ℕ :=
    encLen x ^ dG + if clauseNetworkBranch k x then
      encLen x ^ dS +
        ((encIn x).length +
          2 ^ (AC * (x.2.vars.length + 1) / Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) *
            ((encCNF x.2).length + 1) ^ eC) +
        ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM
    else T11 x
  let S (x : ℕ × CNF ℕ) : ℕ :=
    encLen x ^ dG + if clauseNetworkBranch k x then
      encLen x ^ dS + ((encIn x).length + ((encCNF x.2).length + 1) ^ bC) +
        ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM
    else S11 x
  have hcomp : ComputableInO count encIn encNat T S := by
    simpa only [count, T, S, Function.comp_def] using (hG.inO).ite hclause h11
  -- polynomial room, independent of `D`
  let eOf (d : ℕ) : ℕ := 30 ^ d * (k + 1) ^ ((k + 4) * d) + (k + 4) * d
  let eP : ℕ := 5 ^ dM + dM
  let E0 : ℕ :=
    eOf 1 + eOf dG + eOf dS + eOf eC + eOf bC + eP + e11 + a11 + b11 + 1
  let E : ℕ := E0 + 8
  let C : ℕ := max (AC * (128 * (k + 1) + 1)) (C11 + 1)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    nat_le_add10 (eOf 1) (eOf dG) (eOf dS) (eOf eC) (eOf bC) eP e11 a11 b11 1
  have hE_one : eOf 1 ≤ E0 := by simpa only [E0] using h1
  have hE_dG : eOf dG ≤ E0 := by simpa only [E0] using h2
  have hE_dS : eOf dS ≤ E0 := by simpa only [E0] using h3
  have hE_eC : eOf eC ≤ E0 := by simpa only [E0] using h4
  have hE_bC : eOf bC ≤ E0 := by simpa only [E0] using h5
  have hE_eP : eP ≤ E0 := by simpa only [E0] using h6
  have hE_e11 : e11 ≤ E0 := by simpa only [E0] using h7
  have hE_ab : a11 + b11 ≤ E0 := by simpa only [E0] using h8
  have hE_le : E0 ≤ E := by
    dsimp [E]; exact Nat.le_add_right _ _
  have hE5 : 5 + E0 ≤ E := by
    dsimp [E]; omega
  have hE2 : 2 + E0 ≤ E := by
    dsimp [E]; omega
  have hE_e11E : e11 ≤ E := hE_e11.trans hE_le
  refine ⟨count, T, S, C, E, 1, E, hcomp, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hbr : clauseNetworkBranch k x = true
    · have hv : validDeclaredInput k x.1 x.2 = true := by
        cases hvb : validDeclaredInput k x.1 x.2 with
        | true => rfl
        | false => simp [clauseNetworkBranch, hvb] at hbr
      obtain ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
      have hnum : x.2.numVars ≤ x.1 := by
        simpa [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub
      have hshift : declaredShift x = 2 ^ (x.1 - x.2.numVars) := rfl
      have hrawEq : raw x = x.2.modelCount := hcountC x.2 hw
      have hon := x.2.modelCountOn_eq_mul_modelCount (Finset.range x.1) hsub
      have hcountx : count x = clause x := by
        simp [count, hbr]
      have hclauseEq : clause x = declaredShift x * raw x := by
        simp [clause]
      rw [hcountx, hclauseEq, hshift, hrawEq, ite_eq_left hv, hon, Finset.card_range]
    · have hbr' : clauseNetworkBranch k x = false := by
        cases hbf : clauseNetworkBranch k x with
        | false => rfl
        | true => exact absurd hbf hbr
      simp [count, hbr', hval11]
  · intro x hn hv
    set L : ℕ := x.1 + x.2.length + 1
    have hL2 : 2 ≤ L := two_le_size hn
    have hencG : encLen x ^ dG ≤ L ^ E0 := by
      simpa [encLen, encIn] using
        (encPow_le (d := dG) hn hv).trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_dG)
    by_cases hbr : clauseNetworkBranch k x = true
    · have hν : x.2.length ≤ x.1 * Nat.clog 2 (Nat.clog 2 x.1) := by
        simpa [clauseNetworkBranch, hv] using hbr
      obtain ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
      have hnum : x.2.numVars ≤ x.1 := by
        simpa [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub
      have hN : x.2.vars.length ≤ k * x.1 * Nat.clog 2 (Nat.clog 2 x.1) := by
        calc x.2.vars.length ≤ k * x.2.length := CNF.length_vars_le_mul_length hw
          _ ≤ k * (x.1 * Nat.clog 2 (Nat.clog 2 x.1)) := Nat.mul_le_mul_left _ hν
          _ = k * x.1 * Nat.clog 2 (Nat.clog 2 x.1) := by rw [Nat.mul_assoc]
      have hq := occurrences_div_le_sharpCountingExponent hn hN
      set q := (x.2.vars.length + 1) / Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))
      have hpow2 := cast_occurrence_pow_le (A := AC) hq
      have hshiftLen : (encNat (declaredShift x)).length ≤ x.1 + 1 :=
        length_encNat_le_of_le_two_pow (by
          change 2 ^ (x.1 - x.2.numVars) ≤ 2 ^ x.1
          exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      have hrawLen : (encNat (raw x)).length ≤ x.1 + 1 :=
        length_encNat_le_of_le_two_pow (by
          rw [show raw x = x.2.modelCount from hcountC x.2 hw]
          exact (x.2.modelCount_le_two_pow_numVars).trans
            (Nat.pow_le_pow_right (by decide) hnum))
      have hpair : (encProd encNat encNat (declaredShift x, raw x)).length + 1 ≤ 5 * L := by
        have h1 : (declaredShift x).bits.length ≤ x.1 + 1 := by
          simpa [encNat] using hshiftLen
        have h2 : (raw x).bits.length ≤ x.1 + 1 := by
          simpa [encNat] using hrawLen
        rw [length_encProd, encNat]
        dsimp [L]
        omega
      have hpairPow : ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM ≤
          L ^ eP := by
        have hmul : (5 * L) ^ dM = 5 ^ dM * L ^ dM := Nat.mul_pow _ _ _
        exact ((Nat.pow_le_pow_left hpair dM).trans_eq hmul).trans (const_mul_le_pow hL2)
      have henc1 : encLen x ≤ L ^ E0 := by
        have h := (encPow_le (d := 1) hn hv).trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_one)
        simpa [encLen, encIn, Nat.pow_one] using h
      have hlenIn : (encIn x).length ≤ L ^ E0 := by
        have hle : (encIn x).length ≤ encLen x := by
          simp only [encLen]
          exact Nat.le_succ _
        exact hle.trans henc1
      have hcnf : ((encCNF x.2).length + 1) ^ eC ≤ L ^ E0 := by
        have hle : (encCNF x.2).length + 1 ≤ encLen x := by
          have hright := length_le_encProd_right encUnary encCNF x
          simp only [encLen, encIn] at hright ⊢
          omega
        calc ((encCNF x.2).length + 1) ^ eC ≤ encLen x ^ eC := Nat.pow_le_pow_left hle _
          _ ≤ L ^ E0 := by
            simpa [encLen, encIn] using
              (encPow_le (d := eC) hn hv).trans
                (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_eC)
      have hShift : encLen x ^ dS ≤ L ^ E0 := by
        simpa [encLen, encIn] using
          (encPow_le (d := dS) hn hv).trans
            (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_dS)
      have hpairE : ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM ≤
          L ^ E0 :=
        hpairPow.trans (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_eP)
      set eNat := AC * (x.2.vars.length + 1) /
        Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))
      set M := L ^ E0 * 2 ^ eNat with hM
      have hunit : L ^ E0 ≤ M :=
        Nat.le_mul_of_pos_right (L ^ E0)
          (by
            have hpow : 1 ≤ 2 ^ eNat := Nat.one_le_two_pow
            exact Nat.succ_le_iff.mp hpow)
      have hd : 2 ^ eNat * ((encCNF x.2).length + 1) ^ eC ≤ M := by
        calc 2 ^ eNat * ((encCNF x.2).length + 1) ^ eC
            ≤ 2 ^ eNat * L ^ E0 := Nat.mul_le_mul_left _ hcnf
          _ = L ^ E0 * 2 ^ eNat := Nat.mul_comm _ _
          _ = M := hM.symm
      have hTnat : T x ≤ 5 * M := by
        have hbrT : T x = encLen x ^ dG + (encLen x ^ dS +
            ((encIn x).length + 2 ^ eNat * ((encCNF x.2).length + 1) ^ eC) +
            ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM) := by
          simp [T, hbr, eNat]
        rw [hbrT]
        have ha := hencG.trans hunit
        have hb := hShift.trans hunit
        have hc := hlenIn.trans hunit
        have he := hpairE.trans hunit
        have hsum := Nat.add_le_add ha
          (Nat.add_le_add (Nat.add_le_add hb (Nat.add_le_add hc hd)) he)
        have hfive : M + (M + (M + M) + M) = 5 * M := by ring
        exact hsum.trans_eq hfive
      have hpolyExp : 5 * M ≤ L ^ E * 2 ^ eNat := by
        have h5 : 5 * L ^ E0 ≤ L ^ (5 + E0) := const_mul_le_pow hL2
        calc 5 * M = 5 * (L ^ E0 * 2 ^ eNat) := by rw [hM]
          _ = 5 * L ^ E0 * 2 ^ eNat := by rw [← Nat.mul_assoc]
          _ ≤ L ^ (5 + E0) * 2 ^ eNat := Nat.mul_le_mul_right _ h5
          _ ≤ L ^ E * 2 ^ eNat :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE5)
      have hExp : (eNat : ℝ) ≤ (C : ℝ) * sharpCountingExponent x.1 := by
        have hspos : 0 < Nat.sqrt (Nat.log 2 (x.2.vars.length + 2)) := by
          have : 1 ≤ Nat.sqrt (Nat.log 2 (x.2.vars.length + 2)) := by
            rw [Nat.le_sqrt]
            exact Nat.le_log_of_pow_le one_lt_two (by omega : 2 ≤ x.2.vars.length + 2)
          omega
        have hdiv := mul_div_le_mul_div_add (A := AC) (n := x.2.vars.length + 1) hspos
        have hqcast : (q : ℝ) ≤
            Nat.cast (x.2.vars.length + 1) /
              Nat.cast (Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) := by
          simp only [q]
          exact Nat.cast_div_le
        have hone : (1 : ℝ) ≤ sharpCountingExponent x.1 := one_le_sharpCountingExponent hn
        have hscale : ((128 * (k + 1) : ℕ) : ℝ) * sharpCountingExponent x.1 + 1 ≤
            ((128 * (k + 1) + 1 : ℕ) : ℝ) * sharpCountingExponent x.1 := by
          calc ((128 * (k + 1) : ℕ) : ℝ) * sharpCountingExponent x.1 + 1
              ≤ ((128 * (k + 1) : ℕ) : ℝ) * sharpCountingExponent x.1 +
                  sharpCountingExponent x.1 := by gcongr
            _ = ((128 * (k + 1) + 1 : ℕ) : ℝ) * sharpCountingExponent x.1 := by
                simp [Nat.cast_add, Nat.cast_mul]
                ring
        have hcoeff : (AC : ℝ) * (((128 * (k + 1) + 1 : ℕ) : ℝ) *
            sharpCountingExponent x.1) ≤ (C : ℝ) * sharpCountingExponent x.1 := by
          have hC : AC * (128 * (k + 1) + 1) ≤ C := le_max_left _ _
          calc (AC : ℝ) * (((128 * (k + 1) + 1 : ℕ) : ℝ) * sharpCountingExponent x.1)
              = ((AC * (128 * (k + 1) + 1) : ℕ) : ℝ) * sharpCountingExponent x.1 := by
                  simp [Nat.cast_mul]
                  ring
            _ ≤ (C : ℝ) * sharpCountingExponent x.1 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (sharpCountingExponent_nonneg _)
        calc (eNat : ℝ) ≤ ((AC * q + AC : ℕ) : ℝ) := by exact_mod_cast hdiv
          _ = (AC : ℝ) * (q : ℝ) + (AC : ℝ) := by simp [Nat.cast_add, Nat.cast_mul]
          _ ≤ (AC : ℝ) * (((x.2.vars.length + 1 : ℕ) : ℝ) /
                ↑(Nat.sqrt (Nat.log 2 (x.2.vars.length + 2)))) + (AC : ℝ) := by
              gcongr
          _ ≤ (AC : ℝ) * (((128 * (k + 1) : ℕ) : ℝ) * sharpCountingExponent x.1) +
                (AC : ℝ) := by gcongr
          _ = (AC : ℝ) * (((128 * (k + 1) : ℕ) : ℝ) * sharpCountingExponent x.1 + 1) := by ring
          _ ≤ (AC : ℝ) * (((128 * (k + 1) + 1 : ℕ) : ℝ) * sharpCountingExponent x.1) := by
              gcongr
          _ ≤ (C : ℝ) * sharpCountingExponent x.1 := hcoeff
      have hcast := nat_time_le_rpow (hTnat.trans hpolyExp) (cast_two_pow_le hExp) (le_refl _)
      simpa [L] using hcast
    · have hbr' : clauseNetworkBranch k x = false := by
        cases hbf : clauseNetworkBranch k x with
        | false => rfl
        | true => exact absurd hbf hbr
      have hT11 := htime11 x hn hv
      have hTeq : T x = encLen x ^ dG + T11 x := by simp [T, hbr']
      have hone : (1 : ℝ) ≤ sharpCountingExponent x.1 := one_le_sharpCountingExponent hn
      have hexp : (C11 : ℝ) * sharpCountingExponent x.1 + 1 ≤
          (C : ℝ) * sharpCountingExponent x.1 := by
        have hC : ((C11 + 1 : ℕ) : ℝ) ≤ (C : ℝ) := by
          exact_mod_cast (le_max_right _ _ : C11 + 1 ≤ C)
        calc (C11 : ℝ) * sharpCountingExponent x.1 + 1
            ≤ (C11 : ℝ) * sharpCountingExponent x.1 + sharpCountingExponent x.1 := by gcongr
          _ = ((C11 : ℝ) + 1) * sharpCountingExponent x.1 := by ring
          _ ≤ (C : ℝ) * sharpCountingExponent x.1 :=
              mul_le_mul_of_nonneg_right (by simpa [Nat.cast_add] using hC)
                (sharpCountingExponent_nonneg _)
      have hguard : ((encLen x ^ dG : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) ^ E := by
        exact_mod_cast hencG.trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_le)
      have h11b : (T11 x : ℝ) ≤ ((L : ℕ) : ℝ) ^ E *
          (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) := by
        have hbase : ((L : ℕ) : ℝ) ^ e11 ≤ ((L : ℕ) : ℝ) ^ E :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by dsimp [L]; omega)) hE_e11E
        calc (T11 x : ℝ)
            ≤ ((L : ℕ) : ℝ) ^ e11 * (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) := by
                simpa [L] using hT11
          _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) :=
              mul_le_mul_of_nonneg_right hbase (by positivity)
      calc (T x : ℝ)
          = ((encLen x ^ dG + T11 x : ℕ) : ℝ) := by rw [hTeq]
        _ = ((encLen x ^ dG : ℕ) : ℝ) + (T11 x : ℝ) := by simp [Nat.cast_add]
        _ ≤ ((L : ℕ) : ℝ) ^ E + ((L : ℕ) : ℝ) ^ E *
              (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) := add_le_add hguard h11b
        _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) +
              ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) := by
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) :=
              Real.one_le_rpow (by norm_num)
                (mul_nonneg (Nat.cast_nonneg _) (sharpCountingExponent_nonneg _))
            exact add_le_add
              (by
                calc ((L : ℕ) : ℝ) ^ E
                    = ((L : ℕ) : ℝ) ^ E * 1 := (mul_one _).symm
                  _ ≤ ((L : ℕ) : ℝ) ^ E *
                        (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) :=
                      mul_le_mul_of_nonneg_left h2
                        (pow_nonneg (Nat.cast_nonneg (L : ℕ)) E)) le_rfl
        _ = ((L : ℕ) : ℝ) ^ E *
              (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1 + 1) := by
            set A : ℝ := ((L : ℕ) : ℝ) ^ E
            set s : ℝ := (C11 : ℝ) * sharpCountingExponent x.1
            have hs : (2 : ℝ) ^ s * 2 = (2 : ℝ) ^ (s + 1) :=
              (Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) s).symm
            calc A * (2 : ℝ) ^ s + A * (2 : ℝ) ^ s
                = 2 * (A * (2 : ℝ) ^ s) := by rw [two_mul]
              _ = A * (2 * (2 : ℝ) ^ s) := by rw [mul_left_comm]
              _ = A * ((2 : ℝ) ^ s * 2) := by rw [mul_comm (2 : ℝ)]
              _ = A * (2 : ℝ) ^ (s + 1) := by rw [hs]
        _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
              (pow_nonneg (Nat.cast_nonneg _) _)
  · intro D
    refine ⟨max (AC * (128 * (k * D + 1) + 1)) (C11 * (D + 3) + 1), fun x hn hv hden => ?_⟩
    set L : ℕ := x.1 + x.2.length + 1
    have hL2 : 2 ≤ L := two_le_size hn
    set C' : ℕ := max (AC * (128 * (k * D + 1) + 1)) (C11 * (D + 3) + 1)
    by_cases hbr : clauseNetworkBranch k x = true
    · obtain ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
      have hnum : x.2.numVars ≤ x.1 := by
        simpa [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub
      have hN : x.2.vars.length ≤ (k * D) * x.1 := by
        calc x.2.vars.length ≤ k * x.2.length := CNF.length_vars_le_mul_length hw
          _ ≤ k * (D * x.1) := Nat.mul_le_mul_left _ hden
          _ = (k * D) * x.1 := by rw [Nat.mul_assoc]
      have hq := occurrences_div_le_boundedDensityExponent hn hN
      set q := (x.2.vars.length + 1) / Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))
      have hpow2 := cast_occurrence_pow_le (A := AC) hq
      have hencG : encLen x ^ dG ≤ L ^ E0 := by
        simpa [encLen, encIn] using
          (encPow_le (d := dG) hn hv).trans
            (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_dG)
      have henc1 : encLen x ≤ L ^ E0 := by
        have h := (encPow_le (d := 1) hn hv).trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_one)
        simpa [encLen, encIn, Nat.pow_one] using h
      have hlenIn : (encIn x).length ≤ L ^ E0 := by
        have hle : (encIn x).length ≤ encLen x := by
          simp only [encLen]
          exact Nat.le_succ _
        exact hle.trans henc1
      have hcnf : ((encCNF x.2).length + 1) ^ eC ≤ L ^ E0 := by
        have hle : (encCNF x.2).length + 1 ≤ encLen x := by
          have hright := length_le_encProd_right encUnary encCNF x
          simp only [encLen, encIn] at hright ⊢
          omega
        calc ((encCNF x.2).length + 1) ^ eC ≤ encLen x ^ eC := Nat.pow_le_pow_left hle _
          _ ≤ L ^ E0 := by
            simpa [encLen, encIn] using
              (encPow_le (d := eC) hn hv).trans
                (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_eC)
      have hShift : encLen x ^ dS ≤ L ^ E0 := by
        simpa [encLen, encIn] using
          (encPow_le (d := dS) hn hv).trans
            (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_dS)
      have hshiftLen : (encNat (declaredShift x)).length ≤ x.1 + 1 :=
        length_encNat_le_of_le_two_pow (by
          change 2 ^ (x.1 - x.2.numVars) ≤ 2 ^ x.1
          exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      have hrawLen : (encNat (raw x)).length ≤ x.1 + 1 :=
        length_encNat_le_of_le_two_pow (by
          rw [show raw x = x.2.modelCount from hcountC x.2 hw]
          exact (x.2.modelCount_le_two_pow_numVars).trans
            (Nat.pow_le_pow_right (by decide) hnum))
      have hpair : (encProd encNat encNat (declaredShift x, raw x)).length + 1 ≤ 5 * L := by
        have h1 : (declaredShift x).bits.length ≤ x.1 + 1 := by
          simpa [encNat] using hshiftLen
        have h2 : (raw x).bits.length ≤ x.1 + 1 := by
          simpa [encNat] using hrawLen
        rw [length_encProd, encNat]
        dsimp [L]
        omega
      have hpairPow : ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM ≤
          L ^ eP := by
        have hmul : (5 * L) ^ dM = 5 ^ dM * L ^ dM := Nat.mul_pow _ _ _
        exact ((Nat.pow_le_pow_left hpair dM).trans_eq hmul).trans (const_mul_le_pow hL2)
      have hpairE : ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM ≤
          L ^ E0 :=
        hpairPow.trans (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_eP)
      set eNat := AC * (x.2.vars.length + 1) /
        Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))
      set M := L ^ E0 * 2 ^ eNat with hM
      have hunit : L ^ E0 ≤ M :=
        Nat.le_mul_of_pos_right (L ^ E0)
          (by
            have hpow : 1 ≤ 2 ^ eNat := Nat.one_le_two_pow
            exact Nat.succ_le_iff.mp hpow)
      have hd : 2 ^ eNat * ((encCNF x.2).length + 1) ^ eC ≤ M := by
        calc 2 ^ eNat * ((encCNF x.2).length + 1) ^ eC
            ≤ 2 ^ eNat * L ^ E0 := Nat.mul_le_mul_left _ hcnf
          _ = L ^ E0 * 2 ^ eNat := Nat.mul_comm _ _
          _ = M := hM.symm
      have hTnat : T x ≤ 5 * M := by
        have hbrT : T x = encLen x ^ dG + (encLen x ^ dS +
            ((encIn x).length + 2 ^ eNat * ((encCNF x.2).length + 1) ^ eC) +
            ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM) := by
          simp [T, hbr, eNat]
        rw [hbrT]
        have ha := hencG.trans hunit
        have hb := hShift.trans hunit
        have hc := hlenIn.trans hunit
        have he := hpairE.trans hunit
        have hsum := Nat.add_le_add ha
          (Nat.add_le_add (Nat.add_le_add hb (Nat.add_le_add hc hd)) he)
        have hfive : M + (M + (M + M) + M) = 5 * M := by ring
        exact hsum.trans_eq hfive
      have hpolyExp : 5 * M ≤ L ^ E * 2 ^ eNat := by
        have h5 : 5 * L ^ E0 ≤ L ^ (5 + E0) := const_mul_le_pow hL2
        calc 5 * M = 5 * (L ^ E0 * 2 ^ eNat) := by rw [hM]
          _ = 5 * L ^ E0 * 2 ^ eNat := by rw [← Nat.mul_assoc]
          _ ≤ L ^ (5 + E0) * 2 ^ eNat := Nat.mul_le_mul_right _ h5
          _ ≤ L ^ E * 2 ^ eNat :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE5)
      have hExp : (eNat : ℝ) ≤ (C' : ℝ) * boundedDensityExponent x.1 := by
        have hspos : 0 < Nat.sqrt (Nat.log 2 (x.2.vars.length + 2)) := by
          have : 1 ≤ Nat.sqrt (Nat.log 2 (x.2.vars.length + 2)) := by
            rw [Nat.le_sqrt]
            exact Nat.le_log_of_pow_le one_lt_two (by omega : 2 ≤ x.2.vars.length + 2)
          omega
        have hdiv := mul_div_le_mul_div_add (A := AC) (n := x.2.vars.length + 1) hspos
        have hqcast : (q : ℝ) ≤
            Nat.cast (x.2.vars.length + 1) /
              Nat.cast (Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) := by
          simp only [q]
          exact Nat.cast_div_le
        have hone : (1 : ℝ) ≤ boundedDensityExponent x.1 := one_le_boundedDensityExponent hn
        have hscale : ((128 * (k * D + 1) : ℕ) : ℝ) * boundedDensityExponent x.1 + 1 ≤
            ((128 * (k * D + 1) + 1 : ℕ) : ℝ) * boundedDensityExponent x.1 := by
          calc ((128 * (k * D + 1) : ℕ) : ℝ) * boundedDensityExponent x.1 + 1
              ≤ ((128 * (k * D + 1) : ℕ) : ℝ) * boundedDensityExponent x.1 +
                  boundedDensityExponent x.1 := by gcongr
            _ = ((128 * (k * D + 1) + 1 : ℕ) : ℝ) * boundedDensityExponent x.1 := by
                simp [Nat.cast_add, Nat.cast_mul]
                ring
        have hcoeff : (AC : ℝ) * (((128 * (k * D + 1) + 1 : ℕ) : ℝ) *
            boundedDensityExponent x.1) ≤ (C' : ℝ) * boundedDensityExponent x.1 := by
          have hC : AC * (128 * (k * D + 1) + 1) ≤ C' := le_max_left _ _
          calc (AC : ℝ) * (((128 * (k * D + 1) + 1 : ℕ) : ℝ) * boundedDensityExponent x.1)
              = ((AC * (128 * (k * D + 1) + 1) : ℕ) : ℝ) * boundedDensityExponent x.1 := by
                  simp [Nat.cast_mul]
                  ring
            _ ≤ (C' : ℝ) * boundedDensityExponent x.1 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hC)
                  (boundedDensityExponent_nonneg _)
        calc (eNat : ℝ) ≤ ((AC * q + AC : ℕ) : ℝ) := by exact_mod_cast hdiv
          _ = (AC : ℝ) * (q : ℝ) + (AC : ℝ) := by simp [Nat.cast_add, Nat.cast_mul]
          _ ≤ (AC : ℝ) * (((x.2.vars.length + 1 : ℕ) : ℝ) /
                ↑(Nat.sqrt (Nat.log 2 (x.2.vars.length + 2)))) + (AC : ℝ) := by
              gcongr
          _ ≤ (AC : ℝ) * (((128 * (k * D + 1) : ℕ) : ℝ) * boundedDensityExponent x.1) +
                (AC : ℝ) := by gcongr
          _ = (AC : ℝ) * (((128 * (k * D + 1) : ℕ) : ℝ) * boundedDensityExponent x.1 + 1) := by
              ring
          _ ≤ (AC : ℝ) * (((128 * (k * D + 1) + 1 : ℕ) : ℝ) * boundedDensityExponent x.1) := by
              gcongr
          _ ≤ (C' : ℝ) * boundedDensityExponent x.1 := hcoeff
      have hcast := nat_time_le_rpow (hTnat.trans hpolyExp) (cast_two_pow_le hExp) (le_refl _)
      simpa [L] using hcast
    · have hbr' : clauseNetworkBranch k x = false := by
        cases hbf : clauseNetworkBranch k x with
        | false => rfl
        | true => exact absurd hbf hbr
      have hnot : ¬ x.2.length ≤ x.1 * Nat.clog 2 (Nat.clog 2 x.1) := by
        have hfalse : decide (x.2.length ≤ x.1 * Nat.clog 2 (Nat.clog 2 x.1)) = false := by
          simpa [clauseNetworkBranch, hv] using hbr'
        simpa using hfalse
      have hν : Nat.clog 2 (Nat.clog 2 x.1) < D := by
        have hlt : x.1 * Nat.clog 2 (Nat.clog 2 x.1) < x.2.length := Nat.lt_of_not_le hnot
        have hmul : x.1 * Nat.clog 2 (Nat.clog 2 x.1) < x.1 * D := by
          calc x.1 * Nat.clog 2 (Nat.clog 2 x.1) < x.2.length := hlt
            _ ≤ D * x.1 := hden
            _ = x.1 * D := Nat.mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hsmall : x.1 ≤ 2 ^ (2 ^ (D - 1)) :=
        le_two_pow_of_clog_clog_lt (by omega : 0 < D) hν
      have hlog : sharpCountingExponent x.1 ≤
          ((D : ℝ) + 3) * boundedDensityExponent x.1 := by
        have hbase := sharpCountingExponent_le_mul_boundedDensityExponent hsmall
        have hcast : ((D - 1 : ℕ) : ℝ) + 4 = (D : ℝ) + 3 := by
          rw [Nat.cast_sub (by omega : 1 ≤ D)]
          ring
        simpa [hcast] using hbase
      have hT11 := htime11 x hn hv
      have hTeq : T x = encLen x ^ dG + T11 x := by simp [T, hbr']
      have hencG : encLen x ^ dG ≤ L ^ E0 := by
        simpa [encLen, encIn] using
          (encPow_le (d := dG) hn hv).trans
            (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_dG)
      have hone : (1 : ℝ) ≤ boundedDensityExponent x.1 := one_le_boundedDensityExponent hn
      have hexp : (C11 : ℝ) * sharpCountingExponent x.1 + 1 ≤
          (C' : ℝ) * boundedDensityExponent x.1 := by
        have hC : ((C11 * (D + 3) + 1 : ℕ) : ℝ) ≤ (C' : ℝ) := by
          exact_mod_cast (le_max_right _ _ : C11 * (D + 3) + 1 ≤ C')
        calc (C11 : ℝ) * sharpCountingExponent x.1 + 1
            ≤ (C11 : ℝ) * (((D : ℝ) + 3) * boundedDensityExponent x.1) + 1 :=
                add_le_add_left (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg C11)) 1
          _ = (C11 : ℝ) * ((D : ℝ) + 3) * boundedDensityExponent x.1 + 1 := by ring
          _ ≤ (C11 : ℝ) * ((D : ℝ) + 3) * boundedDensityExponent x.1 +
                boundedDensityExponent x.1 :=
                add_le_add_right hone
                  ((C11 : ℝ) * ((D : ℝ) + 3) * boundedDensityExponent x.1)
          _ = ((C11 : ℝ) * ((D : ℝ) + 3) + 1) * boundedDensityExponent x.1 := by ring
          _ = ((C11 * (D + 3) + 1 : ℕ) : ℝ) * boundedDensityExponent x.1 := by
                simp [Nat.cast_mul, Nat.cast_add]
          _ ≤ (C' : ℝ) * boundedDensityExponent x.1 :=
                mul_le_mul_of_nonneg_right hC (boundedDensityExponent_nonneg _)
      have hguard : ((encLen x ^ dG : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) ^ E := by
        exact_mod_cast hencG.trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_le)
      have h11b : (T11 x : ℝ) ≤ ((L : ℕ) : ℝ) ^ E *
          (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) := by
        have hbase : ((L : ℕ) : ℝ) ^ e11 ≤ ((L : ℕ) : ℝ) ^ E :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by dsimp [L]; omega)) hE_e11E
        calc (T11 x : ℝ)
            ≤ ((L : ℕ) : ℝ) ^ e11 * (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) := by
                simpa [L] using hT11
          _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) :=
              mul_le_mul_of_nonneg_right hbase (by positivity)
      calc (T x : ℝ)
          = ((encLen x ^ dG + T11 x : ℕ) : ℝ) := by rw [hTeq]
        _ = ((encLen x ^ dG : ℕ) : ℝ) + (T11 x : ℝ) := by simp [Nat.cast_add]
        _ ≤ ((L : ℕ) : ℝ) ^ E + ((L : ℕ) : ℝ) ^ E *
              (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) := add_le_add hguard h11b
        _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) +
              ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) := by
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) :=
              Real.one_le_rpow (by norm_num)
                (mul_nonneg (Nat.cast_nonneg _) (sharpCountingExponent_nonneg _))
            exact add_le_add
              (by
                calc ((L : ℕ) : ℝ) ^ E
                    = ((L : ℕ) : ℝ) ^ E * 1 := (mul_one _).symm
                  _ ≤ ((L : ℕ) : ℝ) ^ E *
                        (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1) :=
                      mul_le_mul_of_nonneg_left h2
                        (pow_nonneg (Nat.cast_nonneg (L : ℕ)) E)) le_rfl
        _ = ((L : ℕ) : ℝ) ^ E *
              (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1 + 1) := by
            set A : ℝ := ((L : ℕ) : ℝ) ^ E
            set s : ℝ := (C11 : ℝ) * sharpCountingExponent x.1
            have hs : (2 : ℝ) ^ s * 2 = (2 : ℝ) ^ (s + 1) :=
              (Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) s).symm
            calc A * (2 : ℝ) ^ s + A * (2 : ℝ) ^ s
                = 2 * (A * (2 : ℝ) ^ s) := by rw [two_mul]
              _ = A * (2 * (2 : ℝ) ^ s) := by rw [mul_left_comm]
              _ = A * ((2 : ℝ) ^ s * 2) := by rw [mul_comm (2 : ℝ)]
              _ = A * (2 : ℝ) ^ (s + 1) := by rw [hs]
        _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C' : ℝ) * boundedDensityExponent x.1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
              (pow_nonneg (Nat.cast_nonneg _) _)
  · intro x hv hn
    set L : ℕ := x.1 + x.2.length + 1
    have hL2 : 2 ≤ L := two_le_size hn
    have hencG : encLen x ^ dG ≤ L ^ E0 := by
      simpa [encLen, encIn] using
        (encPow_le (d := dG) hn hv).trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_dG)
    by_cases hbr : clauseNetworkBranch k x = true
    · obtain ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
      have hnum : x.2.numVars ≤ x.1 := by
        simpa [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub
      have henc1 : encLen x ≤ L ^ E0 := by
        have h := (encPow_le (d := 1) hn hv).trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_one)
        simpa [encLen, encIn, Nat.pow_one] using h
      have hlenIn : (encIn x).length ≤ L ^ E0 := by
        have hle : (encIn x).length ≤ encLen x := by
          simp only [encLen]
          exact Nat.le_succ _
        exact hle.trans henc1
      have hbC : ((encCNF x.2).length + 1) ^ bC ≤ L ^ E0 := by
        have hle : (encCNF x.2).length + 1 ≤ encLen x := by
          have hright := length_le_encProd_right encUnary encCNF x
          simp only [encLen, encIn] at hright ⊢
          omega
        calc ((encCNF x.2).length + 1) ^ bC ≤ encLen x ^ bC := Nat.pow_le_pow_left hle _
          _ ≤ L ^ E0 := by
            simpa [encLen, encIn] using
              (encPow_le (d := bC) hn hv).trans
                (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_bC)
      have hShift : encLen x ^ dS ≤ L ^ E0 := by
        simpa [encLen, encIn] using
          (encPow_le (d := dS) hn hv).trans
            (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_dS)
      have hshiftLen : (encNat (declaredShift x)).length ≤ x.1 + 1 :=
        length_encNat_le_of_le_two_pow (by
          change 2 ^ (x.1 - x.2.numVars) ≤ 2 ^ x.1
          exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      have hrawLen : (encNat (raw x)).length ≤ x.1 + 1 :=
        length_encNat_le_of_le_two_pow (by
          rw [show raw x = x.2.modelCount from hcountC x.2 hw]
          exact (x.2.modelCount_le_two_pow_numVars).trans
            (Nat.pow_le_pow_right (by decide) hnum))
      have hpair : (encProd encNat encNat (declaredShift x, raw x)).length + 1 ≤ 5 * L := by
        have h1 : (declaredShift x).bits.length ≤ x.1 + 1 := by
          simpa [encNat] using hshiftLen
        have h2 : (raw x).bits.length ≤ x.1 + 1 := by
          simpa [encNat] using hrawLen
        rw [length_encProd, encNat]
        dsimp [L]
        omega
      have hpairE : ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM ≤
          L ^ E0 := by
        have hmul : (5 * L) ^ dM = 5 ^ dM * L ^ dM := Nat.mul_pow _ _ _
        exact (((Nat.pow_le_pow_left hpair dM).trans_eq hmul).trans
          (const_mul_le_pow hL2)).trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_eP)
      have hSnat : S x ≤ 5 * L ^ E0 := by
        have hbrS : S x = encLen x ^ dG + (encLen x ^ dS +
            ((encIn x).length + ((encCNF x.2).length + 1) ^ bC) +
            ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM) := by
          simp [S, hbr]
        rw [hbrS]
        have ha := hencG
        have hb := hShift
        have hc := hlenIn
        have hd := hbC
        have he := hpairE
        have hsum := Nat.add_le_add ha
          (Nat.add_le_add (Nat.add_le_add hb (Nat.add_le_add hc hd)) he)
        have hfive : L ^ E0 + (L ^ E0 + (L ^ E0 + L ^ E0) + L ^ E0) = 5 * L ^ E0 := by ring
        exact hsum.trans_eq hfive
      have hpow : 5 * L ^ E0 ≤ L ^ E :=
        (const_mul_le_pow hL2).trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE5)
      have hfinal : S x ≤ L ^ E := hSnat.trans hpow
      simpa [L, Nat.one_mul] using hfinal
    · have hbr' : clauseNetworkBranch k x = false := by
        cases hbf : clauseNetworkBranch k x with
        | false => rfl
        | true => exact absurd hbf hbr
      have hS11 := hspace11 x hv
      have h11s : S11 x ≤ L ^ E0 := by
        have hcoeff : a11 * L ^ b11 ≤ L ^ (a11 + b11) := const_mul_le_pow hL2
        exact (hS11.trans hcoeff).trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE_ab)
      have hSeq : S x = encLen x ^ dG + S11 x := by simp [S, hbr']
      have hsum : S x ≤ L ^ E0 + L ^ E0 := by
        rw [hSeq]
        exact Nat.add_le_add hencG h11s
      have htwo : L ^ E0 + L ^ E0 = 2 * L ^ E0 := by ring
      have hpow : 2 * L ^ E0 ≤ L ^ E :=
        (const_mul_le_pow hL2).trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hE2)
      have hfinal : S x ≤ L ^ E := (hsum.trans_eq htwo).trans hpow
      simpa [L, Nat.one_mul] using hfinal

end Cslib.Complexity.Theorem11BoundedDensity
