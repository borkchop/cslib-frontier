/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.BoundedDensityExponent
import CslibFrontier.Computability.Complexity.FineGrained.Theorem11Counter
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
public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.EncLen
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
result counts declared variables. The other arm is
`Theorem11Counter.exists_arbitraryDensityCounter`.
`boundedDensityExponent` is the shifted `n / √log n`, with defining equation
`boundedDensityExponent_mul_sqrt_eq`.

To our knowledge this is a formalization of OpenAI's argument. Fabio Dias and Yvens Lima,
arXiv:2611.00517, extract constants from the same bounded-density exponent; those constants are
not claimed here.

The statement differs from the paper in ways the `O_{k,D}` absorbs, and in the following ways it
does not hide: `n ≥ 20`; an input that fails `validDeclaredInput` returns `0`; logarithms are
natural and shifted by sixteen; the machine is a multi-tape Turing machine, as in
`exists_arbitraryDensityCounter`, rather than a bit-operation RAM; the clause network is the library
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
private def clauseNetworkBranch (k : ℕ) (x : ℕ × CNF ℕ) : Bool :=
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

/-- `(guardLen) ^ d ≤ (n + m + 1) ^ encDeg` for a valid declared input with `n ≥ 20`. -/
private abbrev encDeg (k d : ℕ) : ℕ := 2 * ((10 * k + 14) * d)

/-- Length of a declared pair encoding, plus one. -/
private abbrev guardLen (x : ℕ × CNF ℕ) : ℕ :=
  (encProd encUnary encCNF x).length + 1

/-- Clause-network time, after the branch guard. -/
private abbrev clauseTimeExpr (AC eC dS dM : ℕ) (raw : ℕ × CNF ℕ → ℕ)
    (x : ℕ × CNF ℕ) : ℕ :=
  guardLen x ^ dS +
    ((encProd encUnary encCNF x).length +
      2 ^ (AC * (x.2.vars.length + 1) / Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) *
        ((encCNF x.2).length + 1) ^ eC) +
    ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM

/-- Clause-network workspace, after the branch guard. -/
private abbrev clauseSpaceExpr (dS bC dM : ℕ) (raw : ℕ × CNF ℕ → ℕ)
    (x : ℕ × CNF ℕ) : ℕ :=
  guardLen x ^ dS +
    ((encProd encUnary encCNF x).length + ((encCNF x.2).length + 1) ^ bC) +
    ((encProd encNat encNat (declaredShift x, raw x)).length + 1) ^ dM

private theorem encPow_le {k d n : ℕ} {φ : CNF ℕ} (hn : 20 ≤ n)
    (hv : validDeclaredInput k n φ = true) :
    guardLen (n, φ) ^ d ≤ (n + φ.length + 1) ^ encDeg k d := by
  have ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
  have hlit (c : Clause ℕ) (hc : c ∈ φ) (lit : ℕ × Bool) (hl : lit ∈ c) :
      (encProd encNat encBool lit).length ≤ 2 * n + 4 := by
    rw [length_encProd]
    have hvlt : lit.1 < n := by
      have hvmem : lit.1 ∈ φ.vars := CNF.mem_vars.2 ⟨c, hc, lit.2, hl⟩
      exact Finset.mem_range.mp (hsub (List.mem_toFinset.mpr hvmem))
    have hsize : (encNat lit.1).length ≤ lit.1 := by
      change (Nat.bits lit.1).length ≤ lit.1
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr lit.1.lt_two_pow_self
    have hbool : (encBool lit.2).length ≤ 1 := by simp [encBool]
    omega
  have hclause (c : Clause ℕ) (hc : c ∈ φ) :
      (encList (encProd encNat encBool) c).length ≤ (k + 1) * (4 * n + 9) := by
    calc _ ≤ c.length * (2 * (2 * n + 4) + 1) := length_encList_le _ _ (hlit c hc)
      _ = c.length * (4 * n + 9) := by ring
      _ ≤ k * (4 * n + 9) := Nat.mul_le_mul_right _ (hw c hc)
      _ ≤ (k + 1) * (4 * n + 9) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hcnf : (encCNF φ).length ≤ φ.length * (2 * ((k + 1) * (4 * n + 9)) + 1) :=
    length_encList_le _ φ fun c hc => hclause c hc
  set L := n + φ.length + 1
  set B := n + φ.length + 2
  have hL : 2 ≤ L := two_le_size hn
  have hB2 : 2 ≤ B := by omega
  have hpair : guardLen (n, φ) = 2 * n + 2 + (encCNF φ).length := by
    unfold guardLen
    rw [length_encProd]
    enc_len
  have hwide : 2 * ((k + 1) * (4 * n + 9)) + 1 ≤ (10 * (k + 1) + 1) * B := by
    have : (k + 1) * (4 * n + 9) ≤ (k + 1) * (5 * B) := by
      gcongr
      omega
    nlinarith
  have hquad : guardLen (n, φ) ≤ (10 * k + 12) * B ^ 2 := by
    have hsq : 2 * B ≤ B ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hB2
    have hm : φ.length ≤ B := by omega
    calc guardLen (n, φ)
        = 2 * n + 2 + (encCNF φ).length := hpair
      _ ≤ 2 * B + φ.length * (2 * ((k + 1) * (4 * n + 9)) + 1) := by omega
      _ ≤ 2 * B + φ.length * ((10 * (k + 1) + 1) * B) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hwide) _
      _ ≤ B ^ 2 + (10 * (k + 1) + 1) * B ^ 2 := by
          have hmul : φ.length * ((10 * (k + 1) + 1) * B) ≤
              (10 * (k + 1) + 1) * B ^ 2 := by
            rw [Nat.mul_left_comm]
            refine Nat.mul_le_mul_left _ ?_
            rw [Nat.pow_two]
            exact Nat.mul_le_mul_right _ hm
          exact Nat.add_le_add hsq hmul
      _ = (10 * k + 12) * B ^ 2 := by ring
  have hpowB : guardLen (n, φ) ≤ B ^ (10 * k + 14) :=
    hquad.trans (const_mul_le_pow hB2)
  have hBL : B ≤ L ^ 2 := by
    have hstep : B ≤ 2 * L := by omega
    have hsq : 2 * L ≤ L ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right L hL
    exact hstep.trans hsq
  calc guardLen (n, φ) ^ d
      ≤ (B ^ (10 * k + 14)) ^ d := Nat.pow_le_pow_left hpowB d
    _ ≤ ((L ^ 2) ^ (10 * k + 14)) ^ d :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left hBL _) d
    _ = L ^ encDeg k d := by rw [← Nat.pow_mul, ← Nat.pow_mul]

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

/-- Polynomial degree budget, independent of the density `D`. -/
private abbrev room (k dG dS eC bC dM e11 a11 b11 : ℕ) : ℕ :=
  encDeg k 1 + encDeg k dG + encDeg k dS + encDeg k eC + encDeg k bC +
    (5 ^ dM + dM) + e11 + a11 + b11 + 1

private theorem deg_le_room {k dG dS eC bC dM e11 a11 b11 E0 : ℕ}
    (hE0 : E0 = room k dG dS eC bC dM e11 a11 b11) :
    encDeg k 1 ≤ E0 ∧ encDeg k dG ≤ E0 ∧ encDeg k dS ≤ E0 ∧ encDeg k eC ≤ E0 ∧
      encDeg k bC ≤ E0 ∧ 5 ^ dM + dM ≤ E0 ∧ e11 ≤ E0 ∧ a11 + b11 ≤ E0 := by
  subst hE0
  exact nat_le_add10 (encDeg k 1) (encDeg k dG) (encDeg k dS) (encDeg k eC) (encDeg k bC)
    (5 ^ dM + dM) e11 a11 b11 1

private theorem roomSpan {E0 E : ℕ} (h : E = E0 + 8) :
    E0 ≤ E ∧ 5 + E0 ≤ E ∧ 2 + E0 ≤ E := by
  subst h
  omega

private theorem branch_eq_false {k : ℕ} {x : ℕ × CNF ℕ}
    (h : ¬ clauseNetworkBranch k x = true) : clauseNetworkBranch k x = false := by
  cases hb : clauseNetworkBranch k x with
  | false => rfl
  | true => exact absurd hb h

/-- Encoding length, clause encoding, and the `(shift, count)` pair are polynomial in `n + m`. -/
private theorem clausePieces_le {k n dG dS dC dM E0 : ℕ} {φ : CNF ℕ} {raw : ℕ}
    (hn : 20 ≤ n) (hv : validDeclaredInput k n φ = true) (hraw : raw = φ.modelCount)
    (hG : encDeg k dG ≤ E0) (hS : encDeg k dS ≤ E0) (h1 : encDeg k 1 ≤ E0)
    (hC : encDeg k dC ≤ E0) (hP : 5 ^ dM + dM ≤ E0) :
    guardLen (n, φ) ^ dG ≤ (n + φ.length + 1) ^ E0 ∧
      guardLen (n, φ) ^ dS ≤ (n + φ.length + 1) ^ E0 ∧
      (encProd encUnary encCNF (n, φ)).length ≤ (n + φ.length + 1) ^ E0 ∧
      ((encCNF φ).length + 1) ^ dC ≤ (n + φ.length + 1) ^ E0 ∧
      ((encProd encNat encNat (declaredShift (n, φ), raw)).length + 1) ^ dM ≤
        (n + φ.length + 1) ^ E0 := by
  set L := n + φ.length + 1
  have hpos : 0 < L := by dsimp [L]; omega
  have hL : 2 ≤ L := two_le_size hn
  have lift {d : ℕ} (hd : encDeg k d ≤ E0) : guardLen (n, φ) ^ d ≤ L ^ E0 :=
    (encPow_le (d := d) hn hv).trans (Nat.pow_le_pow_right hpos hd)
  have hlen : (encProd encUnary encCNF (n, φ)).length ≤ L ^ E0 := by
    have hbase : guardLen (n, φ) ≤ L ^ E0 := by simpa [Nat.pow_one] using lift h1
    exact (Nat.le_succ _).trans hbase
  have hc : ((encCNF φ).length + 1) ^ dC ≤ L ^ E0 := by
    have hle : (encCNF φ).length + 1 ≤ guardLen (n, φ) := by
      have hright := length_le_encProd_right encUnary encCNF (n, φ)
      simp only [guardLen] at hright ⊢
      omega
    exact (Nat.pow_le_pow_left hle dC).trans (lift hC)
  have hsub := (validDeclaredInput_eq_true_iff.mp hv).2
  have hnum : φ.numVars ≤ n := by
    simpa [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub
  have hshiftLen : (encNat (declaredShift (n, φ))).length ≤ n + 1 :=
    length_encNat_le_of_le_two_pow
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le n φ.numVars))
  have hrawLen : (encNat raw).length ≤ n + 1 :=
    length_encNat_le_of_le_two_pow (by
      rw [hraw]
      exact (φ.modelCount_le_two_pow_numVars).trans
        (Nat.pow_le_pow_right (by decide) hnum))
  have hpair : (encProd encNat encNat (declaredShift (n, φ), raw)).length + 1 ≤ 5 * L := by
    have hb1 : (declaredShift (n, φ)).bits.length ≤ n + 1 := by
      simpa [encNat] using hshiftLen
    have hb2 : raw.bits.length ≤ n + 1 := by simpa [encNat] using hrawLen
    rw [length_encProd, encNat]
    dsimp [L]
    omega
  have hpairE : ((encProd encNat encNat (declaredShift (n, φ), raw)).length + 1) ^ dM ≤
      L ^ E0 := by
    have hmul : (5 * L) ^ dM = 5 ^ dM * L ^ dM := Nat.mul_pow _ _ _
    exact (((Nat.pow_le_pow_left hpair dM).trans_eq hmul).trans (const_mul_le_pow hL)).trans
      (Nat.pow_le_pow_right hpos hP)
  exact ⟨lift hG, lift hS, hlen, hc, hpairE⟩

/-- Five polynomial pieces, one of them multiplied by `2 ^ e`, fit in `L ^ E · 2 ^ e`. -/
private theorem fiveClock_le {L E0 E e a b c d f : ℕ} (hL : 2 ≤ L) (h5 : 5 + E0 ≤ E)
    (ha : a ≤ L ^ E0) (hb : b ≤ L ^ E0) (hc : c ≤ L ^ E0) (hd : d ≤ L ^ E0)
    (hf : f ≤ L ^ E0) : a + (b + (c + 2 ^ e * d) + f) ≤ L ^ E * 2 ^ e := by
  set M := L ^ E0 * 2 ^ e
  have hone : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hunit {t : ℕ} (ht : t ≤ L ^ E0) : t ≤ M := by
    calc t = t * 1 := (Nat.mul_one t).symm
      _ ≤ t * 2 ^ e := Nat.mul_le_mul_left t hone
      _ ≤ L ^ E0 * 2 ^ e := Nat.mul_le_mul_right (2 ^ e) ht
  have hprod : 2 ^ e * d ≤ M := by
    calc 2 ^ e * d ≤ 2 ^ e * L ^ E0 := Nat.mul_le_mul_left _ hd
      _ = M := Nat.mul_comm _ _
  have hsum : a + (b + (c + 2 ^ e * d) + f) ≤ M + (M + (M + M) + M) :=
    Nat.add_le_add (hunit ha)
      (Nat.add_le_add (Nat.add_le_add (hunit hb) (Nat.add_le_add (hunit hc) hprod))
        (hunit hf))
  have hfive : M + (M + (M + M) + M) = 5 * M := by ring
  have hmul : 5 * M = 5 * L ^ E0 * 2 ^ e := by simp [M, Nat.mul_assoc]
  have hpow : 5 * L ^ E0 ≤ L ^ E :=
    (const_mul_le_pow hL).trans (Nat.pow_le_pow_right (by omega) h5)
  calc a + (b + (c + 2 ^ e * d) + f) ≤ 5 * M := hsum.trans_eq hfive
    _ = 5 * L ^ E0 * 2 ^ e := hmul
    _ ≤ L ^ E * 2 ^ e := Nat.mul_le_mul_right _ hpow

/-- The occurrence-machine exponent is at most `C` times the supplied scale. -/
private theorem clauseBranchTime_le {k AC eC dG dS dM E0 E C K : ℕ} {x : ℕ × CNF ℕ}
    {raw : ℕ × CNF ℕ → ℕ} {T : ℕ × CNF ℕ → ℕ} {scale : ℝ}
    (hn : 20 ≤ x.1) (hv : validDeclaredInput k x.1 x.2 = true) (hraw : raw x = x.2.modelCount)
    (hT : T x = guardLen x ^ dG + clauseTimeExpr AC eC dS dM raw x)
    (hG : encDeg k dG ≤ E0) (hS : encDeg k dS ≤ E0) (h1 : encDeg k 1 ≤ E0)
    (hCe : encDeg k eC ≤ E0) (hP : 5 ^ dM + dM ≤ E0) (h5 : 5 + E0 ≤ E)
    (hquot : ((x.2.vars.length + 1 : ℕ) : ℝ) /
        ↑(Nat.sqrt (Nat.log 2 (x.2.vars.length + 2))) ≤ ((K : ℕ) : ℝ) * scale)
    (hone : (1 : ℝ) ≤ scale) (hnn : 0 ≤ scale) (hC : AC * (K + 1) ≤ C) :
    (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ E *
      (2 : ℝ) ^ ((C : ℝ) * scale) := by
  set L : ℕ := x.1 + x.2.length + 1
  set N := x.2.vars.length
  set s := Nat.sqrt (Nat.log 2 (N + 2))
  set q := (N + 1) / s
  set eNat := AC * (N + 1) / s
  obtain ⟨ha, hb, hc, hd, hf⟩ :=
    clausePieces_le (raw := raw x) hn hv hraw hG hS h1 hCe hP
  have hTnat : T x ≤ L ^ E * 2 ^ eNat := by
    rw [hT, clauseTimeExpr, guardLen]
    exact fiveClock_le (two_le_size hn) h5 ha hb hc hd hf
  have hExp : (eNat : ℝ) ≤ (C : ℝ) * scale := by
    have hspos : 0 < s := by
      have hsqrt : 1 ≤ s := by
        rw [Nat.le_sqrt]
        exact Nat.le_log_of_pow_le one_lt_two (by omega : 2 ≤ N + 2)
      omega
    have hdiv := mul_div_le_mul_div_add (A := AC) (n := N + 1) (s := s) hspos
    have hqcast : (q : ℝ) ≤ Nat.cast (N + 1) / Nat.cast s := by
      simp only [q]
      exact Nat.cast_div_le
    have hscale : ((K : ℕ) : ℝ) * scale + 1 ≤ ((K + 1 : ℕ) : ℝ) * scale := by
      calc ((K : ℕ) : ℝ) * scale + 1 ≤ ((K : ℕ) : ℝ) * scale + scale := by gcongr
        _ = ((K + 1 : ℕ) : ℝ) * scale := by simp [Nat.cast_add]; ring
    have hcoeff : (AC : ℝ) * (((K + 1 : ℕ) : ℝ) * scale) ≤ (C : ℝ) * scale := by
      calc (AC : ℝ) * (((K + 1 : ℕ) : ℝ) * scale)
          = ((AC * (K + 1) : ℕ) : ℝ) * scale := by simp [Nat.cast_mul]; ring
        _ ≤ (C : ℝ) * scale := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hnn
    calc (eNat : ℝ) ≤ ((AC * q + AC : ℕ) : ℝ) := by exact_mod_cast hdiv
      _ = (AC : ℝ) * (q : ℝ) + (AC : ℝ) := by simp [Nat.cast_add, Nat.cast_mul]
      _ ≤ (AC : ℝ) * (Nat.cast (N + 1) / Nat.cast s) + (AC : ℝ) := by gcongr
      _ ≤ (AC : ℝ) * (((K : ℕ) : ℝ) * scale) + (AC : ℝ) := by gcongr
      _ = (AC : ℝ) * (((K : ℕ) : ℝ) * scale + 1) := by ring
      _ ≤ (AC : ℝ) * (((K + 1 : ℕ) : ℝ) * scale) := by gcongr
      _ ≤ (C : ℝ) * scale := hcoeff
  have hcast := nat_time_le_rpow hTnat (cast_two_pow_le hExp) (le_refl _)
  simpa [L] using hcast

/-- Turn a `2 ^ (C₁₁ · sharp)` bound into `2 ^ (C · scale)` once the exponent has room for `+ 1`. -/
private theorem parityBranchTime_le {k dG E0 E e11 C11 C : ℕ} {x : ℕ × CNF ℕ}
    {T T11 : ℕ × CNF ℕ → ℕ} {sharp scale : ℝ}
    (hn : 20 ≤ x.1) (hv : validDeclaredInput k x.1 x.2 = true)
    (hT : T x = guardLen x ^ dG + T11 x)
    (hT11 : (T11 x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e11 *
      (2 : ℝ) ^ ((C11 : ℝ) * sharp))
    (hG : encDeg k dG ≤ E0) (hEle : E0 ≤ E) (he11 : e11 ≤ E)
    (hexp : (C11 : ℝ) * sharp + 1 ≤ (C : ℝ) * scale) (hnn : 0 ≤ sharp) :
    (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C : ℝ) * scale) := by
  set L : ℕ := x.1 + x.2.length + 1
  have hguard : ((guardLen x ^ dG : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) ^ E := by
    exact_mod_cast
      ((encPow_le (d := dG) hn hv).trans
          (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hG)).trans
        (Nat.pow_le_pow_right (by dsimp [L]; omega : 0 < L) hEle)
  have h11b : (T11 x : ℝ) ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharp) := by
    have hbase : ((L : ℕ) : ℝ) ^ e11 ≤ ((L : ℕ) : ℝ) ^ E :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by dsimp [L]; omega)) he11
    calc (T11 x : ℝ) ≤ ((L : ℕ) : ℝ) ^ e11 * (2 : ℝ) ^ ((C11 : ℝ) * sharp) := by
          simpa [L] using hT11
      _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharp) :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
  calc (T x : ℝ) = ((guardLen x ^ dG + T11 x : ℕ) : ℝ) := by rw [hT]
    _ = ((guardLen x ^ dG : ℕ) : ℝ) + (T11 x : ℝ) := by simp [Nat.cast_add]
    _ ≤ ((L : ℕ) : ℝ) ^ E + ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharp) :=
        add_le_add hguard h11b
    _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharp) +
          ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharp) := by
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((C11 : ℝ) * sharp) :=
          Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hnn)
        exact add_le_add
          (by
            calc ((L : ℕ) : ℝ) ^ E = ((L : ℕ) : ℝ) ^ E * 1 := (mul_one _).symm
              _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharp) :=
                  mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg (L : ℕ)) E))
          le_rfl
    _ = ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C11 : ℝ) * sharp + 1) := by
        set A : ℝ := ((L : ℕ) : ℝ) ^ E
        set s : ℝ := (C11 : ℝ) * sharp
        have hs : (2 : ℝ) ^ s * 2 = (2 : ℝ) ^ (s + 1) :=
          (Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) s).symm
        calc A * (2 : ℝ) ^ s + A * (2 : ℝ) ^ s = 2 * (A * (2 : ℝ) ^ s) := by rw [two_mul]
          _ = A * (2 * (2 : ℝ) ^ s) := by rw [mul_left_comm]
          _ = A * ((2 : ℝ) ^ s * 2) := by rw [mul_comm (2 : ℝ)]
          _ = A * (2 : ℝ) ^ (s + 1) := by rw [hs]
    _ ≤ ((L : ℕ) : ℝ) ^ E * (2 : ℝ) ^ ((C : ℝ) * scale) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
          (pow_nonneg (Nat.cast_nonneg _) _)

private theorem sharpParityExp {C11 C : ℕ} {sharp : ℝ} (hone : (1 : ℝ) ≤ sharp)
    (hnn : 0 ≤ sharp) (hC : C11 + 1 ≤ C) :
    (C11 : ℝ) * sharp + 1 ≤ (C : ℝ) * sharp := by
  calc (C11 : ℝ) * sharp + 1 ≤ (C11 : ℝ) * sharp + sharp := by gcongr
    _ = ((C11 : ℝ) + 1) * sharp := by ring
    _ ≤ (C : ℝ) * sharp :=
        mul_le_mul_of_nonneg_right (by simpa [Nat.cast_add] using (by exact_mod_cast hC)) hnn

private theorem boundedParityExp {C11 C' D n : ℕ} (hn : 20 ≤ n) (hD : 0 < D)
    (hν : Nat.clog 2 (Nat.clog 2 n) < D) (hC : C11 * (D + 3) + 1 ≤ C') :
    (C11 : ℝ) * sharpCountingExponent n + 1 ≤ (C' : ℝ) * boundedDensityExponent n := by
  set s := sharpCountingExponent n
  set b := boundedDensityExponent n
  have hone : (1 : ℝ) ≤ b := one_le_boundedDensityExponent hn
  have hsharp := sharpCountingExponent_le_mul_boundedDensityExponent (D := D - 1)
    (le_two_pow_of_clog_clog_lt hD hν)
  have hsum : ((D - 1 : ℕ) : ℝ) + 4 = ((D + 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (D - 1) + 4 = D + 3)
  have hfac : s ≤ ((D + 3 : ℕ) : ℝ) * b := by simpa [hsum] using hsharp
  calc (C11 : ℝ) * s + 1 ≤ (C11 : ℝ) * (((D + 3 : ℕ) : ℝ) * b) + b :=
      add_le_add (mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)) hone
    _ = ((C11 * (D + 3) + 1 : ℕ) : ℝ) * b := by simp [Nat.cast_mul, Nat.cast_add]; ring
    _ ≤ (C' : ℝ) * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hC)
        (boundedDensityExponent_nonneg _)

private theorem branchCount_eq {k : ℕ} {count count11 : ℕ × CNF ℕ → ℕ} {countC : CNF ℕ → ℕ}
    {raw : ℕ × CNF ℕ → ℕ}
    (hcount : ∀ x, count x =
      if clauseNetworkBranch k x then declaredShift x * raw x else count11 x)
    (hraw : ∀ x, raw x = countC x.2)
    (hval11 : ∀ x, count11 x = if validDeclaredInput k x.1 x.2 then
      x.2.modelCountOn (Finset.range x.1) else 0)
    (hcountC : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → countC φ = φ.modelCount) :
    ∀ x, count x = if validDeclaredInput k x.1 x.2 then
      x.2.modelCountOn (Finset.range x.1) else 0 := by
  intro x
  by_cases hbr : clauseNetworkBranch k x = true
  · have hv : validDeclaredInput k x.1 x.2 = true := by
      cases hvb : validDeclaredInput k x.1 x.2 with
      | true => rfl
      | false => simp [clauseNetworkBranch, hvb] at hbr
    obtain ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
    have hshift : declaredShift x = 2 ^ (x.1 - x.2.numVars) := rfl
    have hrawEq : raw x = x.2.modelCount := by rw [hraw, hcountC x.2 hw]
    have hon := x.2.modelCountOn_eq_mul_modelCount (Finset.range x.1) hsub
    have hcx : count x = declaredShift x * raw x := by simp [hcount, hbr]
    rw [hcx, hshift, hrawEq, ite_eq_left hv, hon, Finset.card_range]
  · simp [hcount, branch_eq_false hbr, hval11]

private theorem sharpBranchTime_le {k AC eC dG dS dM bC E0 E C C11 e11 a11 b11 : ℕ}
    {T T11 : ℕ × CNF ℕ → ℕ} {raw : ℕ × CNF ℕ → ℕ} {countC : CNF ℕ → ℕ}
    (hTtrue : ∀ x, clauseNetworkBranch k x = true →
      T x = guardLen x ^ dG + clauseTimeExpr AC eC dS dM raw x)
    (hTfalse : ∀ x, clauseNetworkBranch k x = false → T x = guardLen x ^ dG + T11 x)
    (hraw : ∀ x, raw x = countC x.2)
    (hcountC : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → countC φ = φ.modelCount)
    (htime11 : ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
      (T11 x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e11 *
        (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1))
    (hE0 : E0 = room k dG dS eC bC dM e11 a11 b11) (hE : E = E0 + 8)
    (hCclause : AC * (128 * (k + 1) + 1) ≤ C) (hCpar : C11 + 1 ≤ C) :
    ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
      (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ E *
        (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1) := by
  obtain ⟨h1, hG, hS, hCe, _, hP, he0, _⟩ := deg_le_room hE0
  obtain ⟨hEle, h5, _⟩ := roomSpan hE
  intro x hn hv
  by_cases hbr : clauseNetworkBranch k x = true
  · obtain ⟨hw, _⟩ := validDeclaredInput_eq_true_iff.mp hv
    have hN : x.2.vars.length ≤ k * x.1 * Nat.clog 2 (Nat.clog 2 x.1) := by
      simpa [Nat.mul_assoc] using (CNF.length_vars_le_mul_length hw).trans
        (Nat.mul_le_mul_left k (by simpa [clauseNetworkBranch, hv] using hbr))
    exact clauseBranchTime_le hn hv (by rw [hraw x, hcountC x.2 hw]) (hTtrue x hbr)
      hG hS h1 hCe hP h5 (occurrences_div_le_sharpCountingExponent (B := k) hn hN)
      (one_le_sharpCountingExponent hn) (sharpCountingExponent_nonneg _) hCclause
  · exact parityBranchTime_le hn hv (hTfalse x (branch_eq_false hbr)) (htime11 x hn hv)
      hG hEle (he0.trans hEle) (sharpParityExp (one_le_sharpCountingExponent hn)
      (sharpCountingExponent_nonneg _) hCpar) (sharpCountingExponent_nonneg _)

private theorem boundedBranchTime_le {k AC eC dG dS dM bC E0 E C11 e11 a11 b11 : ℕ}
    {T T11 : ℕ × CNF ℕ → ℕ} {raw : ℕ × CNF ℕ → ℕ} {countC : CNF ℕ → ℕ}
    (hTtrue : ∀ x, clauseNetworkBranch k x = true →
      T x = guardLen x ^ dG + clauseTimeExpr AC eC dS dM raw x)
    (hTfalse : ∀ x, clauseNetworkBranch k x = false → T x = guardLen x ^ dG + T11 x)
    (hraw : ∀ x, raw x = countC x.2)
    (hcountC : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → countC φ = φ.modelCount)
    (htime11 : ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
      (T11 x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e11 *
        (2 : ℝ) ^ ((C11 : ℝ) * sharpCountingExponent x.1))
    (hE0 : E0 = room k dG dS eC bC dM e11 a11 b11) (hE : E = E0 + 8) :
    ∀ D : ℕ, ∃ C' : ℕ, ∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
      x.2.length ≤ D * x.1 →
      (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ E *
        (2 : ℝ) ^ ((C' : ℝ) * boundedDensityExponent x.1) := by
  obtain ⟨h1, hG, hS, hCe, _, hP, he0, _⟩ := deg_le_room hE0
  obtain ⟨hEle, h5, _⟩ := roomSpan hE
  intro D
  refine ⟨max (AC * (128 * (k * D + 1) + 1)) (C11 * (D + 3) + 1), fun x hn hv hden => ?_⟩
  set C' : ℕ := max (AC * (128 * (k * D + 1) + 1)) (C11 * (D + 3) + 1)
  by_cases hbr : clauseNetworkBranch k x = true
  · obtain ⟨hw, _⟩ := validDeclaredInput_eq_true_iff.mp hv
    have hN : x.2.vars.length ≤ (k * D) * x.1 := by
      calc x.2.vars.length ≤ k * x.2.length := CNF.length_vars_le_mul_length hw
        _ ≤ k * (D * x.1) := Nat.mul_le_mul_left _ hden
        _ = (k * D) * x.1 := by rw [Nat.mul_assoc]
    exact clauseBranchTime_le hn hv (by rw [hraw x, hcountC x.2 hw]) (hTtrue x hbr)
      hG hS h1 hCe hP h5 (occurrences_div_le_boundedDensityExponent hn hN)
      (one_le_boundedDensityExponent hn) (boundedDensityExponent_nonneg _)
      (le_max_left _ _ : AC * (128 * (k * D + 1) + 1) ≤ C')
  · have hbr' := branch_eq_false hbr
    by_cases hD0 : D = 0
    · have hm : x.2.length = 0 := by
        have hle : x.2.length ≤ 0 := by simpa [hD0] using hden
        omega
      have htrue : clauseNetworkBranch k x = true := by simp [clauseNetworkBranch, hv, hm]
      exact absurd htrue hbr
    · have hD : 0 < D := by omega
      have hnot : ¬ x.2.length ≤ x.1 * Nat.clog 2 (Nat.clog 2 x.1) := by
        intro hle
        have htrue : clauseNetworkBranch k x = true := by simp [clauseNetworkBranch, hv, hle]
        exact hbr htrue
      have hlt : x.1 * Nat.clog 2 (Nat.clog 2 x.1) < x.2.length := Nat.lt_of_not_le hnot
      have hmul : x.1 * Nat.clog 2 (Nat.clog 2 x.1) < x.1 * D :=
        lt_of_lt_of_le hlt (hden.trans_eq (Nat.mul_comm D x.1))
      have hν : Nat.clog 2 (Nat.clog 2 x.1) < D := Nat.lt_of_mul_lt_mul_left hmul
      exact parityBranchTime_le hn hv (hTfalse x hbr') (htime11 x hn hv) hG hEle
        (he0.trans hEle)
        (boundedParityExp hn hD hν (le_max_right _ _ : C11 * (D + 3) + 1 ≤ C'))
        (sharpCountingExponent_nonneg _)

private theorem paritySpace_le {k dG E0 E a11 b11 : ℕ} {x : ℕ × CNF ℕ} {S11 : ℕ × CNF ℕ → ℕ}
    (hn : 20 ≤ x.1) (hv : validDeclaredInput k x.1 x.2 = true)
    (hS : S11 x ≤ a11 * (x.1 + x.2.length + 1) ^ b11) (hG : encDeg k dG ≤ E0)
    (hab : a11 + b11 ≤ E0) (h2 : 2 + E0 ≤ E) :
    guardLen x ^ dG + S11 x ≤ (x.1 + x.2.length + 1) ^ E := by
  set L : ℕ := x.1 + x.2.length + 1
  have hpos : 0 < L := by omega
  have hguard :=
    (encPow_le (d := dG) hn hv).trans (Nat.pow_le_pow_right hpos hG)
  have h11 : S11 x ≤ L ^ E0 := by
    have hcoeff : a11 * L ^ b11 ≤ L ^ (a11 + b11) := const_mul_le_pow (two_le_size hn)
    have hSL : S11 x ≤ a11 * L ^ b11 := by simpa [L] using hS
    exact (hSL.trans hcoeff).trans (Nat.pow_le_pow_right hpos hab)
  have htwo : L ^ E0 + L ^ E0 = 2 * L ^ E0 := by ring
  exact ((Nat.add_le_add hguard h11).trans_eq htwo).trans
    ((const_mul_le_pow (two_le_size hn)).trans (Nat.pow_le_pow_right hpos h2))

private theorem branchSpace_le {k dG dS eC dM bC E0 E e11 a11 b11 : ℕ}
    {S S11 : ℕ × CNF ℕ → ℕ} {raw : ℕ × CNF ℕ → ℕ} {countC : CNF ℕ → ℕ}
    (hStrue : ∀ x, clauseNetworkBranch k x = true →
      S x = guardLen x ^ dG + clauseSpaceExpr dS bC dM raw x)
    (hSfalse : ∀ x, clauseNetworkBranch k x = false → S x = guardLen x ^ dG + S11 x)
    (hraw : ∀ x, raw x = countC x.2)
    (hcountC : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → countC φ = φ.modelCount)
    (hspace11 : ∀ x, validDeclaredInput k x.1 x.2 = true →
      S11 x ≤ a11 * (x.1 + x.2.length + 1) ^ b11)
    (hE0 : E0 = room k dG dS eC bC dM e11 a11 b11) (hE : E = E0 + 8) :
    ∀ x, validDeclaredInput k x.1 x.2 = true → 20 ≤ x.1 →
      S x ≤ (x.1 + x.2.length + 1) ^ E := by
  obtain ⟨h1, hG, hS, _, hCb, hP, _, hab⟩ := deg_le_room hE0
  obtain ⟨_, h5, h2⟩ := roomSpan hE
  intro x hv hn
  by_cases hbr : clauseNetworkBranch k x = true
  · obtain ⟨hw, _⟩ := validDeclaredInput_eq_true_iff.mp hv
    obtain ⟨ha, hb, hc, hd, hf⟩ := clausePieces_le (n := x.1) (φ := x.2) (raw := raw x)
      (dC := bC) hn hv (by rw [hraw x, hcountC x.2 hw]) hG hS h1 hCb hP
    rw [hStrue x hbr]
    simpa [clauseSpaceExpr, Nat.pow_zero, Nat.one_mul, Nat.mul_one] using
      fiveClock_le (e := 0) (two_le_size hn) h5 ha hb hc hd hf
  · rw [hSfalse x (branch_eq_false hbr)]
    exact paritySpace_le hn hv (hspace11 x hv) hG hab h2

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
    Theorem11Counter.exists_arbitraryDensityCounter k hk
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
      (fun x => clauseTimeExpr AC eC dS dM raw x)
      (fun x => clauseSpaceExpr dS bC dM raw x) := by
    simpa only [clause, clauseTimeExpr, clauseSpaceExpr, guardLen, encLen, encIn,
      Function.comp_def] using hM.inO.comp hpair
  let count (x : ℕ × CNF ℕ) : ℕ :=
    if clauseNetworkBranch k x then clause x else count11 x
  let T (x : ℕ × CNF ℕ) : ℕ :=
    guardLen x ^ dG + if clauseNetworkBranch k x then clauseTimeExpr AC eC dS dM raw x else T11 x
  let S (x : ℕ × CNF ℕ) : ℕ :=
    guardLen x ^ dG + if clauseNetworkBranch k x then clauseSpaceExpr dS bC dM raw x else S11 x
  have hcomp : ComputableInO count encIn encNat T S := by
    simpa only [count, T, S, guardLen, clauseTimeExpr, clauseSpaceExpr, encLen, encIn,
      Function.comp_def] using (hG.inO).ite hclause h11
  let E0 : ℕ := room k dG dS eC bC dM e11 a11 b11
  let E : ℕ := E0 + 8
  let C : ℕ := max (AC * (128 * (k + 1) + 1)) (C11 + 1)
  have hTtrue (x) (hbr : clauseNetworkBranch k x = true) :
      T x = guardLen x ^ dG + clauseTimeExpr AC eC dS dM raw x := by
    simp [T, hbr, guardLen, clauseTimeExpr]
  have hTfalse (x) (hbr : clauseNetworkBranch k x = false) :
      T x = guardLen x ^ dG + T11 x := by
    simp [T, hbr, guardLen]
  have hStrue (x) (hbr : clauseNetworkBranch k x = true) :
      S x = guardLen x ^ dG + clauseSpaceExpr dS bC dM raw x := by
    simp [S, hbr, guardLen, clauseSpaceExpr]
  have hSfalse (x) (hbr : clauseNetworkBranch k x = false) :
      S x = guardLen x ^ dG + S11 x := by
    simp [S, hbr, guardLen]
  have hcount (x) : count x =
      if clauseNetworkBranch k x then declaredShift x * raw x else count11 x := by
    simp [count, clause]
  refine ⟨count, T, S, C, E, 1, E, hcomp,
    branchCount_eq hcount (fun _ => rfl) hval11 hcountC,
    sharpBranchTime_le hTtrue hTfalse (fun _ => rfl) hcountC htime11 rfl rfl
      (show AC * (128 * (k + 1) + 1) ≤ C from le_max_left _ _)
      (show C11 + 1 ≤ C from le_max_right _ _),
    boundedBranchTime_le hTtrue hTfalse (fun _ => rfl) hcountC htime11 rfl rfl,
    fun x hv hn => by
      simpa [Nat.one_mul] using
        (branchSpace_le hStrue hSfalse (fun _ => rfl) hcountC hspace11 rfl rfl x hv hn)⟩

end Cslib.Complexity.Theorem11BoundedDensity
