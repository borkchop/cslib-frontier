/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.SharpCountingExponent
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
public import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingParameters
public import CslibFrontier.Computability.Complexity.FineGrained.CountingSparsification
public import CslibFrontier.Computability.Complexity.FineGrained.CountingSparsificationUniform
import CslibFrontier.Computability.Complexity.FineGrained.CountingParameterBounds
public import CslibFrontier.Computability.PolyTime.CNF.SparseCNFLeafCounter
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparseIncidenceEndpoint
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparsePolyCounter
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkSize
public import CslibFrontier.Foundations.Data.BitString.ParityTestBounds
import CslibFrontier.Computability.PolyTime.FineGrained.ParameterCheck
import CslibFrontier.Computability.GenericRAM.Native.ExhaustiveCountFallback
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingPolyTime
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingParametersPolyTime
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Arbitrary-density declared counting

A declared `k`-CNF counter whose time is polynomial in `n + m` times
`2 ^ (C · sharpCountingExponent n)`. This is the arbitrary-density bound stated in Appendix D.3
of [OpenAI2026ETH] (p. 57). It is not the combined algorithm of Theorem 1.1, which asks for one
machine meeting both that bound and the linear-density bound. The search schedule is the
uniform declared search at inverse budget `heavyIncidenceCutoff 1 n`, and each sparse leaf
is the Lemma D.2 counter.

## Main results

* `Cslib.Complexity.Theorem11Counter.exists_sharpLeafMachine`
* `Cslib.Complexity.Theorem11Counter.exists_arbitraryDensityCounter`

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.3 (p. 57)
  and Lemma D.2 (pp. 54–56).
-/

public section

namespace Cslib.Complexity.Theorem11Counter

open Cslib.Logic.PL Cslib.Logic.PL.CNF
open Cslib.Logic.PL.CNF.Sparsification
open Cslib.Logic.PL.ClauseSet.Sparsification
open Cslib.Complexity.SubexponentialSAT
open Cslib.Complexity.SubexponentialSAT.ParameterCheck
open Cslib.Complexity.CountingSparsify
open Sparsify (rounds)
open Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
open Cslib.Complexity.SubexponentialSAT.IncidenceBranching
open Cslib.Circuits.Frontier.IncidenceNetwork
open Cslib.GenericRAM.HeavyBranchFold
open Cslib.BitString
open Cslib.Complexity.SparseCNFLeafCounter
open Cslib.GenericRAM Cslib.GenericRAM.ExhaustiveCountFallback
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem const_le_pow {c N : ℕ} (hN : 2 ≤ N) : c ≤ N ^ c :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hN c)

private theorem lam_pow_le_two_mul (lam k : ℕ) : lam ^ k ≤ 2 ^ (lam * k) := by
  calc
    lam ^ k ≤ (2 ^ lam) ^ k := Nat.pow_le_pow_left lam.lt_two_pow_self.le _
    _ = 2 ^ (lam * k) := by rw [← Nat.pow_mul]

/-- Lemma 6.1 row weight of a polylog-dense formula sits in `⌈log₂ n⌉ ^ (2k + 4)` once
`n` exceeds an explicit constant depending only on `k`. -/
theorem weight_le_clog_pow (k : ℕ) (hk : 2 ≤ k) {n B m : ℕ}
    (hn : 2 ^ (320000 * 2 ^ (3 * k) * (k + 2) ^ 3) ≤ n)
    (hB : B ≤ Nat.clog 2 (n + 2) ^ k) (hm : m ≤ B * n) :
    initialRowWeightBound B m * 2 ^ k ≤ Nat.clog 2 n ^ (2 * k + 4) := by
  set lam := Nat.clog 2 n
  let weightK := 320000 * 2 ^ (3 * k) * (k + 2) ^ 3
  have hpow : weightK ≤ lam :=
    (Nat.log_le_clog 2 n).trans' (Nat.le_log_of_pow_le one_lt_two hn)
  have hconst : k + 1 ≤ weightK := by
    dsimp [weightK]
    exact (by omega : k + 1 ≤ k + 2).trans <| (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans <|
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num : 0 < 320000) (Nat.two_pow_pos _))
  have hlam : k + 1 ≤ lam := hconst.trans hpow
  have hB2 : Nat.clog 2 (n + 2) ≤ 2 * lam := by
    have hn4 : 4 ≤ n :=
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (hconst.trans' (by omega))).trans'
        (by decide : 4 ≤ 2 ^ 2)).trans hn
    have hclog2 : Nat.clog 2 (2 * n) ≤ lam + 1 := by
      refine Nat.clog_le_of_le_pow ?_
      calc
        2 * n ≤ 2 * 2 ^ lam := Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two n)
        _ = 2 ^ (lam + 1) := by rw [pow_succ, Nat.mul_comm]
    exact (Nat.clog_mono_right 2 (by omega : n + 2 ≤ 2 * n)).trans
      (hclog2.trans (by omega : lam + 1 ≤ 2 * lam))
  have hmle : m ≤ 2 ^ (k + lam * (k + 1)) := by
    have hBpow : B ≤ (2 * lam) ^ k := hB.trans (Nat.pow_le_pow_left hB2 k)
    calc
      m ≤ B * n := hm
      _ ≤ (2 * lam) ^ k * 2 ^ lam := Nat.mul_le_mul hBpow (Nat.le_pow_clog one_lt_two n)
      _ = 2 ^ k * lam ^ k * 2 ^ lam := by rw [Nat.mul_pow]
      _ ≤ 2 ^ k * 2 ^ (lam * k) * 2 ^ lam :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lam_pow_le_two_mul lam k))
      _ = 2 ^ (k + lam * k + lam) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (k + lam * (k + 1)) := by congr 1; ring
  have hlog : Nat.log 2 m + 1 ≤ lam * (k + 2) := by
    have hlogE : Nat.log 2 m + 1 ≤ k + lam * (k + 1) + 1 := by
      have hlt : m < 2 ^ ((k + lam * (k + 1)) + 1) :=
        lt_of_le_of_lt hmle (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
      exact Nat.add_le_add_right (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (by omega) hlt)) _
    calc
      Nat.log 2 m + 1 ≤ (lam + 1) * (k + 1) := hlogE.trans_eq (by ring)
      _ = lam * (k + 1) + (k + 1) := by ring
      _ ≤ lam * (k + 1) + lam := Nat.add_le_add_left hlam _
      _ = lam * (k + 2) := by ring
  have hsq : B ^ 2 ≤ 2 ^ (2 * k) * lam ^ (2 * k) := by
    calc
      B ^ 2 ≤ ((2 * lam) ^ k) ^ 2 := Nat.pow_le_pow_left (hB.trans (Nat.pow_le_pow_left hB2 _)) _
      _ = (2 * lam) ^ (2 * k) := by rw [← Nat.pow_mul, Nat.mul_comm k]
      _ = 2 ^ (2 * k) * lam ^ (2 * k) := by rw [Nat.mul_pow]
  have hcube : (Nat.log 2 m + 1) ^ 3 ≤ (k + 2) ^ 3 * lam ^ 3 := by
    calc
      (Nat.log 2 m + 1) ^ 3 ≤ (lam * (k + 2)) ^ 3 := Nat.pow_le_pow_left hlog _
      _ = (k + 2) ^ 3 * lam ^ 3 := by rw [Nat.mul_pow, Nat.mul_comm]
  unfold initialRowWeightBound
  calc
    320000 * B ^ 2 * (Nat.log 2 m + 1) ^ 3 * 2 ^ k
        ≤ 320000 * (2 ^ (2 * k) * lam ^ (2 * k)) * ((k + 2) ^ 3 * lam ^ 3) * 2 ^ k := by
          gcongr
    _ = weightK * lam ^ (2 * k + 3) := by dsimp [weightK]; ring
    _ ≤ lam * lam ^ (2 * k + 3) := Nat.mul_le_mul_right _ hpow
    _ = lam ^ (2 * k + 4) := by rw [← Nat.pow_succ']

private def numericSparse (k c : ℕ) (x : ℕ × List (List (List ℕ))) : Bool :=
  checkVarsLt x.1 x.2 && decide (x.2.length ≤ c * x.1) &&
    x.2.all (fun eq => decide (eq.length ≤ Nat.clog 2 x.1 ^ c)) &&
    x.2.all (fun eq => eq.all (fun m => decide (m.length ≤ k)))

private theorem numericSparse_eq_true_iff {k c : ℕ} {x : ℕ × List (List (List ℕ))} :
    numericSparse k c x = true ↔
      (∀ eq ∈ x.2, ∀ m ∈ eq, ∀ v ∈ m, v < x.1) ∧ x.2.length ≤ c * x.1 ∧
        (∀ eq ∈ x.2, eq.length ≤ Nat.clog 2 x.1 ^ c) ∧
        (∀ eq ∈ x.2, ∀ m ∈ eq, m.length ≤ k) := by
  simp only [numericSparse, Bool.and_eq_true, checkVarsLt_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

private theorem computableInPolyTime_numericSparse (k c : ℕ) :
    ComputableInPolyTime (numericSparse k c) (encProd encUnary encSparseSystem) encBool := by
  unfold numericSparse
  fun_prop

private theorem polyBounded_numericBranch_space {k c : ℕ}
    {f : ℕ × List (List (List ℕ)) → ℕ}
    (hok : ComputableInPolyTime (numericSparse k c) (encProd encUnary encSparseSystem) encBool)
    (cs : NativeCertificate f (encProd encUnary encSparseSystem) encNat) {A : ℕ}
    (hfast : ∀ x, numericSparse k c x = true → cs.space x ≤ A * (x.1 + 1) ^ A) :
    PolyBounded (fun x => (encProd encUnary encSparseSystem x).length)
      (NativeCertificate.branch (NativeCertificate.ofPolyTime hok) cs
        countSystemExhaustiveCertificate).space := by
  let len (x : ℕ × List (List (List ℕ))) := (encProd encUnary encSparseSystem x).length
  refine ((NativeCertificate.ofPolyTime_isPolynomial hok).2.add
    ((PolyBounded.of_forall_le A A fun _ => le_rfl).add
      polyBounded_countSystemExhaustive_space)).mono fun x => ?_
  have hn : x.1 ≤ len x := by enc_len [len]
  simp only [NativeCertificate.branch_space]
  split
  · next h =>
      calc
        _ ≤ _ + A * (x.1 + 1) ^ A := Nat.add_le_add_left (hfast x h) _
        _ ≤ _ + A * (len x + 1) ^ A := Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _
        _ ≤ _ := by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _
  · exact Nat.add_le_add_left (Nat.le_add_left _ _) _

/-- For `n ≥ 20`, the Lemma D.2 size exponent is at most `16 A` times `sharpCountingExponent`. -/
theorem two_pow_sizeParam_le_sharp (A n : ℕ) (hn : 20 ≤ n) :
    ((2 ^ (A * sizeParam n / (Nat.log 2 n).sqrt) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * sharpCountingExponent n) := by
  set exp := A * sizeParam n / (Nat.log 2 n).sqrt
  set den := (Nat.log 2 n).sqrt
  have hquot : ((sizeParam n : ℕ) : ℝ) / ↑den ≤ 16 * sharpCountingExponent n := by
    simpa [sizeParam, den] using div_mul_clog_le_sharpCountingExponent hn
  have hexp : (exp : ℝ) ≤ ((16 * A : ℕ) : ℝ) * sharpCountingExponent n := by
    calc
      (exp : ℝ) ≤ ((A * sizeParam n : ℕ) : ℝ) / ↑den := Nat.cast_div_le
      _ = (A : ℝ) * (((sizeParam n : ℕ) : ℝ) / ↑den) := by rw [Nat.cast_mul]; ring
      _ ≤ (A : ℝ) * (16 * sharpCountingExponent n) :=
          mul_le_mul_of_nonneg_left hquot (Nat.cast_nonneg _)
      _ = ((16 * A : ℕ) : ℝ) * sharpCountingExponent n := by rw [Nat.cast_mul]; ring
  calc
    ((2 ^ exp : ℕ) : ℝ) = (2 : ℝ) ^ (exp : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_two, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * sharpCountingExponent n) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- One more than a block of candidate tuples is a power of two in the row length. -/
theorem candidateTuple_le_two_pow (m P : ℕ) :
    (2 * m) ^ P + 1 ≤ 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1) + 1) := by
  by_cases hm : m = 0
  · subst hm
    cases P <;> simp [Nat.one_le_two_pow]
  · have hbase : 2 * m ≤ 2 ^ (Nat.clog 2 (2 * (m + 1)) + 1) :=
      (Nat.le_pow_clog one_lt_two (2 * (m + 1))).trans' (by omega) |>.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have hpow : (2 * m) ^ P ≤ 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1)) := by
      calc
        (2 * m) ^ P ≤ (2 ^ (Nat.clog 2 (2 * (m + 1)) + 1)) ^ P := Nat.pow_le_pow_left hbase _
        _ = 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    calc
      (2 * m) ^ P + 1 ≤ 2 * (2 * m) ^ P := by
          have : 1 ≤ (2 * m) ^ P := Nat.one_le_pow _ _ (by omega)
          omega
      _ ≤ 2 * 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1)) := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1) + 1) := by rw [Nat.mul_comm, ← pow_succ]

/-- Degree of the fast-path polylogarithm lifted through `sharpCountingExponent`. -/
def fastPolylogDegree (k cQ dQ : ℕ) : ℕ :=
  k * dQ + cQ * (k + 4) ^ dQ + (2 * k + 3 + 20000 * (k + 3) ^ 2 * (k + 4))

private theorem log_fast_le {k n m : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hm : m ≤ Nat.clog 2 (n + 2) ^ k * n) :
    Nat.log 2 (m + 2) ≤ 1 + (k + 1) * Nat.clog 2 (n + 2) := by
  set lam := Nat.clog 2 (n + 2)
  have hlam : 2 ≤ lam := (Nat.log_le_clog 2 (n + 2)).trans'
    (Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 2 ≤ n + 2))
  have hge : 2 ≤ lam ^ k * n := by
    calc
      2 ≤ lam := hlam
      _ ≤ lam * n := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ lam ^ k * n := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  have hmul : m + 2 ≤ 2 * lam ^ k * n := by
    calc
      m + 2 ≤ lam ^ k * n + 2 := Nat.add_le_add_right hm _
      _ ≤ lam ^ k * n + lam ^ k * n := Nat.add_le_add_left hge _
      _ = 2 * lam ^ k * n := by ring
  have hnPow : n ≤ 2 ^ lam := (Nat.le_add_right n 2).trans (Nat.le_pow_clog one_lt_two (n + 2))
  have hpow : m + 2 ≤ 2 ^ (1 + (k + 1) * lam) := by
    calc
      m + 2 ≤ 2 * lam ^ k * n := hmul
      _ ≤ 2 * 2 ^ (lam * k) * 2 ^ lam :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (lam_pow_le_two_mul lam k)) hnPow
      _ = 2 ^ (1 + lam * k + lam) := by rw [← Nat.pow_one 2, ← pow_add, ← pow_add]
      _ = 2 ^ (1 + (k + 1) * lam) := by ring
  exact (Nat.log_le_clog 2 (m + 2)).trans (Nat.clog_le_of_le_pow hpow)

/-- The fast leaf's initialization and tuple length are powers of `⌈log₂ (n + 2)⌉`. -/
theorem fastPolylog_le_clogPow {k cQ dQ n m : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hm : m ≤ Nat.clog 2 (n + 2) ^ k * n) {qInit : ℕ → ℕ}
    (hq : ∀ t, qInit t ≤ cQ * (t + 1) ^ dQ) :
    let lam := Nat.clog 2 (n + 2)
    let D := fastPolylogDegree k cQ dQ
    Nat.log 2 (m + 2) ≤ 1 + (k + 1) * lam ∧
      qInit (lam ^ k + Nat.log 2 (m + 2)) ≤ lam ^ D ∧
      greedyRowListLength (lam ^ k) m * (Nat.clog 2 (2 * (m + 1)) + 1) ≤ lam ^ D := by
  set lam := Nat.clog 2 (n + 2)
  set D := fastPolylogDegree k cQ dQ
  have hlam : 2 ≤ lam := (Nat.log_le_clog 2 (n + 2)).trans'
    (Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 2 ≤ n + 2))
  have hlog : Nat.log 2 (m + 2) ≤ 1 + (k + 1) * lam := log_fast_le hk hn hm
  have hself : lam ≤ lam ^ k := Nat.le_self_pow (by omega) lam
  have harg : lam ^ k + Nat.log 2 (m + 2) + 1 ≤ (k + 4) * lam ^ k := by
    calc
      lam ^ k + Nat.log 2 (m + 2) + 1 ≤ lam ^ k + (1 + (k + 1) * lam) + 1 := by gcongr
      _ = lam ^ k + ((k + 1) * lam + 2) := by ring
      _ ≤ lam ^ k + ((k + 1) * lam ^ k + 2 * lam ^ k) := by
          refine Nat.add_le_add_left (Nat.add_le_add ?_ ?_) _
          · exact Nat.mul_le_mul_left _ hself
          · exact Nat.mul_le_mul_left 2 (Nat.one_le_pow k lam (by omega))
      _ = (k + 4) * lam ^ k := by ring
  have hqle : qInit (lam ^ k + Nat.log 2 (m + 2)) ≤ lam ^ D := by
    have hpow : ((k + 4) * lam ^ k) ^ dQ = (k + 4) ^ dQ * lam ^ (k * dQ) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k]
    calc
      qInit _ ≤ cQ * (lam ^ k + Nat.log 2 (m + 2) + 1) ^ dQ := hq _
      _ ≤ cQ * ((k + 4) * lam ^ k) ^ dQ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = (cQ * (k + 4) ^ dQ) * lam ^ (k * dQ) := by rw [hpow, Nat.mul_assoc]
      _ ≤ lam ^ (cQ * (k + 4) ^ dQ) * lam ^ (k * dQ) :=
          Nat.mul_le_mul_right _ (const_le_pow hlam)
      _ = lam ^ (cQ * (k + 4) ^ dQ + k * dQ) := by rw [← Nat.pow_add]
      _ ≤ lam ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D, fastPolylogDegree]; omega)
  have htup : greedyRowListLength (lam ^ k) m * (Nat.clog 2 (2 * (m + 1)) + 1) ≤ lam ^ D := by
    let Cconst := 20000 * (k + 3) ^ 2 * (k + 4)
    have hlogs : Nat.log 2 m + 1 ≤ (k + 3) * lam := by
      calc
        Nat.log 2 m + 1 ≤ Nat.log 2 (m + 2) + 1 :=
          Nat.add_le_add_right (Nat.log_mono_right (by omega)) _
        _ ≤ (1 + (k + 1) * lam) + 1 := Nat.add_le_add_right hlog _
        _ = (k + 1) * lam + 2 := by ring
        _ ≤ (k + 1) * lam + 2 * lam :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 (by omega)) _
        _ = (k + 3) * lam := by ring
    have hclog : Nat.clog 2 (2 * (m + 1)) + 1 ≤ (k + 4) * lam := by
      have hlt : m + 2 < 2 ^ ((1 + (k + 1) * lam) + 1) :=
        (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mp (Nat.lt_succ_of_le hlog)
      have hexp : (1 + (k + 1) * lam) + 1 = 2 + (k + 1) * lam := by ring
      have hle : 2 * (m + 1) ≤ 2 ^ (3 + (k + 1) * lam) := by
        calc
          2 * (m + 1) ≤ 2 * (m + 2) := by omega
          _ ≤ 2 * 2 ^ ((1 + (k + 1) * lam) + 1) := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
          _ = 2 ^ (1 + ((1 + (k + 1) * lam) + 1)) := by rw [← Nat.pow_one 2, ← pow_add]
          _ = 2 ^ (3 + (k + 1) * lam) := by rw [hexp]; ring
      calc
        Nat.clog 2 (2 * (m + 1)) + 1 ≤ (3 + (k + 1) * lam) + 1 :=
          Nat.add_le_add_right (Nat.clog_le_of_le_pow hle) _
        _ = (k + 1) * lam + 4 := by ring
        _ ≤ (k + 1) * lam + 3 * lam := Nat.add_le_add_left (by omega) _
        _ = (k + 4) * lam := by ring
    calc
      greedyRowListLength (lam ^ k) m * (Nat.clog 2 (2 * (m + 1)) + 1)
          = 20000 * (lam ^ k) ^ 2 * (Nat.log 2 m + 1) ^ 2 *
              (Nat.clog 2 (2 * (m + 1)) + 1) := rfl
      _ ≤ 20000 * lam ^ (2 * k) * ((k + 3) * lam) ^ 2 * ((k + 4) * lam) := by
          rw [← Nat.pow_mul, Nat.mul_comm k 2]
          gcongr
      _ = Cconst * lam ^ (2 * k + 3) := by dsimp [Cconst]; ring
      _ ≤ lam ^ Cconst * lam ^ (2 * k + 3) := Nat.mul_le_mul_right _ (const_le_pow hlam)
      _ = lam ^ (Cconst + (2 * k + 3)) := by rw [← Nat.pow_add]
      _ ≤ lam ^ D := Nat.pow_le_pow_right (by omega)
          (by dsimp [D, fastPolylogDegree, Cconst]; omega)
  exact ⟨hlog, hqle, htup⟩

private theorem two_mul_pow_le_succ {lam D e : ℕ} (hlam : 2 ≤ lam) (he : e ≤ lam ^ D) :
    e + 1 ≤ lam ^ (D + 1) := by
  calc
    e + 1 ≤ lam ^ D + lam ^ D := Nat.add_le_add he (Nat.one_le_pow D lam (by omega))
    _ = 2 * lam ^ D := by ring
    _ ≤ lam * lam ^ D := Nat.mul_le_mul_right _ hlam
    _ = lam ^ (D + 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one]

/-- A fast-path polylogarithm lifts to `2 ^ (C (sharpCountingExponent n + 1))`. -/
theorem exists_fastPolylog_rpow (k cQ dQ : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ {n m : ℕ} {qInit : ℕ → ℕ}, 2 ≤ n →
      m ≤ Nat.clog 2 (n + 2) ^ k * n → (∀ t, qInit t ≤ cQ * (t + 1) ^ dQ) →
      ((2 ^ qInit (Nat.clog 2 (n + 2) ^ k + Nat.log 2 (m + 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((C : ℝ) * (sharpCountingExponent n + 1)) ∧
      ((2 ^ (greedyRowListLength (Nat.clog 2 (n + 2) ^ k) m *
          (Nat.clog 2 (2 * (m + 1)) + 1) + 1) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((C : ℝ) * (sharpCountingExponent n + 1)) := by
  let D := fastPolylogDegree k cQ dQ
  obtain ⟨Craw, hraw⟩ := exists_clogPow_le_sharpCountingExponent (D + 1)
  refine ⟨Nat.ceil Craw, fun {n m qInit} hn hm hq => ?_⟩
  obtain ⟨_, hqle, htup⟩ := fastPolylog_le_clogPow hk hn hm hq
  have hlam : 2 ≤ Nat.clog 2 (n + 2) := (Nat.log_le_clog 2 (n + 2)).trans'
    (Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 2 ≤ n + 2))
  have hceil : Craw ≤ (Nat.ceil Craw : ℝ) := Nat.le_ceil Craw
  have hlift (e : ℕ) (he : e ≤ Nat.clog 2 (n + 2) ^ (D + 1)) :
      ((2 ^ e : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((Nat.ceil Craw : ℝ) * (sharpCountingExponent n + 1)) := by
    have hcast : (e : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) ^ (D + 1) := by
      rw [← Nat.cast_pow]
      exact_mod_cast he
    have ht : (0 : ℝ) ≤ sharpCountingExponent n + 1 :=
      add_nonneg (sharpCountingExponent_nonneg n) zero_le_one
    calc
      ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (e : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((Nat.clog 2 (n + 2) : ℝ) ^ (D + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hcast
      _ ≤ (2 : ℝ) ^ (Craw * (sharpCountingExponent n + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa [D] using hraw n)
      _ ≤ (2 : ℝ) ^ ((Nat.ceil Craw : ℝ) * (sharpCountingExponent n + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right hceil ht)
  refine ⟨hlift _ (hqle.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))),
    hlift _ (two_mul_pow_le_succ hlam htup)⟩

/-- The fast leaf's candidate-tuple product is absorbed by the polynomial degree and the
size-exponent power of two. -/
theorem sharpLeafFastNat_le
    (n L polyV polySysV residual tup exp cP dP cTest dTest cS dS A : ℕ)
    (hL : n + 1 ≤ L + 1) (hL2 : 2 ≤ L + 1)
    (hpolyPow : polyV ≤ (L + 1) ^ (cP + dP))
    (hSb : polySysV ≤ cS * (L + 1) ^ dS)
    (hres : residual =
      cTest * (polySysV + 1) ^ dTest + A * (n + 1) ^ A * 2 ^ exp) :
    (3 * n + 1) * (tup + 1) * (polyV + residual) ≤
      (L + 1) ^ (cP + (cTest * (cS + 1) ^ dTest + A + 1) + (A + dS * dTest) + dP + 3) *
        (tup + 1) * 2 ^ exp := by
  let Cextra := cTest * (cS + 1) ^ dTest + A + 1
  let deg := A + dS * dTest
  let eBig := cP + Cextra + deg + dP + 3
  have h3 : 3 * n + 1 ≤ (L + 1) ^ 2 := by
    have hsq : 3 * n + 1 ≤ (n + 1) ^ 2 := by
      calc 3 * n + 1 = n + (2 * n + 1) := by ring
        _ ≤ n ^ 2 + (2 * n + 1) :=
            Nat.add_le_add_right (Nat.le_self_pow (by decide) n) _
        _ = (n + 1) ^ 2 := by ring
    exact hsq.trans (Nat.pow_le_pow_left hL _)
  have hsys : polySysV + 1 ≤ (cS + 1) * (L + 1) ^ dS := by
    have h1 : 1 ≤ (L + 1) ^ dS := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc
      polySysV + 1 ≤ cS * (L + 1) ^ dS + (L + 1) ^ dS := Nat.add_le_add (hSb) h1
      _ = (cS + 1) * (L + 1) ^ dS := by ring
  have hR : residual ≤ Cextra * (L + 1) ^ deg * 2 ^ exp := by
    have hterm : cTest * (polySysV + 1) ^ dTest ≤
        cTest * (cS + 1) ^ dTest * (L + 1) ^ (dS * dTest) := by
      calc
        _ ≤ cTest * ((cS + 1) * (L + 1) ^ dS) ^ dTest :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsys _)
        _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm dS]
    have hA : A * (n + 1) ^ A ≤ A * (L + 1) ^ A :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)
    calc
      residual = cTest * (polySysV + 1) ^ dTest + A * (n + 1) ^ A * 2 ^ exp := hres
      _ ≤ cTest * (cS + 1) ^ dTest * (L + 1) ^ (dS * dTest) * 2 ^ exp +
            A * (L + 1) ^ A * 2 ^ exp := Nat.add_le_add
          (hterm.trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))
          (Nat.mul_le_mul_right _ hA)
      _ ≤ Cextra * (L + 1) ^ deg * 2 ^ exp := by
          have hdeg1 : (L + 1) ^ (dS * dTest) ≤ (L + 1) ^ deg :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
          have hdeg2 : (L + 1) ^ A ≤ (L + 1) ^ deg :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
          calc
            _ ≤ cTest * (cS + 1) ^ dTest * (L + 1) ^ deg * 2 ^ exp +
                A * (L + 1) ^ deg * 2 ^ exp := Nat.add_le_add
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdeg1))
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdeg2))
            _ = (cTest * (cS + 1) ^ dTest + A) * (L + 1) ^ deg * 2 ^ exp := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hsumPow : polyV + residual ≤ (L + 1) ^ (cP + Cextra + deg + dP + 1) * 2 ^ exp := by
    have hpolyE : polyV ≤ (L + 1) ^ (cP + deg + dP) * 2 ^ exp :=
      (hpolyPow.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))).trans
        (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    have hRE : residual ≤ Cextra * (L + 1) ^ (cP + deg + dP) * 2 ^ exp :=
      hR.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
    calc
      polyV + residual ≤ (L + 1) ^ (cP + deg + dP) * 2 ^ exp +
          Cextra * (L + 1) ^ (cP + deg + dP) * 2 ^ exp := Nat.add_le_add hpolyE hRE
      _ = (Cextra + 1) * (L + 1) ^ (cP + deg + dP) * 2 ^ exp := by ring
      _ ≤ (L + 1) ^ (Cextra + 1) * (L + 1) ^ (cP + deg + dP) * 2 ^ exp :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (const_le_pow hL2))
      _ = (L + 1) ^ (cP + Cextra + deg + dP + 1) * 2 ^ exp := by
          rw [← Nat.pow_add]
          ring_nf
  have hmul : (3 * n + 1) * (tup + 1) * (polyV + residual) ≤
      (L + 1) ^ eBig * (tup + 1) * 2 ^ exp := by
    calc
      _ ≤ (L + 1) ^ 2 * (tup + 1) *
            ((L + 1) ^ (cP + Cextra + deg + dP + 1) * 2 ^ exp) :=
          Nat.mul_le_mul (Nat.mul_le_mul h3 le_rfl) hsumPow
      _ = _ := by
          have hpow : (L + 1) ^ 2 * (L + 1) ^ (cP + Cextra + deg + dP + 1) =
              (L + 1) ^ eBig := by
            dsimp [eBig]
            rw [← Nat.pow_add]
            ring_nf
          calc
            (L + 1) ^ 2 * (tup + 1) *
                ((L + 1) ^ (cP + Cextra + deg + dP + 1) * 2 ^ exp)
              = (L + 1) ^ 2 * (L + 1) ^ (cP + Cextra + deg + dP + 1) *
                  (tup + 1) * 2 ^ exp := by ring_nf
            _ = _ := by rw [hpow]
  exact hmul

/-- On the fast path the Lemma D.2 leaf runs in
`(encoding + 1) ^ e · 2 ^ (C · (sharpCountingExponent n + 1))`. -/
theorem sharpLeafFast_le
    {k n₀ Ncut A cP dP cQ dQ cS dS cTest dTest Cpoly eBig Cbig : ℕ}
    {B poly qInit polySys : ℕ → ℕ} {R : ℕ × CNF ℕ → ℕ}
    (hPb : ∀ n, poly n ≤ cP * (n + 1) ^ dP)
    (hQb : ∀ t, qInit t ≤ cQ * (t + 1) ^ dQ)
    (hSb : ∀ n, polySys n ≤ cS * (n + 1) ^ dS)
    (hCpoly : ∀ {n m : ℕ} {q : ℕ → ℕ}, 2 ≤ n → m ≤ Nat.clog 2 (n + 2) ^ k * n →
      (∀ t, q t ≤ cQ * (t + 1) ^ dQ) →
      ((2 ^ q (Nat.clog 2 (n + 2) ^ k + Nat.log 2 (m + 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((Cpoly : ℝ) * (sharpCountingExponent n + 1)) ∧
      ((2 ^ (greedyRowListLength (Nat.clog 2 (n + 2) ^ k) m *
          (Nat.clog 2 (2 * (m + 1)) + 1) + 1) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((Cpoly : ℝ) * (sharpCountingExponent n + 1)))
    (hR : ∀ y : ℕ × CNF ℕ, R y =
      cTest * (polySys ((encProd encUnary encCNF y).length) + 1) ^ dTest +
        A * (y.1 + 1) ^ A * 2 ^ (A * sizeParam y.1 / (Nat.log 2 y.1).sqrt))
    (hBform : ∀ n, B n = Nat.clog 2 (n + 2) ^ k)
    (hCut : max (max n₀ 20) (2 ^ (320000 * 2 ^ (3 * k) * (k + 2) ^ 3)) ≤ Ncut)
    (heBig : eBig =
      cP + (cTest * (cS + 1) ^ dTest + A + 1) + (A + dS * dTest) + dP + 3)
    (hCbig : Cpoly + 16 * A + 1 ≤ Cbig)
    (x : ℕ × CNF ℕ) (hent : entersSparseFastPath k Ncut x.1 (B x.1) x.2 = true) :
    (sparseCNFTimeBound encUnary id B k Ncut poly qInit R x : ℝ) ≤
      ((encProd encUnary encCNF x).length + 1 : ℝ) ^ eBig *
        (2 : ℝ) ^ ((Cbig : ℝ) * (sharpCountingExponent x.1 + 1)) := by
  let L := (encProd encUnary encCNF x).length
  let s := sharpCountingExponent x.1
  obtain ⟨_, _, _, hNge, hmLen⟩ := entersSparseFastPath_eq_true_iff.mp hent
  have h20 : 20 ≤ x.1 :=
    (((Nat.le_max_right n₀ 20).trans (Nat.le_max_left _ _)).trans hCut).trans hNge
  have hL : x.1 + 1 ≤ L + 1 := by
    have : x.1 ≤ L := by enc_len [L]
    omega
  have hL2 : 2 ≤ L + 1 := by omega
  obtain ⟨hqPow, hlistPow⟩ := hCpoly (by omega : 2 ≤ x.1) (by simpa [hBform] using hmLen) hQb
  have hsize := two_pow_sizeParam_le_sharp A x.1 h20
  set m := x.2.length
  set P := greedyRowListLength (B x.1) m
  set exp := A * sizeParam x.1 / (Nat.log 2 x.1).sqrt
  have hpolyPow : poly L ≤ (L + 1) ^ (cP + dP) :=
    (hPb L).trans (Nat.mul_pow_le_pow_of_add_le hL2 le_rfl)
  have hres : R x = cTest * (polySys L + 1) ^ dTest + A * (x.1 + 1) ^ A * 2 ^ exp := by
    simpa [L, exp] using hR x
  have hmul := sharpLeafFastNat_le x.1 L (poly L) (polySys L) (R x)
    (candidateTupleCount m P) exp cP dP cTest dTest cS dS A hL hL2 hpolyPow (hSb L) hres
  let piece : ℕ := Cpoly + 16 * A
  have hpiece : piece + 1 ≤ Cbig := by simpa [piece] using hCbig
  have hs1 : (1 : ℝ) ≤ s := one_le_sharpCountingExponent h20
  have hthree : (3 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := by
    have h2 : (2 : ℝ) ≤ s + 1 := by linarith
    calc
      (3 : ℝ) ≤ 4 := by norm_num
      _ = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (s + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  have hpos : (0 : ℝ) ≤ s + 1 := add_nonneg (sharpCountingExponent_nonneg _) zero_le_one
  have htup : (candidateTupleCount m P + 1 : ℝ) ≤
      (2 : ℝ) ^ ((Cpoly : ℝ) * (s + 1)) := by
    calc
      (candidateTupleCount m P + 1 : ℝ) ≤
          ((2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1) + 1) : ℕ) : ℝ) := by
            exact_mod_cast candidateTuple_le_two_pow m P
      _ ≤ (2 : ℝ) ^ ((Cpoly : ℝ) * (s + 1)) := by simpa [P, hBform, s] using hlistPow
  have hexpR : ((2 ^ exp : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * (s + 1)) := by
    calc
      ((2 ^ exp : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * s) := hsize
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hprodR : ((3 * x.1 + 1) * (candidateTupleCount m P + 1) * (poly L + R x) : ℝ) ≤
      (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
    calc
      _ ≤ (((L + 1) ^ eBig * (candidateTupleCount m P + 1) * 2 ^ exp : ℕ) : ℝ) := by
          rw [heBig]
          exact_mod_cast hmul
      _ = (L + 1 : ℝ) ^ eBig * (candidateTupleCount m P + 1 : ℝ) *
            ((2 ^ exp : ℕ) : ℝ) := by
          push_cast
          rfl
      _ ≤ (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((Cpoly : ℝ) * (s + 1)) *
            (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * (s + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htup (by positivity)) hexpR
            (Nat.cast_nonneg _) (by positivity)
      _ = (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
          have hexp : (Cpoly : ℝ) * (s + 1) + ((16 * A : ℕ) : ℝ) * (s + 1) =
              (piece : ℝ) * (s + 1) := by
            dsimp [piece]
            push_cast
            ring_nf
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hexp]
  have hpolyR : (poly L : ℝ) ≤
      (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hpos)
    exact (show (poly L : ℝ) ≤ (L + 1 : ℝ) ^ eBig by exact_mod_cast
      (hpolyPow.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by rw [heBig]; omega)))).trans
      (le_mul_of_one_le_right (by positivity) h1)
  have hqR : ((2 ^ qInit (B x.1 + Nat.log 2 (m + 2)) : ℕ) : ℝ) ≤
      (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
    have h1 : (1 : ℝ) ≤ (L + 1 : ℝ) ^ eBig :=
      one_le_pow₀ (by exact_mod_cast (Nat.le_add_left 1 L : 1 ≤ L + 1))
    calc
      _ ≤ (2 : ℝ) ^ ((Cpoly : ℝ) * (s + 1)) := by simpa [hBform] using hqPow
      _ ≤ (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : Cpoly ≤ piece)) hpos)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1
  calc
    (sparseCNFTimeBound encUnary id B k Ncut poly qInit R x : ℝ) =
        (poly L : ℝ) + ((2 ^ qInit (B x.1 + Nat.log 2 (m + 2)) : ℕ) : ℝ) +
          ((3 * x.1 + 1) * (candidateTupleCount m P + 1) * (poly L + R x) : ℝ) := by
        simp [sparseCNFTimeBound, hent, L, m, P, id_eq]
    _ ≤ 3 * (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
        linarith
    _ ≤ (2 : ℝ) ^ (s + 1) * (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hthree (by positivity))
          (by positivity)
    _ = (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece + 1 : ℕ) * (s + 1)) := by
        rw [mul_comm ((2 : ℝ) ^ (s + 1)), mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring_nf
    _ ≤ (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((Cbig : ℝ) * (s + 1)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hpiece) hpos)) (by positivity)

/-- Off the fast path the leaf is the polynomial counter, still inside the same envelope. -/
theorem sharpLeafSlow_le {k Ncut cP dP Cextra deg eBig Cbig : ℕ}
    {B poly qInit : ℕ → ℕ} {R : ℕ × CNF ℕ → ℕ}
    (hPb : ∀ n, poly n ≤ cP * (n + 1) ^ dP)
    (heBig : eBig = cP + Cextra + deg + dP + 3) (hCbig : cP ≤ Cbig) (x : ℕ × CNF ℕ)
    (hfalse : entersSparseFastPath k Ncut x.1 (B x.1) x.2 = false) :
    (sparseCNFTimeBound encUnary id B k Ncut poly qInit R x : ℝ) ≤
      ((encProd encUnary encCNF x).length + 1 : ℝ) ^ eBig *
        (2 : ℝ) ^ ((Cbig : ℝ) * (sharpCountingExponent x.1 + 1)) := by
  let L := (encProd encUnary encCNF x).length
  let s := sharpCountingExponent x.1
  have hone : (1 : ℝ) ≤ s + 1 := le_add_of_nonneg_left (sharpCountingExponent_nonneg _)
  have hexp1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((Cbig : ℝ) * (s + 1)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (sharpCountingExponent_nonneg _) zero_le_one))
  have hpolyR : (poly L : ℝ) ≤
      (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((Cbig : ℝ) * (s + 1)) := by
    by_cases hL2 : 2 ≤ L + 1
    · have hsum : cP + dP ≤ eBig := by rw [heBig]; omega
      have hle : poly L ≤ (L + 1) ^ eBig :=
        (hPb L).trans (Nat.mul_pow_le_pow_of_add_le hL2 hsum)
      exact (show (poly L : ℝ) ≤ (L + 1 : ℝ) ^ eBig by exact_mod_cast hle).trans
        (le_mul_of_one_le_right (by positivity) hexp1)
    · have h1 : L + 1 = 1 := by omega
      have hle : poly L ≤ cP := by simpa [h1] using hPb L
      have hpow : cP ≤ 2 ^ Cbig :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hCbig)
      have hexpNat : (2 ^ Cbig : ℝ) ≤ (2 : ℝ) ^ ((Cbig : ℝ) * (s + 1)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) <| by
          calc
            (Cbig : ℝ) = (Cbig : ℝ) * 1 := by ring
            _ ≤ (Cbig : ℝ) * (s + 1) := mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg _)
      calc
        (poly L : ℝ) ≤ (cP : ℝ) := by exact_mod_cast hle
        _ ≤ (2 ^ Cbig : ℝ) := by exact_mod_cast hpow
        _ ≤ (2 : ℝ) ^ ((Cbig : ℝ) * (s + 1)) := hexpNat
        _ ≤ (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((Cbig : ℝ) * (s + 1)) := by
            simp only [show (L : ℝ) + 1 = 1 by exact_mod_cast h1, one_pow]
            exact le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  calc
    (sparseCNFTimeBound encUnary id B k Ncut poly qInit R x : ℝ) = (poly L : ℝ) := by
        simp [sparseCNFTimeBound, hfalse, L]
    _ ≤ _ := hpolyR

/-- **Lemma D.2 leaf at a caller-chosen exhaustive threshold.** Total on declared `k`-CNF inputs.
Exact below `n₀` and on clause lists of length at most `⌈log₂ (n + 2)⌉ ^ k` per variable.
Time is a polynomial in the encoding length times `2 ^ (C · (sharpCountingExponent n + 1))`. -/
theorem exists_sharpLeafMachine (k : ℕ) (hk : 2 ≤ k) (n₀ : ℕ) :
    ∃ (g : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (C e a b : ℕ),
      ComputableInO g (encProd encUnary encCNF) encNat T S ∧
      (∀ n ψ, (∀ c ∈ ψ, c.length ≤ k) → ψ.vars.toFinset ⊆ Finset.range n →
        (n < n₀ ∨ ψ.length ≤ Nat.clog 2 (n + 2) ^ k * n) →
          g (n, ψ) = CNF.modelCount ψ) ∧
      (∀ x, (T x : ℝ) ≤ ((encProd encUnary encCNF x).length + 1 : ℝ) ^ e *
        (2 : ℝ) ^ ((C : ℝ) * (sharpCountingExponent x.1 + 1))) ∧
      (∀ x, S x ≤ a * ((encProd encUnary encCNF x).length + 1) ^ b) ∧
      (∀ x, g x ≤ 2 ^ x.2.numVars) := by
  let weightK := 320000 * 2 ^ (3 * k) * (k + 2) ^ 3
  let c := 2 * k + 4
  let Ncut := max (max n₀ 20) (2 ^ weightK)
  let B : ℕ → ℕ := fun n => Nat.clog 2 (n + 2) ^ k
  obtain ⟨f, fast, A, hf⟩ := exists_sparsePolynomialCounter k c
  have hok := computableInPolyTime_numericSparse k c
  have hSpace := polyBounded_numericBranch_space hok fast
    (fun x hx =>
      (hf x.1 x.2 (numericSparse_eq_true_iff.mp hx).1
        (numericSparse_eq_true_iff.mp hx).2.1
        (numericSparse_eq_true_iff.mp hx).2.2.1
        (numericSparse_eq_true_iff.mp hx).2.2.2).2.2)
  let guarded := NativeCertificate.branch (NativeCertificate.ofPolyTime hok) fast
    countSystemExhaustiveCertificate
  let polyCounter : ℕ × List (List (List ℕ)) → ℕ :=
    fun y => if numericSparse k c y then f y else countSystemExhaustive y
  have hN : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := by fun_prop
  have hB : ComputableInPolyTime B encUnary encUnary := by unfold B; fun_prop
  obtain ⟨poly, qInit, polySys, hpoly, hqInit, hpolySys, hO⟩ :=
    computableInO_sparseCNFLeafCounter (NOf := id) (BOf := B) k Ncut hN hB guarded hSpace
  obtain ⟨cTest, dTest, hTest⟩ := (NativeCertificate.ofPolyTime_isPolynomial hok).1.exists_le
  let R : ℕ × CNF ℕ → ℕ := fun x =>
    cTest * (polySys ((encProd encUnary encCNF x).length) + 1) ^ dTest +
      A * (x.1 + 1) ^ A * 2 ^ (A * sizeParam x.1 / (Nat.log 2 x.1).sqrt)
  have hValid : ValidPolyTimeBound encUnary id B k Ncut guarded polySys R := by
    intro x _ sys hsys hlen
    have hge : 2 ^ weightK ≤ x.1 := (Nat.le_max_right _ _).trans
      (entersSparseFastPath_eq_true_iff.mp ‹_›).2.2.2.1
    have hmon : ∀ eq ∈ sys, eq.length ≤ Nat.clog 2 x.1 ^ c := by
      intro eq heq
      exact ((hsys.2 eq heq).2.1).trans (weight_le_clog_pow k hk hge (by simp [B])
        (entersSparseFastPath_eq_true_iff.mp ‹_›).2.2.2.2)
    have hnum : numericSparse k c (x.1, sys) = true := numericSparse_eq_true_iff.mpr
      ⟨fun eq heq m hm v hv => ((hsys.2 eq heq).2.2 m hm).2 v hv,
        (hsys.1).trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ c)), hmon,
        fun eq heq m hm => ((hsys.2 eq heq).2.2 m hm).1⟩
    have hrun := hf x.1 sys (numericSparse_eq_true_iff.mp hnum).1
      (numericSparse_eq_true_iff.mp hnum).2.1 (numericSparse_eq_true_iff.mp hnum).2.2.1
      (numericSparse_eq_true_iff.mp hnum).2.2.2
    simp only [guarded, NativeCertificate.branch_time, id_eq, hnum, R]
    have htestLe : (NativeCertificate.ofPolyTime hok).time (x.1, sys) ≤
        cTest * (polySys ((encProd encUnary encCNF x).length) + 1) ^ dTest :=
      (hTest (x.1, sys)).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) _))
    exact Nat.add_le_add htestLe hrun.2.1
  have hcomp := hO R hValid
  obtain ⟨cP, dP, hPb⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
  obtain ⟨cQ, dQ, hQb⟩ := Cslib.polynomiallyBounded_iff_le.mp hqInit
  obtain ⟨cS, dS, hSb⟩ := Cslib.polynomiallyBounded_iff_le.mp hpolySys
  obtain ⟨Cpoly, hCpoly⟩ := exists_fastPolylog_rpow k cQ dQ (by omega)
  let Cextra := cTest * (cS + 1) ^ dTest + A + 1
  let deg := A + dS * dTest
  let eBig := cP + Cextra + deg + dP + 3
  let Cbig := cP + Cextra + Cpoly + 16 * A + 4
  refine ⟨sparseCNFLeafCounter id B k Ncut polyCounter,
      sparseCNFTimeBound encUnary id B k Ncut poly qInit R,
      fun x => poly ((encProd encUnary encCNF x).length), Cbig, eBig, cP, dP, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [polyCounter, guarded] using hcomp
  · intro n ψ hw hsub hdom
    have hdom' : ψ.length ≤ B n * n ∨ ψ = [] ∨ [] ∈ ψ ∨ n < Ncut := by
      rcases hdom with hlt | hlen
      · exact Or.inr (Or.inr (Or.inr (lt_of_lt_of_le hlt
          ((Nat.le_max_left n₀ 20).trans (Nat.le_max_left _ _)))))
      · exact Or.inl (by simpa [B] using hlen)
    refine sparseCNFLeafCounter_eq_modelCount (NOf := id) (BOf := B) (p := n)
      hw hsub hdom' fun _ sys hsys => ?_
    have hcan : ∀ eq ∈ sys, IsCanonicalEquation eq := fun eq heq => (hsys.2 eq heq).1
    have hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n :=
      fun eq heq m hm v hv => ((hsys.2 eq heq).2.2 m hm).2 v hv
    by_cases hnum : numericSparse k c (n, sys) = true
    · obtain ⟨hv, hl, hm, hd⟩ := numericSparse_eq_true_iff.mp hnum
      rw [show polyCounter (id n, sys) = f (n, sys) by simp [polyCounter, hnum]]
      rw [(hf n sys hv hl hm hd).1, rootCount_eq_commonZeroCount hcan hvars]
      unfold equationToFinset toFinsetEquation
      rfl
    · rw [show polyCounter (id n, sys) = countSystemExhaustive (id n, sys) by
          simp [polyCounter, hnum, id_eq]]
      exact countSystemExhaustive_eq_commonZeroCount fun eq heq => ⟨hcan eq heq, hvars eq heq⟩
  · intro x
    by_cases hent : entersSparseFastPath k Ncut x.1 (B x.1) x.2 = true
    · exact sharpLeafFast_le (n₀ := n₀) (A := A) (cTest := cTest) (dTest := dTest)
        (hR := fun _ => rfl) (hBform := fun _ => rfl) (hCut := le_rfl)
        (heBig := rfl) (hCbig := by omega) hPb hQb hSb hCpoly x hent
    · exact sharpLeafSlow_le hPb rfl (by omega) x (by simpa using hent)
  · intro x
    exact hPb _
  · intro x
    exact sparseCNFLeafCounter_le_two_pow_numVars id B k Ncut polyCounter x

/-- Inverse group budget `max 1 ⌈√⌈log₂ n⌉⌉`, the `M = 1` heavy-incidence cutoff. -/
def budget (n : ℕ) : ℕ := max 1 (heavyIncidenceCutoff 1 n)

private theorem budget_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Nat.sqrt (Nat.clog 2 n) ≤ budget n ∧ budget n ≤ Nat.sqrt (Nat.clog 2 n) + 1 := by
  have hn0 : (0 : ℕ) < n := by omega
  have hdiv : ⌈((1 : ℕ) : ℝ) / (n : ℝ)⌉₊ = 1 := by
    refine (Nat.ceil_eq_iff (by decide : (1 : ℕ) ≠ 0)).mpr ⟨?_, ?_⟩
    · rw [show (((1 : ℕ) - 1 : ℕ) : ℝ) = 0 by simp, Nat.cast_one]
      exact div_pos one_pos (by exact_mod_cast hn0)
    · rw [Nat.cast_one, div_le_one (by exact_mod_cast hn0)]
      exact_mod_cast hn
  have hcut := heavyIncidenceCutoff_eq_ceil_mul (M := 1) hn
  rw [hdiv, Nat.one_mul] at hcut
  have hfloor : ⌊Real.sqrt (Nat.clog 2 n)⌋₊ = Nat.sqrt (Nat.clog 2 n) :=
    Real.nat_floor_real_sqrt_eq_nat_sqrt
  rw [← hfloor]
  constructor
  · rw [budget, hcut]
    exact (Nat.floor_le_ceil _).trans (Nat.le_max_right _ _)
  · rw [budget, hcut]
    exact (Nat.max_le).mpr ⟨by omega, Nat.ceil_le_floor_add_one _⟩

private theorem computableInPolyTime_budget :
    ComputableInPolyTime (fun p : Unit × ℕ => budget p.2)
      (encProd encUnit encUnary) encNat := by
  have hconst : ComputableInPolyTime (fun _ : Unit × ℕ => (1 : ℕ))
      (encProd encUnit encUnary) encNat := by fun_prop
  have hproj : ComputableInPolyTime (fun p : Unit × ℕ => p.2)
      (encProd encUnit encUnary) encUnary := by polytime
  exact binary_max' hconst (ParameterCheck.computableInPolyTime_heavyIncidenceCutoff_apply hconst
    (ComputableInPolyTime.unary_to_binary.comp hproj))

/-- The occurrence bound of a threshold base at most `(2A) t²`, with `t ≤ 2 √λ`,
is at most `k (2A)^(k-1) 2^(2k-1) λ^(k-1)`. -/
theorem occBound_le_scaled (k : ℕ) (hk : 2 ≤ k) (A t lam : ℕ) (ht1 : 1 ≤ t)
    (hts : t ≤ 2 * Nat.sqrt lam)
    (hA : ∀ B, 1 ≤ B → countingThresholdBase k B ≤ A * B * (Nat.clog 2 B + 1)) :
    occBound k (countingThresholdBase k t) ≤
      k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1) * lam ^ (k - 1) := by
  set M := countingThresholdBase k t
  set D := k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1)
  have hM : M ≤ (2 * A) * t ^ 2 := by
    calc M ≤ A * t * (Nat.clog 2 t + 1) := hA t ht1
      _ ≤ A * t * (2 * t) := Nat.mul_le_mul_left _ (by
          calc Nat.clog 2 t + 1 ≤ t + 1 := Nat.add_le_add_right (Nat.clog_le_self 2 t) _
            _ ≤ 2 * t := by omega)
      _ = (2 * A) * t ^ 2 := by ring
  have hsum : ∑ j ∈ Finset.range k, countingThreshold M j ≤ k * M ^ (k - 1) := by
    calc ∑ j ∈ Finset.range k, countingThreshold M j
        = ∑ j ∈ Finset.range k, M ^ j := by simp [countingThreshold]
      _ ≤ ∑ j ∈ Finset.range k, M ^ (k - 1) := by
          refine Finset.sum_le_sum fun j hj =>
            Nat.pow_le_pow_right (show 0 < M by
              have := two_le_countingThresholdBase k t; omega) ?_
          have := Finset.mem_range.mp hj
          omega
      _ = k * M ^ (k - 1) := by simp [Finset.sum_const, Finset.card_range]
  have hpow : M ^ (k - 1) ≤ (2 * A) ^ (k - 1) * t ^ (2 * (k - 1)) := by
    calc M ^ (k - 1) ≤ ((2 * A) * t ^ 2) ^ (k - 1) := Nat.pow_le_pow_left hM _
      _ = (2 * A) ^ (k - 1) * t ^ (2 * (k - 1)) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have htpow : t ^ (2 * (k - 1)) ≤ 2 ^ (2 * (k - 1)) * lam ^ (k - 1) := by
    calc t ^ (2 * (k - 1)) ≤ (2 * Nat.sqrt lam) ^ (2 * (k - 1)) := Nat.pow_le_pow_left hts _
      _ = 2 ^ (2 * (k - 1)) * (Nat.sqrt lam ^ 2) ^ (k - 1) := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ 2 ^ (2 * (k - 1)) * lam ^ (k - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sqrt_le' lam) _)
  have hocc : occBound k M ≤ D * lam ^ (k - 1) := by
    calc occBound k M = 2 * ∑ j ∈ Finset.range k, countingThreshold M j := rfl
      _ ≤ 2 * (k * M ^ (k - 1)) := Nat.mul_le_mul_left _ hsum
      _ ≤ 2 * (k * ((2 * A) ^ (k - 1) * (2 ^ (2 * (k - 1)) * lam ^ (k - 1)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (hpow.trans (Nat.mul_le_mul_left _ htpow)))
      _ = D * lam ^ (k - 1) := by
          have hexp : 1 + (k - 1) + 2 * (k - 1) = (k - 1) + (2 * k - 1) := by omega
          have htwo : 2 * 2 ^ (k - 1) * 2 ^ (2 * (k - 1)) =
              2 ^ (k - 1) * 2 ^ (2 * k - 1) := by
            rw [show 2 * 2 ^ (k - 1) * 2 ^ (2 * (k - 1)) =
                2 ^ (1 + (k - 1) + 2 * (k - 1)) by
              rw [Nat.mul_comm 2, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.add_comm,
                ← Nat.pow_add], hexp, Nat.pow_add]
          dsimp [D]
          rw [Nat.mul_pow]
          have hL : 2 * (k * (2 ^ (k - 1) * A ^ (k - 1) *
              (2 ^ (2 * (k - 1)) * lam ^ (k - 1)))) =
              k * A ^ (k - 1) * lam ^ (k - 1) *
                (2 * 2 ^ (k - 1) * 2 ^ (2 * (k - 1))) := by ring
          have hR : k * (2 ^ (k - 1) * A ^ (k - 1)) * 2 ^ (2 * k - 1) * lam ^ (k - 1) =
              k * A ^ (k - 1) * lam ^ (k - 1) * (2 ^ (k - 1) * 2 ^ (2 * k - 1)) := by ring
          rw [hL, hR, htwo]
  exact hocc

/-- Past an explicit logarithmic threshold, one more than the occurrence bound of the
`⌈√⌈log₂ n⌉⌉` schedule fits in `⌈log₂ (n + 2)⌉ ^ k`. -/
theorem occBound_add_one_le_clog_pow (k : ℕ) (hk : 2 ≤ k) (A : ℕ)
    (hA : ∀ B, 1 ≤ B → countingThresholdBase k B ≤ A * B * (Nat.clog 2 B + 1)) {n : ℕ}
    (hn : k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1) + 1 ≤ Nat.clog 2 n) :
    occBound k (countingThresholdBase k (budget n)) + 1 ≤ Nat.clog 2 (n + 2) ^ k := by
  set lam := Nat.clog 2 n
  set t := budget n
  set M := countingThresholdBase k t
  set D := k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1)
  have hlam : D + 1 ≤ lam := hn
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have : Nat.clog 2 0 = 0 := by decide
    simp [lam, this] at hlam
  have ⟨_hsqrt, hup⟩ := budget_sqrt hn1
  have ht1 : 1 ≤ t := le_max_left _ _
  have hts : t ≤ 2 * Nat.sqrt lam := by
    have hs : 1 ≤ Nat.sqrt lam := Nat.succ_le_of_lt (Nat.sqrt_pos.mpr (by omega : 0 < lam))
    calc t ≤ Nat.sqrt lam + 1 := hup
      _ ≤ 2 * Nat.sqrt lam := by omega
  have hocc := occBound_le_scaled k hk A t lam ht1 hts hA
  have hsub : D * lam ^ (k - 1) ≤ lam ^ k - 1 := by
    have hD : D ≤ lam - 1 := by omega
    have hmul : lam ^ (k - 1) * lam = lam ^ k := by
      calc lam ^ (k - 1) * lam = lam ^ (k - 1) * lam ^ 1 := by rw [Nat.pow_one]
        _ = lam ^ ((k - 1) + 1) := (Nat.pow_add _ _ _).symm
        _ = lam ^ k := by congr 1; omega
    calc D * lam ^ (k - 1) ≤ (lam - 1) * lam ^ (k - 1) := Nat.mul_le_mul_right _ hD
      _ = lam ^ k - lam ^ (k - 1) := by rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one, hmul]
      _ ≤ lam ^ k - 1 := Nat.sub_le_sub_left (Nat.one_le_pow _ _ (by omega)) _
  calc occBound k M + 1 ≤ lam ^ k := by
        exact (Nat.add_le_add_right (hocc.trans hsub) 1).trans_eq
          (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)))
    _ ≤ Nat.clog 2 (n + 2) ^ k :=
        Nat.pow_le_pow_left (Nat.clog_mono_right _ (Nat.le_add_right _ _)) _

private theorem computableInPolyTime_threshold (k : ℕ) :
    ComputableInPolyTime
      (fun x : ScheduleContext × ℕ × ℕ =>
        decide (countingThreshold (countingThresholdBase k (budget x.1.2)) x.2.1 ≤ x.2.2))
      (encProd encScheduleContext (encProd encUnary encUnary)) encBool :=
  computableInPolyTime_countingThreshold_le_binary.comp
    ((((computableInPolyTime_countingThresholdBase k).comp computableInPolyTime_budget).comp
        (fst encScheduleContext (encProd encUnary encUnary))).prod
      (snd encScheduleContext (encProd encUnary encUnary)))

/-- Depth of the `⌈√⌈log₂ n⌉⌉` schedule is polynomial in the encoding length. -/
theorem polyBounded_depth (k : ℕ) (hk : 2 ≤ k) :
    PolyBounded (fun x : Unit × ℕ × CNF ℕ =>
      (encProd encUnit (encProd encUnary encCNF) x).length)
      (fun x => countingDepthCoeff k (countingThresholdBase k (budget x.2.1))) := by
  obtain ⟨A, hA⟩ := exists_countingThresholdBase_le_mul_clog hk
  let C := countingBChoiceCoeff k * (2 * A + 2) ^ k
  refine PolyBounded.of_forall_le C (2 * k) fun x => ?_
  set n := x.2.1
  have hbudget : budget n ≤ n + 2 := by
    cases n with
    | zero =>
      have : heavyIncidenceCutoff 1 0 = 0 := by decide
      simp [budget, this]
    | succ n =>
      have ⟨_, hup⟩ := budget_sqrt (Nat.succ_pos n)
      exact (hup.trans (Nat.add_le_add_right (Nat.sqrt_le_self _) _)).trans
        ((Nat.add_le_add_right (Nat.clog_le_self 2 _) _).trans (by omega))
  have ht : 1 ≤ budget n := le_max_left _ _
  have hM : countingThresholdBase k (budget n) ≤ (2 * A + 2) * (n + 2) ^ 2 := by
    calc countingThresholdBase k (budget n)
        ≤ A * budget n * (Nat.clog 2 (budget n) + 1) := hA _ ht
      _ ≤ A * (n + 2) * (n + 3) := by
          have hclog : Nat.clog 2 (budget n) + 1 ≤ n + 3 :=
            (Nat.add_le_add_right (Nat.clog_le_self 2 _) _).trans (by omega)
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hbudget) hclog
      _ = A * (n + 2) ^ 2 + A * (n + 2) := by ring
      _ ≤ (2 * A) * (n + 2) ^ 2 := by
          have : A * (n + 2) ≤ A * (n + 2) ^ 2 := by
            rw [Nat.pow_two]
            exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
          have hsum := Nat.add_le_add_left this (A * (n + 2) ^ 2)
          simpa [Nat.two_mul, Nat.add_mul] using hsum
      _ ≤ (2 * A + 2) * (n + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hdepth := countingDepthCoeff_le_mul_pow (k := k)
    (M := countingThresholdBase k (budget n))
    (show 1 ≤ countingThresholdBase k (budget n) by
      have := two_le_countingThresholdBase k (budget n); omega)
  have hn : n + 2 ≤ (encProd encUnit (encProd encUnary encCNF) x).length + 1 := by
    dsimp [n]
    simp only [List.length_append, length_delimit, List.length_replicate]
    omega
  have hpow : countingThresholdBase k (budget n) ^ (k - 2) ≤
      (2 * A + 2) ^ (k - 2) * (n + 2) ^ (2 * (k - 2)) := by
    calc _ ≤ ((2 * A + 2) * (n + 2) ^ 2) ^ (k - 2) := Nat.pow_le_pow_left hM _
      _ = (2 * A + 2) ^ (k - 2) * (n + 2) ^ (2 * (k - 2)) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  calc countingDepthCoeff k _ ≤ countingBChoiceCoeff k *
        ((2 * A + 2) ^ (k - 2) * (n + 2) ^ (2 * (k - 2))) := by
          exact hdepth.trans (Nat.mul_le_mul_left _ hpow)
    _ ≤ C * ((encProd encUnit (encProd encUnary encCNF) x).length + 1) ^ (2 * k) := by
        have hbase : n + 2 ≤ (encProd encUnit (encProd encUnary encCNF) x).length + 1 := hn
        have hdeg : 2 * (k - 2) ≤ 2 * k := by omega
        calc countingBChoiceCoeff k * ((2 * A + 2) ^ (k - 2) * (n + 2) ^ (2 * (k - 2)))
            ≤ countingBChoiceCoeff k * ((2 * A + 2) ^ k * (n + 2) ^ (2 * k)) := by
              refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
              · exact Nat.pow_le_pow_right (by omega) (by omega : k - 2 ≤ k)
              · exact Nat.pow_le_pow_right (by omega) hdeg
          _ = C * (n + 2) ^ (2 * k) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)

/-- A valid declared input's encoding is polynomial in `n + m`. -/
theorem enc_declared_le {k n : ℕ} {ψ : CNF ℕ} (hv : validDeclaredInput k n ψ = true) :
    (encProd encUnary encCNF (n, ψ)).length + 1 ≤ (n + ψ.length + 2) ^ (10 * k + 14) := by
  have ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
  have hlit (c : Clause ℕ) (hc : c ∈ ψ) (lit : ℕ × Bool) (hl : lit ∈ c) :
      (encProd encNat encBool lit).length ≤ 2 * n + 4 := by
    rw [length_encProd]
    have hvlt : lit.1 < n := by
      have hvmem : lit.1 ∈ ψ.vars := CNF.mem_vars.2 ⟨c, hc, lit.2, hl⟩
      exact Finset.mem_range.mp (hsub (List.mem_toFinset.mpr hvmem))
    have hsize : (encNat lit.1).length ≤ lit.1 := by
      change (Nat.bits lit.1).length ≤ lit.1
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr lit.1.lt_two_pow_self
    have hbool : (encBool lit.2).length ≤ 1 := by simp [encBool]
    omega
  have hclause (c : Clause ℕ) (hc : c ∈ ψ) :
      (encList (encProd encNat encBool) c).length ≤ (k + 1) * (4 * n + 9) := by
    calc _ ≤ c.length * (2 * (2 * n + 4) + 1) := length_encList_le _ _ (hlit c hc)
      _ = c.length * (4 * n + 9) := by ring
      _ ≤ k * (4 * n + 9) := Nat.mul_le_mul_right _ (hw c hc)
      _ ≤ (k + 1) * (4 * n + 9) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hcnf : (encCNF ψ).length ≤ ψ.length * (2 * ((k + 1) * (4 * n + 9)) + 1) :=
    length_encList_le _ ψ fun c hc => hclause c hc
  let B := n + ψ.length + 2
  have hB : 2 ≤ B := by omega
  have hpair : (encProd encUnary encCNF (n, ψ)).length + 1 =
      2 * n + 2 + (encCNF ψ).length := by
    rw [length_encProd]; enc_len
  have hwide : 2 * ((k + 1) * (4 * n + 9)) + 1 ≤ (10 * (k + 1) + 1) * B := by
    have hnB : n ≤ B := by omega
    have : (k + 1) * (4 * n + 9) ≤ (k + 1) * (5 * B) := by
      gcongr
      omega
    nlinarith
  have hquad : (encProd encUnary encCNF (n, ψ)).length + 1 ≤ (10 * k + 12) * B ^ 2 := by
    have hsq : 2 * B ≤ B ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hB
    have hm : ψ.length ≤ B := by omega
    calc (encProd encUnary encCNF (n, ψ)).length + 1
        = 2 * n + 2 + (encCNF ψ).length := hpair
      _ ≤ 2 * B + ψ.length * (2 * ((k + 1) * (4 * n + 9)) + 1) := by
          omega
      _ ≤ 2 * B + ψ.length * ((10 * (k + 1) + 1) * B) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hwide) _
      _ ≤ B ^ 2 + (10 * (k + 1) + 1) * B ^ 2 := by
          have hmul : ψ.length * ((10 * (k + 1) + 1) * B) ≤
              (10 * (k + 1) + 1) * B ^ 2 := by
            rw [Nat.mul_left_comm]
            refine Nat.mul_le_mul_left _ ?_
            rw [Nat.pow_two]
            exact Nat.mul_le_mul_right _ hm
          exact Nat.add_le_add hsq hmul
      _ = (10 * k + 12) * B ^ 2 := by ring
  exact hquad.trans (Nat.mul_pow_le_pow_of_add_le hB (by omega))

/-- Lemma D.2 leaf time, read on one schedule leaf: the projection overhead plus the leaf
time is `2 ^ ((C + 1) · sharpCountingExponent n)` up to a polynomial in the leaf encoding. -/
theorem sharpLeafScheduleTime_le {k : ℕ} {Tg : ℕ × CNF ℕ → ℕ} {Cg eg dProj : ℕ}
    (htime : ∀ y : ℕ × CNF ℕ, (Tg y : ℝ) ≤
      ((encProd encUnary encCNF y).length + 1 : ℝ) ^ eg *
        (2 : ℝ) ^ ((Cg : ℝ) * (sharpCountingExponent y.1 + 1))) :
    ∀ x : ScheduleContext × CNF ℕ,
      x.2.length ≤ occBound k (countingThresholdBase k (budget x.1.2)) * x.1.2 + 1 →
      ((((encScheduleLeaf x).length + 1) ^ dProj + Tg (x.1.2, x.2) : ℕ) : ℝ) ≤
        ((2 ^ (Cg + 1) : ℕ) : ℝ) *
          (((encScheduleLeaf x).length : ℝ) + 1) ^ (max dProj eg) *
            (2 : ℝ) ^ (((Cg + 1 : ℕ) : ℝ) * sharpCountingExponent x.1.2) := by
  intro x _
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_two]
  simp only [Nat.cast_one]
  have henc : (encProd encUnary encCNF (x.1.2, x.2)).length ≤
      (encScheduleLeaf x).length := by
    simp only [encScheduleLeaf, encScheduleContext, length_encProd]
    enc_len
  set L := (encScheduleLeaf x).length
  set inner := (encProd encUnary encCNF (x.1.2, x.2)).length
  set s := sharpCountingExponent x.1.2
  have hs : (0 : ℝ) ≤ s := sharpCountingExponent_nonneg _
  have hTg := htime (x.1.2, x.2)
  have hmono : (inner : ℝ) + 1 ≤ (L : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right henc 1
  have hbase : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith
  let P : ℝ := ((L : ℝ) + 1) ^ (max dProj eg)
  let E : ℝ := (Cg : ℝ) * (s + 1)
  have hpoly : ((L : ℝ) + 1) ^ dProj ≤ P :=
    pow_le_pow_right₀ hbase (Nat.le_max_left _ _)
  have hleafPow : ((inner : ℝ) + 1) ^ eg ≤ ((L : ℝ) + 1) ^ eg :=
    pow_le_pow_left₀ (by positivity) hmono _
  have hdeg : ((L : ℝ) + 1) ^ eg ≤ P :=
    pow_le_pow_right₀ hbase (Nat.le_max_right _ _)
  have hTgP : (Tg (x.1.2, x.2) : ℝ) ≤ P * (2 : ℝ) ^ E := by
    have hrew : (Tg (x.1.2, x.2) : ℝ) ≤ ((inner : ℝ) + 1) ^ eg * (2 : ℝ) ^ E := by
      simpa [inner, s, E] using hTg
    exact hrew.trans (mul_le_mul_of_nonneg_right (hleafPow.trans hdeg) (by positivity))
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ E :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have htwo : (1 : ℝ) + (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (E + 1) := by
    have : (1 : ℝ) + (2 : ℝ) ^ E ≤ (2 : ℝ) ^ E + (2 : ℝ) ^ E := by linarith
    have hsum : (2 : ℝ) ^ E + (2 : ℝ) ^ E = (2 : ℝ) ^ (E + 1) := by
      rw [← two_mul, mul_comm, ← Real.rpow_add_one (by norm_num)]
    linarith
  have hexp : E + 1 ≤ ((Cg + 1 : ℕ) : ℝ) * (s + 1) := by
    dsimp [E]; push_cast; linarith
  calc ((L : ℝ) + 1) ^ dProj + (Tg (x.1.2, x.2) : ℝ)
      ≤ P + P * (2 : ℝ) ^ E := add_le_add hpoly hTgP
    _ = P * ((1 : ℝ) + (2 : ℝ) ^ E) := by ring
    _ ≤ P * (2 : ℝ) ^ (E + 1) := mul_le_mul_of_nonneg_left htwo (by positivity)
    _ ≤ P * (2 : ℝ) ^ (((Cg + 1 : ℕ) : ℝ) * (s + 1)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)
    _ = (2 ^ (Cg + 1)) * (((encScheduleLeaf x).length : ℝ) + 1) ^ (max dProj eg) *
          (2 : ℝ) ^ (((Cg + 1 : ℕ) : ℝ) * sharpCountingExponent x.1.2) := by
        have hconst : (2 : ℝ) ^ ((Cg + 1 : ℕ) : ℝ) = (2 ^ (Cg + 1) : ℝ) := by
          rw [Real.rpow_natCast]
        have hexpAdd : ((Cg + 1 : ℕ) : ℝ) * (s + 1) =
            ((Cg + 1 : ℕ) : ℝ) * s + ((Cg + 1 : ℕ) : ℝ) := by ring
        rw [hexpAdd, Real.rpow_add (by norm_num)]
        rw [mul_comm ((2 : ℝ) ^ (((Cg + 1 : ℕ) : ℝ) * s)), hconst]
        dsimp [P, L, s]
        ring_nf

/-- One more than the round count of the `⌈√⌈log₂ n⌉⌉` schedule is
`2 ^ (19 · sharpCountingExponent n)`, up to the constant `2 ^ 22`. -/
theorem rounds_add_one_le_sharp {k : ℕ} {x : ℕ × CNF ℕ}
    (hv : validDeclaredInput k x.1 x.2 = true) :
    ((rounds (budget x.1) x.2 + 1 : ℕ) : ℝ) ≤
      ((2 ^ 22 : ℕ) : ℝ) * (2 : ℝ) ^ ((19 : ℝ) * sharpCountingExponent x.1) := by
  have hvars : x.2.numVars ≤ x.1 := by
    have ⟨_, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
    simpa [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub
  have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ ((19 : ℝ) * sharpCountingExponent x.1) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) (sharpCountingExponent_nonneg _))
  by_cases h20 : 20 ≤ x.1
  · have hs := one_le_sharpCountingExponent h20
    have hdiv := div_mul_clog_le_sharpCountingExponent h20
    have ⟨hge, _⟩ := budget_sqrt (by omega : 1 ≤ x.1)
    have hsqrt : 1 ≤ Nat.sqrt (Nat.clog 2 x.1) := by
      refine Nat.succ_le_of_lt (Nat.sqrt_pos.mpr ?_)
      exact Nat.clog_pos (by decide) (by omega)
    have hquot : x.1 / budget x.1 ≤ x.1 / Nat.sqrt (Nat.clog 2 x.1) := by
      refine (Nat.le_div_iff_mul_le hsqrt).mpr ?_
      calc (x.1 / budget x.1) * Nat.sqrt (Nat.clog 2 x.1)
          ≤ (x.1 / budget x.1) * budget x.1 := Nat.mul_le_mul_left _ hge
        _ ≤ x.1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    have hlog : Nat.sqrt (Nat.log 2 x.1) ≤
        Nat.sqrt (Nat.clog 2 x.1) * Nat.clog 2 (Nat.clog 2 x.1) := by
      have hclog : 1 ≤ Nat.clog 2 (Nat.clog 2 x.1) := by
        refine Nat.succ_le_of_lt (Nat.clog_pos (by decide) ?_)
        refine Nat.lt_of_not_le fun h => ?_
        have := (Nat.clog_le_iff_le_pow (by decide)).mp h
        omega
      exact (Nat.sqrt_le_sqrt (Nat.log_le_clog _ _)).trans
        (Nat.le_mul_of_pos_right _ hclog)
    have hreal : ((x.1 / budget x.1 : ℕ) : ℝ) ≤ 16 * sharpCountingExponent x.1 := by
      have hrpos : 0 < Nat.sqrt (Nat.log 2 x.1) :=
        Nat.sqrt_pos.mpr (Nat.log_pos (by decide) (by omega))
      have hcross : ((x.1 : ℝ) / Nat.sqrt (Nat.clog 2 x.1)) ≤
          ((x.1 * Nat.clog 2 (Nat.clog 2 x.1) : ℕ) : ℝ) /
            (Nat.sqrt (Nat.log 2 x.1) : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast hsqrt) (by exact_mod_cast hrpos)]
        have hlogR : (Nat.sqrt (Nat.log 2 x.1) : ℝ) ≤
            (Nat.sqrt (Nat.clog 2 x.1) : ℝ) * Nat.clog 2 (Nat.clog 2 x.1) := by
          exact_mod_cast hlog
        have hlogR : (Nat.sqrt (Nat.log 2 x.1) : ℝ) ≤
            (Nat.sqrt (Nat.clog 2 x.1) : ℝ) * (Nat.clog 2 (Nat.clog 2 x.1) : ℝ) := by
          exact_mod_cast hlog
        have hmul := mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg x.1)
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
      exact (Nat.cast_le.mpr hquot).trans <|
        Nat.cast_div_le.trans (hcross.trans hdiv)
    have hexp : ((x.1 / budget x.1 + 3 : ℕ) : ℝ) ≤
        19 * sharpCountingExponent x.1 := by
      have h3 : (3 : ℝ) ≤ 3 * sharpCountingExponent x.1 := by
        simpa using mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 3)
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith
    have hpow : rounds (budget x.1) x.2 + 1 ≤ 2 ^ (x.1 / budget x.1 + 3) := by
      rw [rounds, CNF.length_distinctVars]
      calc 2 ^ (x.2.numVars / budget x.1 + 2) + 1
          ≤ 2 ^ (x.2.numVars / budget x.1 + 2) + 2 ^ (x.2.numVars / budget x.1 + 2) := by
            exact Nat.add_le_add_left Nat.one_le_two_pow _
        _ = 2 ^ (x.2.numVars / budget x.1 + 3) := by
            rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
        _ ≤ 2 ^ (x.1 / budget x.1 + 3) :=
            Nat.pow_le_pow_right (by decide)
              (Nat.add_le_add_right (Nat.div_le_div_right hvars) _)
    calc ((rounds (budget x.1) x.2 + 1 : ℕ) : ℝ)
        ≤ ((2 ^ (x.1 / budget x.1 + 3) : ℕ) : ℝ) := Nat.cast_le.mpr hpow
      _ = (2 : ℝ) ^ ((x.1 / budget x.1 + 3 : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (19 * sharpCountingExponent x.1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ ((2 ^ 22 : ℕ) : ℝ) * (2 : ℝ) ^ ((19 : ℝ) * sharpCountingExponent x.1) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _)
            (by exact_mod_cast (show 1 ≤ 2 ^ 22 by decide))
  · have hsmall : rounds (budget x.1) x.2 + 1 ≤ 2 ^ 22 := by
      rw [rounds, CNF.length_distinctVars]
      have hdiv : x.2.numVars / budget x.1 + 2 ≤ 21 := by
        have : x.2.numVars ≤ 19 := by omega
        exact Nat.add_le_add_right ((Nat.div_le_self _ _).trans this) _
      calc 2 ^ (x.2.numVars / budget x.1 + 2) + 1 ≤ 2 ^ 21 + 1 :=
            Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hdiv) _
        _ ≤ 2 ^ 22 := by decide
    calc ((rounds (budget x.1) x.2 + 1 : ℕ) : ℝ)
        ≤ ((2 ^ 22 : ℕ) : ℝ) := Nat.cast_le.mpr hsmall
      _ ≤ ((2 ^ 22 : ℕ) : ℝ) * (2 : ℝ) ^ ((19 : ℝ) * sharpCountingExponent x.1) := by
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) hpos

/-- The schedule counter's encoding-length time bound is polynomial in `n + m` times
`2 ^ ((A + 1) · sharpCountingExponent n)`. -/
theorem arbitraryDensityTime_le {k : ℕ} {T : ℕ × CNF ℕ → ℕ} {Aj c e : ℕ}
    (hTenc : ∀ x : ℕ × CNF ℕ, (T x : ℝ) ≤
      c * ((2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
        (((encScheduleInput x).length : ℝ) + 1) ^ e) + c)
    {x : ℕ × CNF ℕ} (hn : 20 ≤ x.1) (hv : validDeclaredInput k x.1 x.2 = true) :
    (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ (c + 2 * (10 * k + 14) * e) *
      (2 : ℝ) ^ (((Aj + 1 : ℕ) : ℝ) * sharpCountingExponent x.1) := by
  let E := 10 * k + 14
  have henc := enc_declared_le hv
  have hBound := hTenc x
  set B := x.1 + x.2.length + 1
  have hB : 2 ≤ B := by omega
  change (T x : ℝ) ≤ (B : ℝ) ^ (c + 2 * E * e) *
    (2 : ℝ) ^ (((Aj + 1 : ℕ) : ℝ) * sharpCountingExponent x.1)
  have hs := one_le_sharpCountingExponent hn
  have hsize : (encScheduleInput x).length + 1 ≤ (2 * B) ^ E :=
    henc.trans (Nat.pow_le_pow_left (by omega : x.1 + x.2.length + 2 ≤ 2 * B) _)
  have hmain : (T x : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
      (((encScheduleInput x).length : ℝ) + 1) ^ e + c := by
    simpa [mul_assoc] using hBound
  have hpolyN : ((encScheduleInput x).length + 1) ^ e ≤ 2 ^ (E * e) * B ^ (E * e) := by
    calc ((encScheduleInput x).length + 1) ^ e ≤ ((2 * B) ^ E) ^ e :=
          Nat.pow_le_pow_left hsize _
      _ = (2 * B) ^ (E * e) := by rw [← Nat.pow_mul]
      _ = 2 ^ (E * e) * B ^ (E * e) := by rw [Nat.mul_pow]
  have htwoN : 2 ^ (E * e) ≤ B ^ (E * e) := Nat.pow_le_pow_left hB _
  have hc : (c : ℝ) ≤ (B : ℝ) ^ c := by exact_mod_cast const_le_pow hB
  have hpolyR : (((encScheduleInput x).length : ℝ) + 1) ^ e ≤
      (2 : ℝ) ^ (E * e) * (B : ℝ) ^ (E * e) := by exact_mod_cast hpolyN
  have htwoR : (2 : ℝ) ^ (E * e) ≤ (B : ℝ) ^ (E * e) := by exact_mod_cast htwoN
  have hfactor : (1 : ℝ) ≤ (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
      (B : ℝ) ^ (2 * E * e) := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) :=
      Real.one_le_rpow (by norm_num)
        (mul_nonneg (Nat.cast_nonneg _) (sharpCountingExponent_nonneg _))
    have hBone : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    have hBpow : (1 : ℝ) ≤ (B : ℝ) ^ (2 * E * e) := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hBone (2 * E * e)
    exact le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1)
      (mul_le_mul h2 hBpow (by positivity) (by positivity))
  have hexpLe : (Aj : ℝ) * sharpCountingExponent x.1 + 1 ≤
      ((Aj + 1 : ℕ) : ℝ) * sharpCountingExponent x.1 := by
    rw [Nat.cast_add, Nat.cast_one]
    have : (1 : ℝ) ≤ sharpCountingExponent x.1 := by exact_mod_cast hs
    linarith
  have hcoeff : (0 : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  have hstep1 : (T x : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
      ((2 : ℝ) ^ (E * e) * (B : ℝ) ^ (E * e)) + c := by
    have hmul := mul_le_mul_of_nonneg_left hpolyR hcoeff
    linarith
  have hstep2 : (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
      ((2 : ℝ) ^ (E * e) * (B : ℝ) ^ (E * e)) ≤
      (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
        ((B : ℝ) ^ (E * e) * (B : ℝ) ^ (E * e)) := by
    have hinner : (2 : ℝ) ^ (E * e) * (B : ℝ) ^ (E * e) ≤
        (B : ℝ) ^ (E * e) * (B : ℝ) ^ (E * e) :=
      mul_le_mul_of_nonneg_right htwoR
        (pow_nonneg (by exact_mod_cast (show 0 ≤ B by omega)) _)
    exact mul_le_mul_of_nonneg_left hinner hcoeff
  have hjoin : (B : ℝ) ^ (E * e) * (B : ℝ) ^ (E * e) = (B : ℝ) ^ (2 * E * e) := by
    rw [← pow_add]
    congr 1
    ring
  have hstep3 : (T x : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
      (B : ℝ) ^ (2 * E * e) + c := by
    have := hstep1.trans (add_le_add_left hstep2 _)
    simpa [hjoin] using this
  have hstep4 : (T x : ℝ) ≤ (2 : ℝ) * ((c : ℝ) *
      (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) * (B : ℝ) ^ (2 * E * e)) := by
    have hcLe : (c : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
        (B : ℝ) ^ (2 * E * e) := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hfactor
    linarith
  have hstep5 : (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
      (B : ℝ) ^ (2 * E * e) ≤
      (B : ℝ) ^ c * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
        (B : ℝ) ^ (2 * E * e) := by
    have hrest : (0 : ℝ) ≤ (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
        (B : ℝ) ^ (2 * E * e) := by positivity
    rw [mul_assoc]
    calc (c : ℝ) * ((2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
            (B : ℝ) ^ (2 * E * e))
        ≤ (B : ℝ) ^ c * ((2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
            (B : ℝ) ^ (2 * E * e)) := mul_le_mul_of_nonneg_right hc hrest
      _ = (B : ℝ) ^ c * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
            (B : ℝ) ^ (2 * E * e) := by ring
  have hpowB : (B : ℝ) ^ c * (B : ℝ) ^ (2 * E * e) = (B : ℝ) ^ (c + 2 * E * e) := by
    rw [← pow_add]
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) =
      (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1 + 1) := by
    rw [mul_comm, ← Real.rpow_add_one (by norm_num)]
  calc (T x : ℝ)
      ≤ (2 : ℝ) * ((B : ℝ) ^ c * (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
          (B : ℝ) ^ (2 * E * e)) :=
        hstep4.trans (mul_le_mul_of_nonneg_left hstep5 (by norm_num))
    _ = (B : ℝ) ^ (c + 2 * E * e) *
          (2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1 + 1) := by
        rw [← hpowB, ← hpow2]
        ring
    _ ≤ (B : ℝ) ^ (c + 2 * E * e) *
          (2 : ℝ) ^ (((Aj + 1 : ℕ) : ℝ) * sharpCountingExponent x.1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexpLe

/-- **Arbitrary-density bound of Appendix D.3, as a step.** Not Theorem 1.1, and not the single
algorithm that attains both bounds in that appendix: the linear-density half is still open.
For each `k ≥ 2` there is a total declared counter. On a valid input it returns the model count
over the declared variables, in time polynomial in `n + m` times
`2 ^ (C · sharpCountingExponent n)` once `n ≥ 20`, and in polynomial workspace. -/
theorem exists_arbitraryDensityCounter (k : ℕ) (hk : 2 ≤ k) :
    ∃ (count : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (C e a b : ℕ),
      ComputableInO count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        CNF.modelCountOn x.2 (Finset.range x.1) else 0) ∧
      (∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
        (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1)) ∧
      (∀ x, validDeclaredInput k x.1 x.2 = true →
        S x ≤ a * (x.1 + x.2.length + 1) ^ b) := by
  obtain ⟨A, hA⟩ := exists_countingThresholdBase_le_mul_clog hk
  let Dcap := k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1)
  let weightK := 320000 * 2 ^ (3 * k) * (k + 2) ^ 3
  let nLeaf := max (2 ^ weightK) (2 ^ (Dcap + 1))
  obtain ⟨g, Tg, Sg, Cg, eg, ag, bg, hg, hcorrect, htime, hspace, hcap⟩ :=
    exists_sharpLeafMachine k hk nLeaf
  have hproj : ComputableInPolyTime (fun x : ScheduleContext × CNF ℕ => (x.1.2, x.2))
      encScheduleLeaf (encProd encUnary encCNF) := by polytime
  obtain ⟨dProj, _, hp⟩ := hproj.exists_degree
  have hleaf := hg.comp hp.inO
  have hspace' : PolyBounded (fun x => (encScheduleLeaf x).length)
      (fun x => ((encScheduleLeaf x).length + 1) ^ dProj + Sg (x.1.2, x.2)) := by
    refine PolyBounded.of_forall_le (ag + 1) (max dProj bg) fun x => ?_
    have henc : (encProd encUnary encCNF (x.1.2, x.2)).length ≤ (encScheduleLeaf x).length := by
      enc_len
    calc ((encScheduleLeaf x).length + 1) ^ dProj + Sg (x.1.2, x.2)
        ≤ ((encScheduleLeaf x).length + 1) ^ dProj +
            ag * ((encProd encUnary encCNF (x.1.2, x.2)).length + 1) ^ bg :=
          Nat.add_le_add_left (hspace _) _
      _ ≤ ((encScheduleLeaf x).length + 1) ^ (max dProj bg) +
            ag * ((encScheduleLeaf x).length + 1) ^ (max dProj bg) := by
          gcongr <;> omega
      _ = (ag + 1) * ((encScheduleLeaf x).length + 1) ^ (max dProj bg) := by ring
  let MOf (p : ScheduleContext) := countingThresholdBase k (budget p.2)
  let D (p : ScheduleContext) := countingDepthCoeff k (MOf p)
  let BOf (p : ScheduleContext) := budget p.2
  have hM1 : ∀ p, 1 ≤ MOf p := fun p =>
    (by decide : 1 ≤ 2).trans (two_le_countingThresholdBase k (budget p.2))
  have hK : 1 ≤ k := by omega
  have hleafTime := sharpLeafScheduleTime_le (k := k) (dProj := dProj) htime
  have hrounds (x : ℕ × CNF ℕ) (hv : validDeclaredInput k x.1 x.2 = true) :=
    rounds_add_one_le_sharp (k := k) (x := x) hv
  obtain ⟨count, T, S, Aj, c, e, a, b, hcomp, hcorr, hTenc, hSenc⟩ :=
    exists_declaredCounterOfSchedule k BOf MOf D k sharpCountingExponent
      computableInPolyTime_budget (computableInPolyTime_threshold k) hM1 hK
      (fun p => two_le_countingThresholdBase k (budget p.2)) (le_refl k)
      (fun p => countingTreeBound_countingThresholdBase hK (le_max_left _ _))
      (polyBounded_depth k hk) sharpCountingExponent_nonneg hleaf
      (fun p ψ hw hsub hlen => by
        by_cases hlt : p.2 < nLeaf
        · exact hcorrect p.2 ψ hw hsub (Or.inl hlt)
        · have hn0 : nLeaf ≤ p.2 := not_lt.mp hlt
          have hclog : Dcap + 1 ≤ Nat.clog 2 p.2 := by
            calc Dcap + 1 = Nat.clog 2 (2 ^ (Dcap + 1)) :=
                  (Nat.clog_pow 2 (Dcap + 1) one_lt_two).symm
              _ ≤ Nat.clog 2 p.2 := Nat.clog_mono_right _ ((le_max_right _ _).trans hn0)
          have hocc := occBound_add_one_le_clog_pow k hk A hA hclog
          have hcapLen : ψ.length ≤ Nat.clog 2 (p.2 + 2) ^ k * p.2 := by
            have hone : 1 ≤ Nat.clog 2 (p.2 + 2) ^ k :=
              Nat.one_le_pow _ _ (Nat.clog_pos (by decide) (by omega))
            have hsub1 : occBound k (MOf p) ≤ Nat.clog 2 (p.2 + 2) ^ k - 1 := by
              have : occBound k (MOf p) =
                  occBound k (countingThresholdBase k (budget p.2)) := rfl
              rw [this]
              exact Nat.le_sub_of_add_le hocc
            have hn1 : 1 ≤ p.2 := by
              have : 1 ≤ 2 ^ (Dcap + 1) := Nat.one_le_two_pow
              exact this.trans ((Nat.le_max_right _ _).trans hn0)
            calc ψ.length ≤ occBound k (MOf p) * p.2 + 1 := hlen
              _ ≤ (Nat.clog 2 (p.2 + 2) ^ k - 1) * p.2 + 1 :=
                  Nat.add_le_add_right (Nat.mul_le_mul_right _ hsub1) _
              _ ≤ Nat.clog 2 (p.2 + 2) ^ k * p.2 := by
                  rw [Nat.mul_sub_right_distrib, Nat.one_mul]
                  have : p.2 ≤ Nat.clog 2 (p.2 + 2) ^ k * p.2 :=
                    Nat.le_mul_of_pos_left _ hone
                  omega
          exact hcorrect p.2 ψ hw hsub (Or.inr hcapLen))
      (fun x => by simpa using hcap (x.1.2, x.2)) hspace'
      (2 ^ (Cg + 1)) (max dProj eg) (Cg + 1) 19 (2 ^ 22)
      (fun n => (19 : ℝ) * sharpCountingExponent n) hleafTime hrounds
      (fun n => by push_cast; ring)
  let E := 10 * k + 14
  refine ⟨count, T, S, Aj + 1, c + 2 * E * e, a * 2 ^ (E * b), E * b, hcomp, hcorr, ?_, ?_⟩
  · intro x hn hv
    exact arbitraryDensityTime_le hTenc hn hv
  · intro x hv
    have henc := enc_declared_le hv
    have hS := hSenc x
    set B := x.1 + x.2.length + 1
    have hsize : (encScheduleInput x).length + 1 ≤ (2 * B) ^ E :=
      henc.trans (Nat.pow_le_pow_left (by omega) _)
    calc S x ≤ a * ((encScheduleInput x).length + 1) ^ b := hS
      _ ≤ a * ((2 * B) ^ E) ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
      _ = a * (2 * B) ^ (E * b) := by rw [← Nat.pow_mul]
      _ = a * 2 ^ (E * b) * B ^ (E * b) := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ = a * 2 ^ (E * b) * (x.1 + x.2.length + 1) ^ (E * b) := rfl

end Cslib.Complexity.Theorem11Counter
