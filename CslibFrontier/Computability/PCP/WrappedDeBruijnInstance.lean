/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.WrappedDeBruijn
public import Mathlib.Data.Fin.VecNotation

/-!
# Wrapped de Bruijn coloring instances and unique paths

The first leg of the SAT-to-initial-gap-graph reduction of #8457 turns a CNF into a coloring
problem on the wrapped de Bruijn graph ([BenSassonSudan2008], §5.2, Definitions 5.5 and 5.7
and Theorem 5.8, following [PolishchukSpielman1994]). A vertex is a binary word of width `k + 1`
together with a cyclic layer. Each vertex has two successors in the next layer, one for each
edge bit, given by `wrappedDeBruijnWordStep`. A local predicate reads the color of a vertex and
the colors of its two successors. The source fixes the alphabet to four-bit colors and the
layer count to a power of two above five times the width; here both are parameters. This is the
hypothesis shape of `Cslib.PCP.exists_wrappedDeBruijnColoringPolynomial`, whose `accepts`
argument is exactly an instance's `accepts` when the instance has `orderOf g + 1` layers.

Routing a circuit through the graph rests on the de Bruijn property proved here: from any word,
the `k + 1` edge bits of a walk determine its endpoint, and every endpoint is reached by exactly
one bit sequence. After `k + 1` steps the word is the starting word plus the reversed bits.

Gate and wire constraints, permutation routing, the drawing of a CNF and its size bound remain
open under #8457. Dinur's Lemma 8.3 ([Dinur2007], §8.2) also composes the resulting verifier
with an assignment tester of polynomial size for polylogarithmic-bit alphabets. The library's
assignment tester is the Hadamard tester, whose proof length is exponential in the alphabet's
bit count, so that composition step needs a separate tester.

## Main definitions

* `Cslib.PCP.WrappedDeBruijnVertex`: words of width `k + 1` paired with `m + 1` cyclic layers.
* `Cslib.PCP.wrappedDeBruijnSuccessor`: the successor of a vertex along an edge bit.
* `Cslib.PCP.WrappedDeBruijnColoringInstance`: a width, a layer count and a local predicate.
* `Cslib.PCP.WrappedDeBruijnColoringInstance.Satisfiable`: some coloring meets every local
  predicate.
* `Cslib.PCP.wrappedDeBruijnWalk`: the endpoint of the walk following a sequence of edge bits.

## Main results

* `Cslib.PCP.val_wrappedDeBruijnWalk_snd`: a walk of length `t` advances the layer by `t`.
* `Cslib.PCP.wrappedDeBruijnWalk_fst`: after `k + 1` steps the word is the starting word plus
  the reversed bits.
* `Cslib.PCP.existsUnique_wrappedDeBruijnWalk`: between two vertices `k + 1` layers apart there
  is exactly one walk of length `k + 1`.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §5.2.
* [A. Polishchuk and D. A. Spielman, *Nearly-linear size holographic
  proofs*][PolishchukSpielman1994].
* [I. Dinur, *The PCP Theorem by Gap Amplification*][Dinur2007], Lemma 8.3.
-/

public section

namespace Cslib.PCP

/-- A vertex of the wrapped de Bruijn graph: a binary word of width `k + 1` and one of `m + 1`
cyclic layers. -/
abbrev WrappedDeBruijnVertex (k m : ℕ) : Type := (Fin (k + 1) → ZMod 2) × Fin (m + 1)

/-- The successor of a wrapped de Bruijn vertex along edge bit `b`: step the word and advance
the layer cyclically. -/
@[expose]
def wrappedDeBruijnSuccessor {k m : ℕ} (b : ZMod 2) (v : WrappedDeBruijnVertex k m) :
    WrappedDeBruijnVertex k m :=
  (wrappedDeBruijnWordStep b v.1, v.2 + 1)

/-- A wrapped de Bruijn coloring instance ([BenSassonSudan2008], Definition 5.7): words of width
`width + 1`, `depth + 1` cyclic layers, and at each vertex a predicate on the vertex's color
followed by the colors of its zero and one successors. -/
structure WrappedDeBruijnColoringInstance (A : Type*) where
  /-- Words have `width + 1` bits. -/
  width : ℕ
  /-- There are `depth + 1` cyclic layers. -/
  depth : ℕ
  /-- The local predicate at a vertex. -/
  accepts : WrappedDeBruijnVertex width depth → (Fin 3 → A) → Prop

namespace WrappedDeBruijnColoringInstance

variable {A : Type*} (I : WrappedDeBruijnColoringInstance A)

/-- The local predicate at `v` holds for `color`. -/
@[expose]
def Valid (color : WrappedDeBruijnVertex I.width I.depth → A)
    (v : WrappedDeBruijnVertex I.width I.depth) : Prop :=
  I.accepts v ![color v, color (wrappedDeBruijnSuccessor 0 v),
    color (wrappedDeBruijnSuccessor 1 v)]

/-- Some coloring satisfies the local predicate at every vertex. -/
@[expose]
def Satisfiable : Prop :=
  ∃ color : WrappedDeBruijnVertex I.width I.depth → A, ∀ v, I.Valid color v

end WrappedDeBruijnColoringInstance
/-- The endpoint of the walk from `v` that follows the edge bits in order, first bit first. -/
@[expose]
def wrappedDeBruijnWalk {k m : ℕ} (v : WrappedDeBruijnVertex k m) :
    {t : ℕ} → (Fin t → ZMod 2) → WrappedDeBruijnVertex k m
  | 0, _ => v
  | t + 1, bits =>
    wrappedDeBruijnSuccessor (bits (Fin.last t)) (wrappedDeBruijnWalk v (Fin.init bits))

/-- A walk of length `t` advances the layer by `t`, cyclically. -/
theorem val_wrappedDeBruijnWalk_snd {k m t : ℕ} (v : WrappedDeBruijnVertex k m)
    (bits : Fin t → ZMod 2) : ((wrappedDeBruijnWalk v bits).2 : ℕ) = (v.2 + t) % (m + 1) := by
  induction t with
  | zero => simp [wrappedDeBruijnWalk, Nat.mod_eq_of_lt v.2.isLt]
  | succ t ih =>
    simp only [wrappedDeBruijnWalk, wrappedDeBruijnSuccessor, Fin.val_add, ih, Fin.val_one']
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- The word after `t ≤ k + 1` steps: bits that entered at the front are read in reverse, and
the remaining positions hold the rotated starting word. -/
private theorem wrappedDeBruijnWalk_fst_apply {k m t : ℕ} (ht : t ≤ k + 1)
    (v : WrappedDeBruijnVertex k m) (bits : Fin t → ZMod 2) (j : Fin (k + 1)) :
    (wrappedDeBruijnWalk v bits).1 j =
      if h : j.val < t then v.1 ⟨j + (k + 1) - t, by omega⟩ + bits ⟨t - 1 - j, by omega⟩
      else v.1 ⟨j - t, by omega⟩ := by
  induction t generalizing j with
  | zero => simp [wrappedDeBruijnWalk]
  | succ t ih =>
    have ih' := ih (by omega) (Fin.init bits)
    simp only [wrappedDeBruijnWalk, wrappedDeBruijnSuccessor, wrappedDeBruijnWordStep]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.cases_zero, ih' (Fin.last k), dite_eq_right_of_eq_false (eq_false (by simp; omega)),
        dite_eq_left_of_eq_true (eq_true (by simp))]
      congr 1
      simp
    · rw [Fin.cases_succ, ih' i.castSucc]
      by_cases hi : i.val < t
      · rw [dite_eq_left_of_eq_true (eq_true (by simpa using hi)),
          dite_eq_left_of_eq_true (eq_true (by simp; omega))]
        simp only [Fin.init]
        congr 1
        · exact congrArg v.1 (Fin.ext (by simp; omega))
        · exact congrArg bits (Fin.ext (by simp; omega))
      · rw [dite_eq_right_of_eq_false (eq_false (by simpa using hi)),
          dite_eq_right_of_eq_false (eq_false (by simp; omega))]
        simp

/-- After `k + 1` steps the word is the starting word plus the reversed edge bits. -/
theorem wrappedDeBruijnWalk_fst {k m : ℕ} (v : WrappedDeBruijnVertex k m)
    (bits : Fin (k + 1) → ZMod 2) :
    (wrappedDeBruijnWalk v bits).1 = v.1 + fun j => bits j.rev := by
  funext j
  rw [wrappedDeBruijnWalk_fst_apply le_rfl, dite_eq_left_of_eq_true (eq_true j.isLt), Pi.add_apply]
  congr 1 <;> congr 1 <;> simp [Fin.ext_iff, Fin.val_rev]
/-- The de Bruijn routing property: between two vertices `k + 1` layers apart there is exactly
one walk of length `k + 1`. -/
theorem existsUnique_wrappedDeBruijnWalk {k m : ℕ} (v u : WrappedDeBruijnVertex k m)
    (hu : (u.2 : ℕ) = (v.2 + (k + 1)) % (m + 1)) :
    ∃! bits : Fin (k + 1) → ZMod 2, wrappedDeBruijnWalk v bits = u := by
  refine ⟨fun i => u.1 i.rev - v.1 i.rev, ?_, fun bits hbits => ?_⟩
  · refine Prod.ext ?_ ?_
    · rw [wrappedDeBruijnWalk_fst]
      funext j
      simp
    · rw [Fin.ext_iff, val_wrappedDeBruijnWalk_snd, hu]
  · funext i
    have h := congrFun (congrArg Prod.fst hbits) i.rev
    rw [wrappedDeBruijnWalk_fst, Pi.add_apply, Fin.rev_rev] at h
    rw [← h]
    ring
end Cslib.PCP
