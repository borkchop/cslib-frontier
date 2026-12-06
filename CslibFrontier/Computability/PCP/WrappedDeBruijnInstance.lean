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
end Cslib.PCP
