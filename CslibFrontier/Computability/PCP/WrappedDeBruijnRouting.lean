/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.WrappedDeBruijnColoring

/-!
# Routes and wires on the wrapped de Bruijn graph

A route follows a switch setting through the wrapped de Bruijn graph: at every vertex the bit `dir
v` picks the successor. Routes and wires form the wiring layer of the reduction from circuit
satisfiability to de Bruijn coloring ([BenSassonSudan2008], §5.2, Definition 5.7 and Theorem 5.8;
[PolishchukSpielman1994]).

The existence of a routing for every permutation, the gate constraints, the drawing of a circuit
as a coloring instance, the size bounds and an executable callback remain open under #8457.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnRoute`: the route that follows a switch setting for `t` steps.
* `Cslib.PCP.wrappedDeBruijnRouteBits`: the edge bits read by a route.

## Main results

* `Cslib.PCP.wrappedDeBruijnWalk_routeBits`: a route is the walk along its own edge bits.
* `Cslib.PCP.val_wrappedDeBruijnRoute_snd`: a route of length `t` advances the layer by `t`,
  cyclically.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §5.2.
* [A. Polishchuk and D. A. Spielman, *Nearly-linear size holographic proofs*]
  [PolishchukSpielman1994].
-/

public section

namespace Cslib.PCP

/-- The route from `v` that follows the switch setting `dir` at every vertex for `t` steps. -/
@[expose]
def wrappedDeBruijnRoute {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) : ℕ → WrappedDeBruijnVertex k m
  | 0 => v
  | t + 1 => wrappedDeBruijnSuccessor (dir (wrappedDeBruijnRoute dir v t))
      (wrappedDeBruijnRoute dir v t)

/-- The edge bits read by the first `t` steps of a route. -/
@[expose]
def wrappedDeBruijnRouteBits {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) : Fin t → ZMod 2 :=
  fun s => dir (wrappedDeBruijnRoute dir v s)

/-- A route is the walk along its own edge bits. -/
theorem wrappedDeBruijnWalk_routeBits {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) :
    wrappedDeBruijnWalk v (wrappedDeBruijnRouteBits dir v t) = wrappedDeBruijnRoute dir v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hinit : Fin.init (wrappedDeBruijnRouteBits dir v (t + 1)) =
        wrappedDeBruijnRouteBits dir v t := rfl
    rw [wrappedDeBruijnWalk, hinit, ih]
    rfl

/-- A route of length `t` advances the layer by `t`, cyclically. -/
theorem val_wrappedDeBruijnRoute_snd {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) :
    ((wrappedDeBruijnRoute dir v t).2 : ℕ) = (v.2 + t) % (m + 1) := by
  rw [← wrappedDeBruijnWalk_routeBits, val_wrappedDeBruijnWalk_snd]

end Cslib.PCP
