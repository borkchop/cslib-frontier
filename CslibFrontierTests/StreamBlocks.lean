/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamBlocks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Tests for `ComputableInO.streamBlocks`: a client whose block for window `w` at offset `i` is
`[i, w]`, with stride `B p = p`, and its value on a concrete input. -/

namespace CslibFrontierTests.StreamBlocks

open Cslib Turing.MultiTapeTM

/-- Each window contributes its block offset and itself, with stride `p`. -/
theorem computableInO_offsets : ∃ D, ComputableInO
    (fun q : (ℕ × ℕ) × List ℕ =>
      q.2.zipIdx.flatMap fun wr => [q.1.2 + wr.2 * q.1.1, wr.1])
    (encProd (encProd encNat encNat) (encList encNat)) (encList encNat)
    (fun q => (encProd (encProd encNat encNat) (encList encNat) q).length + (q.2.length + 1) *
      ((encNat q.1.1).length + Nat.size (q.1.2 + q.2.length * q.1.1) +
        listMax (fun w => (encNat w).length) q.2 + 1) ^ D)
    (fun q => (encProd (encProd encNat encNat) (encList encNat) q).length + (q.2.length + 1) *
      ((encNat q.1.1).length + Nat.size (q.1.2 + q.2.length * q.1.1) +
        listMax (fun w => (encNat w).length) q.2 + 1) ^ D) :=
  ComputableInO.streamBlocks (B := id) (c := fun s : (ℕ × ℕ) × ℕ => [s.1.2, s.2])
    (by fun_prop) (by fun_prop)

/-- Stride `10` from offset `3` over the windows `[7, 8, 9]`. -/
example : (fun q : (ℕ × ℕ) × List ℕ =>
    q.2.zipIdx.flatMap fun wr => [q.1.2 + wr.2 * q.1.1, wr.1]) ((10, 3), [7, 8, 9]) =
    [3, 7, 13, 8, 23, 9] := by decide

/-- The longest encoded window of `[1, 6, 2]` is that of `6`, three bits. -/
example : listMax (fun w => (encNat w).length) [1, 6, 2] = 3 := by decide

/-- info: 'Turing.MultiTapeTM.ComputableInO.streamBlocks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputableInO.streamBlocks

/-- info: 'CslibFrontierTests.StreamBlocks.computableInO_offsets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms computableInO_offsets

end CslibFrontierTests.StreamBlocks
