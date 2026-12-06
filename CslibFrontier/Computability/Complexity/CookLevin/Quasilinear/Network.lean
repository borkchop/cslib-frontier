/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Gate
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Layered

/-!
# Sorting networks as descriptors

A `NetSpec` describes one sorting network of the quasilinear Cook–Levin formula, independently of
which tape it serves: its array has `2 ^ bits` rows of `width` payload bits, the row payloads before
the first layer are the variables `row w b`, the outputs of layer `ℓ` are the variables `arr ℓ w b`
and its flags are `flag ℓ w`. A payload is read as a key of `keyW` bits, a position of `posW` bits
from offset `posOff`, a two-bit symbol read at offset `rd` and a two-bit symbol left at offset
`lf`.

The switches follow `schedule bits`. The `sorted` gadget checks two adjacent output rows: their
keys increase, and if their positions agree, the later row reads what the earlier row left. On the
first output row it checks that the symbol read is blank.

This file only defines the gates. The work tapes of `Layout` are one instance (`Layout.net`); the
input pseudo-tape will be another.

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.NetSpec`: the descriptor.
* `NetSpec.switchGate`: the multiplexer of one payload bit of one switch.
* `NetSpec.sortedDefs`, `NetSpec.sortedCons`: the gadget and assertions of one sorted row.
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.BitonicSort

/-- A sorting network over formula variables. -/
structure NetSpec where
  /-- The array has `2 ^ bits` rows. -/
  bits : ℕ
  /-- The number of payload bits of a row. -/
  width : ℕ
  /-- The number of key bits, the low bits of a payload. -/
  keyW : ℕ
  /-- The offset of the position in a payload. -/
  posOff : ℕ
  /-- The width of the position. -/
  posW : ℕ
  /-- The offset of the two-bit symbol read. -/
  rd : ℕ
  /-- The offset of the two-bit symbol left. -/
  lf : ℕ
  /-- The variable holding bit `b` of row `w` before the first layer. -/
  row : ℕ → ℕ → ℕ
  /-- The variable holding bit `b` of row `w` after layer `ℓ + 1`. -/
  arr : ℕ → ℕ → ℕ → ℕ
  /-- The flag of layer `ℓ` at the lower row `w` of a pair. -/
  flag : ℕ → ℕ → ℕ

namespace NetSpec

variable (ν : NetSpec)

/-- The number of rows. -/
def N : ℕ := 2 ^ ν.bits

/-- The number of layers. -/
def L : ℕ := (schedule ν.bits).length

/-- The exponent of layer `ℓ`. -/
def expo (ℓ : ℕ) : ℕ := ((schedule ν.bits).getD ℓ (0, 0)).2

/-- The variable holding bit `b` of row `w` after `ℓ` layers. -/
def arrAt (ℓ w b : ℕ) : ℕ := if ℓ = 0 then ν.row w b else ν.arr (ℓ - 1) w b

/-- The multiplexer of bit `b` of row `w` in layer `ℓ`: the flag of the pair selects the partner
row or the row itself. -/
def switchGate (ℓ w b : ℕ) : Gate :=
  ⟨.mux, ν.arrAt (ℓ + 1) w b, ν.arrAt ℓ (partner (ν.expo ℓ) w) b, ν.arrAt ℓ w b,
    ν.flag ℓ (low (ν.expo ℓ) w)⟩

/-- The pairs of the keys of output rows `u - 1` and `u`. -/
def keyPairs (u : ℕ) : List (ℕ × ℕ) :=
  (List.range ν.keyW).map fun b => (ν.arrAt ν.L (u - 1) b, ν.arrAt ν.L u b)

/-- The pairs of the positions of output rows `u - 1` and `u`. -/
def samePairs (u : ℕ) : List (ℕ × ℕ) :=
  (List.range ν.posW).map fun i =>
    (ν.arrAt ν.L (u - 1) (ν.posOff + i), ν.arrAt ν.L u (ν.posOff + i))

/-- The gates defining the fresh variables of the check of output row `u`, from the base `β`. -/
def sortedDefs (β ff tt u : ℕ) : List Gate :=
  if u = 0 then
    [⟨.not, β, ν.arrAt ν.L 0 ν.rd, 0, 0⟩, ⟨.not, β + 1, ν.arrAt ν.L 0 (ν.rd + 1), 0, 0⟩]
  else
    ltGadget β ff (ν.keyPairs u) ++ eqGadget (β + 5 * ν.keyW) tt (ν.samePairs u) ++
      [⟨.xnor, β + 5 * ν.keyW + 2 * ν.posW, ν.arrAt ν.L u ν.rd, ν.arrAt ν.L (u - 1) ν.lf, 0⟩,
        ⟨.xnor, β + 5 * ν.keyW + 2 * ν.posW + 1, ν.arrAt ν.L u (ν.rd + 1),
          ν.arrAt ν.L (u - 1) (ν.lf + 1), 0⟩]

/-- The assertions of the check of output row `u`, from the base `β`. -/
def sortedCons (β ff tt u : ℕ) : List Gate :=
  if u = 0 then [⟨.assert, 0, β, 0, 0⟩, ⟨.assert, 0, β + 1, 0, 0⟩]
  else
    [⟨.assert, 0, ltOut β ff ν.keyW, 0, 0⟩,
      ⟨.imp, 0, eqOut (β + 5 * ν.keyW) tt ν.posW, β + 5 * ν.keyW + 2 * ν.posW, 0⟩,
      ⟨.imp, 0, eqOut (β + 5 * ν.keyW) tt ν.posW, β + 5 * ν.keyW + 2 * ν.posW + 1, 0⟩,
      ⟨.imp, 0, ν.arrAt ν.L u ν.rd, eqOut (β + 5 * ν.keyW) tt ν.posW, 0⟩,
      ⟨.imp, 0, ν.arrAt ν.L u (ν.rd + 1), eqOut (β + 5 * ν.keyW) tt ν.posW, 0⟩]

end NetSpec

end Cslib.Complexity.CookLevin.Quasilinear
