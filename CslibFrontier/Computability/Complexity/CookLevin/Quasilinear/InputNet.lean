/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels, Daniel M. Borkhus
-/

module

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.NetworkCarry

/-!
# The input pseudo-tape as a sorting network

The input is checked like a read-only work tape. The network `NetSpec.inputSpec sb pw` has
`2 ^ sb` rows. A row is a slot of `sb` bits, a position of `pw` bits, a symbol read and a symbol
left; its key is `slot + 2 ^ sb * position`. The rows are (`NetSpec.inRow`):

* the *input records* `z < n + 2`: slot `0`, position `z`, reading blank and leaving `sym z`,
  the symbol of the input at `z`;
* the *step records* `t < T`, at row `n + 2 + t`: slot `t + 1`, position `pos t` (the input-head
  position at step `t`), reading and leaving `rdv t` (the symbol it claims to read);
* *padding* rows after them: their row index as slot, position `n + 2`, reading and leaving blank.

If the rows, in some order, pass the sorted check everywhere, then every step reads the input
symbol under its head (`NetSpec.inRow_sound`). The input record at a position has the least key
there, so it comes first among the rows at that position, and `NetSpec.carry` carries `sym z`
along the step records at `z`.

The statement is about row values. Placing the rows and arrays in formula variables is a separate
step.

## Main definitions

* `NetSpec.encRow`: the bits of a row.
* `NetSpec.inputSpec`: the shape of the input network.
* `NetSpec.inRow`: the rows of the input network.

## Main statements

* `NetSpec.inRow_sound`.
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.Quasilinear

namespace NetSpec

/-- The bits of a row with slot `s`, position `p`, symbol read `r` and symbol left `l`. -/
def encRow (sb pw s p : ℕ) (r l : Bool × Bool) (b : ℕ) : Bool :=
  if b < sb then s.testBit b
  else if b < sb + pw then p.testBit (b - sb)
  else if b = sb + pw then r.1
  else if b = sb + pw + 1 then r.2
  else if b = sb + pw + 2 then l.1
  else if b = sb + pw + 3 then l.2
  else false

/-- The shape of the input network: `2 ^ sb` rows, slots of `sb` bits, positions of `pw` bits. -/
def inputSpec (sb pw : ℕ) (row : ℕ → ℕ → ℕ) (arr : ℕ → ℕ → ℕ → ℕ) (flag : ℕ → ℕ → ℕ) :
    NetSpec where
  bits := sb
  width := sb + pw + 4
  keyW := sb + pw
  posOff := sb
  posW := pw
  rd := sb + pw
  lf := sb + pw + 2
  row := row
  arr := arr
  flag := flag

section Rows

variable (n T : ℕ) (pos : ℕ → ℕ) (rdv sym : ℕ → Bool × Bool)

/-- The slot of row `w`. -/
def inSlot (w : ℕ) : ℕ := if w < n + 2 then 0 else w - (n + 2) + 1

/-- The position of row `w`. -/
def inPos (w : ℕ) : ℕ :=
  if w < n + 2 then w else if w - (n + 2) < T then pos (w - (n + 2)) else n + 2

/-- The symbol read by row `w`. -/
def inRd (w : ℕ) : Bool × Bool :=
  if w < n + 2 then (false, false) else if w - (n + 2) < T then rdv (w - (n + 2))
  else (false, false)

/-- The symbol left by row `w`. -/
def inLf (w : ℕ) : Bool × Bool :=
  if w < n + 2 then sym w else if w - (n + 2) < T then rdv (w - (n + 2)) else (false, false)

/-- The rows of the input network. -/
def inRow (sb pw w : ℕ) : ℕ → Bool :=
  encRow sb pw (inSlot n w) (inPos n T pos w) (inRd n T rdv w) (inLf n T rdv sym w)

end Rows

section EncRow

variable {sb pw s p : ℕ} {r l : Bool × Bool}

theorem encRow_slot {b : ℕ} (hb : b < sb) : encRow sb pw s p r l b = s.testBit b := by
  simp [encRow, hb]

theorem encRow_pos {i : ℕ} (hi : i < pw) : encRow sb pw s p r l (sb + i) = p.testBit i := by
  unfold encRow
  split_ifs <;> first | omega | (congr 1; omega)

theorem encRow_rd0 : encRow sb pw s p r l (sb + pw) = r.1 := by
  unfold encRow
  split_ifs <;> first | rfl | omega

theorem encRow_rd1 : encRow sb pw s p r l (sb + pw + 1) = r.2 := by
  unfold encRow
  split_ifs <;> first | rfl | omega

theorem encRow_lf0 : encRow sb pw s p r l (sb + pw + 2) = l.1 := by
  unfold encRow
  split_ifs <;> first | rfl | omega

theorem encRow_lf1 : encRow sb pw s p r l (sb + pw + 2 + 1) = l.2 := by
  unfold encRow
  split_ifs <;> first | rfl | omega

theorem bitsVal_encRow_key (hs : s < 2 ^ sb) (hp : p < 2 ^ pw) :
    bitsVal (encRow sb pw s p r l) (sb + pw) = s + 2 ^ sb * p := by
  rw [bitsVal_add]
  congr 1
  · rw [bitsVal_congr fun b hb => encRow_slot hb, bitsVal_testBit _ _ hs]
  · congr 1
    rw [bitsVal_congr fun b hb => encRow_pos hb, bitsVal_testBit _ _ hp]

theorem bitsVal_encRow_pos (hp : p < 2 ^ pw) :
    bitsVal (fun i => encRow sb pw s p r l (sb + i)) pw = p := by
  rw [bitsVal_congr fun b hb => encRow_pos hb, bitsVal_testBit _ _ hp]

end EncRow

/-- A number between two keys of one position block is in that block. -/
theorem div_eq_of_between {M s₁ s₂ s₃ p q : ℕ} (h₁ : s₁ < M) (h₂ : s₂ < M) (h₃ : s₃ < M)
    (hlo : s₁ + M * p ≤ s₃ + M * q) (hhi : s₃ + M * q < s₂ + M * p) : q = p := by
  have hM : 0 < M := by omega
  have e : ∀ s r, s < M → (s + M * r) / M = r := fun s r hs => by
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hs, zero_add]
  have h1 := Nat.div_le_div_right (c := M) hlo
  have h2 := Nat.div_le_div_right (c := M) hhi.le
  rw [e _ _ h₁, e _ _ h₃] at h1
  rw [e _ _ h₃, e _ _ h₂] at h2
  omega

section Sound

variable {n T sb pw : ℕ} {pos : ℕ → ℕ} {rdv sym : ℕ → Bool × Bool}
  {row : ℕ → ℕ → ℕ} {arr : ℕ → ℕ → ℕ → ℕ} {flag : ℕ → ℕ → ℕ}

theorem inSlot_lt {w : ℕ} (hn : n + 2 ≤ 2 ^ sb) (hw : w < 2 ^ sb) : inSlot n w < 2 ^ sb := by
  unfold inSlot
  split_ifs <;> omega

theorem inPos_lt (hpw : n + 2 < 2 ^ pw) (hpos : ∀ t < T, pos t < n + 2) (w : ℕ) :
    inPos n T pos w < 2 ^ pw := by
  unfold inPos
  split_ifs with h1 h2
  · omega
  · have := hpos _ h2
    omega
  · omega

/-- The input rows in the order `π`. -/
def inRows (n T : ℕ) (pos : ℕ → ℕ) (rdv sym : ℕ → Bool × Bool) (sb pw : ℕ)
    (π : Equiv.Perm (Fin (2 ^ sb))) : ℕ → ℕ → Bool :=
  fun u b => if h : u < 2 ^ sb then inRow n T pos rdv sym sb pw (π ⟨u, h⟩) b else false

variable (hn : n + 2 ≤ 2 ^ sb) (hpw : n + 2 < 2 ^ pw) (hpos : ∀ t < T, pos t < n + 2)
  (π : Equiv.Perm (Fin (2 ^ sb)))
include hn hpw hpos

theorem key_inRows {u : ℕ} (hu : u < 2 ^ sb) :
    bitsVal (inRows n T pos rdv sym sb pw π u) (sb + pw) =
      inSlot n (π ⟨u, hu⟩) + 2 ^ sb * inPos n T pos (π ⟨u, hu⟩) := by
  rw [← bitsVal_encRow_key (r := inRd n T rdv (π ⟨u, hu⟩)) (l := inLf n T rdv sym (π ⟨u, hu⟩))
    (inSlot_lt hn (π _).isLt) (inPos_lt hpw hpos _)]
  exact bitsVal_congr fun b _ => by simp only [inRows, hu, ↓reduceDIte, inRow]

omit hn in
theorem posOf_inRows {r a f} {u : ℕ} (hu : u < 2 ^ sb) :
    (inputSpec sb pw r a f).posOf (inRows n T pos rdv sym sb pw π) u =
      inPos n T pos (π ⟨u, hu⟩) := by
  change bitsVal (fun i => inRows n T pos rdv sym sb pw π u (sb + i)) pw = _
  simp only [inRows, hu, ↓reduceDIte, inRow]
  exact bitsVal_encRow_pos (inPos_lt hpw hpos _)

omit hn hpw hpos in
theorem rdOf_inRows {r a f} {u : ℕ} (hu : u < 2 ^ sb) :
    (inputSpec sb pw r a f).rdOf (inRows n T pos rdv sym sb pw π) u = inRd n T rdv (π ⟨u, hu⟩) := by
  simp only [rdOf, inputSpec, inRows, hu, ↓reduceDIte, inRow, encRow_rd0, encRow_rd1]

omit hn hpw hpos in
theorem lfOf_inRows {r a f} {u : ℕ} (hu : u < 2 ^ sb) :
    (inputSpec sb pw r a f).lfOf (inRows n T pos rdv sym sb pw π) u =
      inLf n T rdv sym (π ⟨u, hu⟩) := by
  simp only [lfOf, inputSpec, inRows, hu, ↓reduceDIte, inRow, encRow_lf0, encRow_lf1]

/-- The cell values of the input pseudo-tape: the input symbols, and blank past the input. -/
def inVal (n : ℕ) (sym : ℕ → Bool × Bool) (p : ℕ) : Bool × Bool :=
  if p < n + 2 then sym p else (false, false)

variable {r : ℕ → ℕ → ℕ} {a : ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℕ → ℕ}

/-- The keys of the input rows increase along the order `π`. -/
def KeyInc (n T : ℕ) (pos : ℕ → ℕ) (rdv sym : ℕ → Bool × Bool) (sb pw : ℕ)
    (π : Equiv.Perm (Fin (2 ^ sb))) : Prop :=
  ∀ w, 0 < w → w < 2 ^ sb → bitsVal (inRows n T pos rdv sym sb pw π (w - 1)) (sb + pw) <
    bitsVal (inRows n T pos rdv sym sb pw π w) (sb + pw)

omit hn hpw hpos in
/-- Along rows with increasing keys, a later row has a larger key. -/
theorem key_lt_key (hk : KeyInc n T pos rdv sym sb pw π) {u v : ℕ} (huv : u < v)
    (hv : v < 2 ^ sb) :
    bitsVal (inRows n T pos rdv sym sb pw π u) (sb + pw) <
      bitsVal (inRows n T pos rdv sym sb pw π v) (sb + pw) := by
  induction v, huv using Nat.le_induction with
  | base => simpa using hk (u + 1) (by omega) hv
  | succ v hle ih => exact (ih (by omega)).trans (by simpa using hk (v + 1) (by omega) hv)

/-- **A step record at a position on the input follows a row at the same position**: the input
record there has a smaller key, so it, or a row between, comes just before. -/
theorem prev_of_step (hk : KeyInc n T pos rdv sym sb pw π) {u : ℕ} (hu : u < 2 ^ sb)
    (hns : ¬ (π ⟨u, hu⟩ : ℕ) < n + 2) (hp : inPos n T pos (π ⟨u, hu⟩) < n + 2) :
    0 < u ∧ (inputSpec sb pw r a f).posOf (inRows n T pos rdv sym sb pw π) (u - 1) =
      (inputSpec sb pw r a f).posOf (inRows n T pos rdv sym sb pw π) u := by
  set w : ℕ := ((π ⟨u, hu⟩ : Fin (2 ^ sb)) : ℕ) with hw
  set p := inPos n T pos w with hpdef
  have hpN : p < 2 ^ sb := by omega
  set u' : ℕ := ((π.symm ⟨p, hpN⟩ : Fin (2 ^ sb)) : ℕ) with hu'def
  have hu' : u' < 2 ^ sb := (π.symm _).isLt
  have hπu' : π ⟨u', hu'⟩ = ⟨p, hpN⟩ := by simp [hu'def]
  have hKu' := key_inRows hn hpw hpos π (rdv := rdv) (sym := sym) hu'
  rw [hπu'] at hKu'
  simp only [inSlot, inPos, hp, ↓reduceIte] at hKu'
  have hKu := key_inRows hn hpw hpos π (rdv := rdv) (sym := sym) hu
  rw [← hw, ← hpdef] at hKu
  have hslot : inSlot n w < 2 ^ sb := inSlot_lt hn (π _).isLt
  have hlt : u' < u := by
    rcases Nat.lt_trichotomy u' u with h | h | h
    · exact h
    · have : (⟨p, hpN⟩ : Fin (2 ^ sb)) = π ⟨u, hu⟩ := by rw [← hπu']; congr
      have := congrArg Fin.val this
      simp only at this
      omega
    · have := key_lt_key π hk h hu'
      rw [hKu, hKu'] at this
      omega
  have hK1 : bitsVal (inRows n T pos rdv sym sb pw π u') (sb + pw) ≤
      bitsVal (inRows n T pos rdv sym sb pw π (u - 1)) (sb + pw) := by
    rcases Nat.lt_or_ge u' (u - 1) with h | h
    · exact (key_lt_key π hk h (by omega)).le
    · rw [show u' = u - 1 by omega]
  have hK2 := key_lt_key π hk (u := u - 1) (v := u) (by omega) hu
  have hK3 := key_inRows hn hpw hpos π (rdv := rdv) (sym := sym) (u := u - 1) (by omega)
  rw [hKu', hK3] at hK1
  rw [hK3, hKu] at hK2
  have := div_eq_of_between (Nat.two_pow_pos sb) hslot (inSlot_lt hn (π _).isLt) hK1 hK2
  refine ⟨by omega, ?_⟩
  rw [posOf_inRows hpw hpos π (by omega), posOf_inRows hpw hpos π hu, this]

section Sorted

variable (hs : ∀ u < 2 ^ sb, (inputSpec sb pw r a f).SortedAt (inRows n T pos rdv sym sb pw π) u)
include hs

omit hn hpw hpos in
/-- Sorted rows have increasing keys. -/
theorem keyInc_of_sorted : KeyInc n T pos rdv sym sb pw π := fun w h0 hw => by
  have := hs w hw
  unfold SortedAt at this
  rw [ite_eq_right (by omega)] at this
  exact this.1

/-- The first row at a position below `n + 2` is the input record there. -/
theorem inVal_first {u : ℕ} (hu : u < 2 ^ sb)
    (hfst : u = 0 ∨ (inputSpec sb pw r a f).posOf (inRows n T pos rdv sym sb pw π) (u - 1) ≠
      (inputSpec sb pw r a f).posOf (inRows n T pos rdv sym sb pw π) u)
    (hns : ¬ (π ⟨u, hu⟩ : ℕ) < n + 2) :
    inVal n sym ((inputSpec sb pw r a f).posOf (inRows n T pos rdv sym sb pw π) u) =
      (false, false) := by
  have hpos' := posOf_inRows hpw hpos π (r := r) (a := a) (f := f) (rdv := rdv) (sym := sym) hu
  unfold inVal
  split_ifs with hp
  swap; · rfl
  rw [hpos'] at hp
  obtain ⟨h0, he⟩ := prev_of_step hn hpw hpos π (r := r) (a := a) (f := f)
    (keyInc_of_sorted π hs) hu hns hp
  rcases hfst with h | h
  · omega
  · exact absurd he h

/-- **Soundness of the input pseudo-tape.** If the input rows, in the order `π`, pass the sorted
check everywhere, then every step reads the input symbol under its head. -/
theorem inRow_sound (hT : n + 2 + T ≤ 2 ^ sb) : ∀ t < T, rdv t = sym (pos t) := by
  have hc := (inputSpec sb pw r a f).carry (ρ := inRows n T pos rdv sym sb pw π)
    (fun u => ∃ h : u < 2 ^ sb, (π ⟨u, h⟩ : ℕ) < n + 2) (inVal n sym) hs
    (fun u hu ⟨_, hlt⟩ => by
      rw [lfOf_inRows π hu, posOf_inRows hpw hpos π hu]
      simp [inLf, inPos, inVal, hlt])
    (fun u hu hns => by
      have h : ¬ (π ⟨u, hu⟩ : ℕ) < n + 2 := fun h => hns ⟨hu, h⟩
      rw [lfOf_inRows π hu, rdOf_inRows π hu]
      simp only [inLf, inRd, h, ↓reduceIte])
    (fun u hu hfst hns => inVal_first hn hpw hpos π hs hu hfst fun h => hns ⟨hu, h⟩)
  intro t ht
  have hw : n + 2 + t < 2 ^ sb := by omega
  set u : ℕ := ((π.symm ⟨n + 2 + t, hw⟩ : Fin (2 ^ sb)) : ℕ) with hudef
  have hu : u < 2 ^ sb := (π.symm _).isLt
  have hπu : π ⟨u, hu⟩ = ⟨n + 2 + t, hw⟩ := by simp [hudef]
  have := (hc u hu).2 fun ⟨_, h⟩ => by rw [hπu] at h; simp only at h; omega
  rw [rdOf_inRows π hu, posOf_inRows hpw hpos π hu, hπu] at this
  have hpt := hpos t ht
  have h1 : ¬ n + 2 + t < n + 2 := by omega
  simpa [inRd, inPos, inVal, ht, hpt, h1] using this

end Sorted

end Sound

end NetSpec

end Cslib.Complexity.CookLevin.Quasilinear
