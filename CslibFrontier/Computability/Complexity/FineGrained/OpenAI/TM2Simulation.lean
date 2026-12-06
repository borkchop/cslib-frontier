/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: local-only (depends on the verbatim OpenAI statement)

public import CslibFrontier.Computability.Complexity.FineGrained.OpenAI.Defs
public import Mathlib.Computability.TuringMachine.Computable
public import CslibFrontier.Computability.Machines.Turing.TM2.PolyTime
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates

/-!
# Simulating OpenAI's multitape machines on Mathlib stack machines

OpenAI's `OAI.DepthThreeLowerBound.FiniteMultiTapeMachine` (a finite multitape machine with a
bidirectional tape per tape index, reading and writing all heads in one step) is simulated by a
Mathlib `Turing.FinTM2` with linear overhead (`Turing.OpenAIMultiTape.simulate`). Each tape is
kept as two stacks, the cells left of the head and the head-and-right part; one source step is a
fixed number of rounds over the tapes, so `t` source steps on an input of `n` bits take
`(2 |K| + 4) (t + n + 1)` stack-machine steps, where `|K|` is the number of tapes of the source
machine. Bounds are stated in the number of input bits; the variable count of a CNF never appears
here (see `computableInTimeAndSpace_of_multiTapeHaltsIn` for how a budget in `v` reduces to one in
`|enc a|`).

Every stack alphabet of the simulator is `Bool` or the source alphabet, hence finite, so the
general-clock bridge `Turing.TM2.computableInTimeAndSpace_of_outputsInTime` applies to it.

## Main results

* `Turing.OpenAIMultiTape.tm`: the simulating stack machine.
* `Turing.OpenAIMultiTape.simulate`: a source run halting within `t` steps with answer `b` is a
  stack-machine run outputting `[b]` within `(2 |K| + 4) (t + n + 1)` steps.
* `Turing.OpenAIMultiTape.exists_tm2`: the same as an existence statement, with the stack machine,
  its finite alphabets, the symbol maps and the constant `c = 2 |K| + 4`.
* `Turing.OpenAIMultiTape.computableInTimeAndSpace_of_multiTapeHaltsIn`: an OpenAI machine deciding
  a Boolean function within `T a` steps gives a CSLib computation within time and space
  polynomial in `T a + |enc a|`, through
  `Turing.TM2.computableInTimeAndSpace_bool_of_outputsInTime`.
* `Turing.OpenAIMultiTape.computableInTimeO_of_multiTapeHaltsIn`: the same as a
  `ComputableInTimeO` bound `(T a + |enc a| + 1) ^ k`.

## Implementation notes

Ported from
[`WeakETHBridge/Sim.lean`](https://github.com/borkchop/weak-eth-bridge-palomar/blob/567d7c599437e538363c1f6de807ca038f203d83/WeakETHBridge/Sim.lean)
at borkchop/weak-eth-bridge-palomar revision `567d7c59` (namespace `WeakETHBridge.Sim`), itself
ported from borkchop/weak-eth-bridge@676307b. The source module imported the vendored
polynomial-time toolkit of that repository, but this simulation uses only the OpenAI definitions and
Mathlib.
-/

@[expose] public section

/-! # Stage B: simulating an OpenAI multitape machine on a Mathlib `FinTM2`. -/

namespace Turing.OpenAIMultiTape

open OAI.DepthThreeLowerBound Turing

variable (M : FiniteMultiTapeMachine)

/-- Stack indices: `inl 0` input (Bool), `inl 1` output (Bool),
`inr (false, k)` left part of tape `k`, `inr (true, k)` head-and-right part of tape `k`. -/
abbrev Stk := Fin 2 ⊕ (Bool × M.K)

/-- Stack alphabets. -/
@[reducible] def SΓ : Stk M → Type
  | .inl _ => Bool
  | .inr _ => M.Γ

instance (s : Stk M) : Fintype (SΓ M s) := by cases s <;> unfold SΓ <;> infer_instance
instance (p : Bool × M.K) : Inhabited (SΓ M (.inr p)) := inferInstanceAs (Inhabited M.Γ)

theorem default_eq (p : Bool × M.K) : (default : SΓ M (.inr p)) = (default : M.Γ) := rfl

/-- The input stack (bits of the input word). -/
abbrev inp : Stk M := .inl 0
/-- The output stack (the answer bit). -/
abbrev out : Stk M := .inl 1
/-- The stack holding the cells of tape `k` left of the head, nearest first. -/
abbrev lft (k : M.K) : Stk M := .inr (false, k)
/-- The stack holding the head cell and the cells right of it on tape `k`. -/
abbrev rgt (k : M.K) : Stk M := .inr (true, k)

/-- Program labels: `0` copy pass 1, `1` copy pass 2, `2` simulate, `3` clean up. -/
abbrev Lbl := Fin 4

/-- Internal state: simulated state, head buffer, scratch symbol, scratch bit,
emptiness flags, answer bit. -/
abbrev Var := M.Q × (M.K → M.Γ) × Option M.Γ × Option Bool × (Stk M → Bool) × Bool

/-- The initial local state: the source initial state, blank buffers, no pending reads and
cleared flags. -/
def var0 : Var M := (M.initialState, fun _ => default, none, none, fun _ => false, false)

/-- Statements of the simulating stack machine. -/
abbrev Stm := TM2.Stmt (SΓ M) Lbl (Var M)

open TM2.Stmt

variable {M}

/-- The head buffer of the local state. -/
abbrev buf (v : Var M) : M.K → M.Γ := v.2.1
/-- The scratch symbol of the local state. -/
abbrev got (v : Var M) : Option M.Γ := v.2.2.1
/-- The scratch bit of the local state. -/
abbrev gotB (v : Var M) : Option Bool := v.2.2.2.1
/-- The emptiness flags of the local state. -/
abbrev flags (v : Var M) : Stk M → Bool := v.2.2.2.2.1
/-- The answer bit of the local state. -/
abbrev ans (v : Var M) : Bool := v.2.2.2.2.2
/-- The components of the local state after the head buffer: scratch symbol, scratch bit, flags
and answer. -/
abbrev afterBuf (v : Var M) : Option M.Γ × Option Bool × (Stk M → Bool) × Bool := v.2.2
/-- The written symbols of a source transition result. -/
abbrev writes (o : M.Q × (M.K → M.Γ) × (M.K → HeadMove)) : M.K → M.Γ := o.2.1
/-- The head moves of a source transition result. -/
abbrev moves (o : M.Q × (M.K → M.Γ) × (M.K → HeadMove)) : M.K → HeadMove := o.2.2

attribute [local simp] buf got gotB flags ans afterBuf writes moves

/-- The result of one simulated multitape step, read from the internal state. -/
def act (v : Var M) := M.code v.1 (buf v)

/-- Record the symbol just read from a tape stack. -/
def setGot (v : Var M) (o : Option M.Γ) : Var M := (v.1, buf v, o, gotB v, flags v, ans v)
/-- Record the bit just read from a Boolean stack. -/
def setGotB (v : Var M) (o : Option Bool) : Var M := (v.1, buf v, got v, o, flags v, ans v)
/-- Store the symbol under head `k` in the read buffer. -/
def setBuf (v : Var M) (k : M.K) (g : M.Γ) : Var M :=
  (v.1, Function.update (buf v) k g, got v, gotB v, flags v, ans v)
/-- Set the emptiness flag of stack `s`. -/
def setFlag (v : Var M) (s : Stk M) (b : Bool) : Var M :=
  (v.1, buf v, got v, gotB v, Function.update (flags v) s b, ans v)
/-- Record the answer bit. -/
def setAns (v : Var M) (b : Bool) : Var M := (v.1, buf v, got v, gotB v, flags v, b)
/-- Replace the simulated source state. -/
def setQ (v : Var M) (q : M.Q) : Var M := (q, v.2)

/-- Written symbol and head move for tape `k`, from the pending action. -/
def wr (v : Var M) (k : M.K) : M.Γ := ((act v).map fun o => writes o k).getD default
/-- The move of head `k` in the source transition from the buffered symbols (stay if halted). -/
def mv (v : Var M) (k : M.K) : HeadMove := ((act v).map fun o => moves o k).getD .stay
/-- The next source state from the buffered symbols (unchanged if halted). -/
def nq (v : Var M) : M.Q := ((act v).map fun o => o.1).getD v.1

/-- Whether a head move is to the left. -/
def isLeft : HeadMove → Bool | .left => true | _ => false
/-- Whether a head move is to the right. -/
def isRight : HeadMove → Bool | .right => true | _ => false

/-- Read every head into the buffer. -/
def readAll : List M.K → Stm M → Stm M
  | [], s => s
  | k :: ks, s => peek (rgt M k) (fun v o => setBuf v k ((o : Option M.Γ).getD default)) (readAll
      ks s)

/-- Write and move on tape `k`. -/
def stepTape (k : M.K) (s : Stm M) : Stm M :=
  pop (rgt M k) (fun v _ => v) <|
  branch (fun v => isRight (mv v k))
    (push (lft M k) (fun v => wr v k) s)
    (push (rgt M k) (fun v => wr v k) <|
      branch (fun v => isLeft (mv v k))
        (pop (lft M k) setGot (push (rgt M k) (fun v => (got v).getD default) s))
        s)

/-- Apply the source transition to every tape in the list, one tape after another. -/
def stepAll : List M.K → Stm M → Stm M
  | [], s => s
  | k :: ks, s => stepTape k (stepAll ks s)

/-- Record emptiness of every stack. -/
def flagAll : List (Stk M) → Stm M → Stm M
  | [], s => s
  | t :: ts, s => peek t (fun v o => setFlag v t o.isSome) (flagAll ts s)

/-- Pop from the first nonempty stack and loop; if all are empty, output the answer and halt. -/
def popFirst : List (Stk M) → Stm M
  | [] => push (out M) (fun v => (ans v)) (load (fun _ => var0 M) halt)
  | t :: ts => branch (fun v => (flags v) t) (pop t (fun v _ => v) (goto fun _ => 3)) (popFirst
      ts)

variable (M)

/-- The tape indices of the source machine, as a list. -/
noncomputable def tapes : List M.K := (Finset.univ : Finset M.K).toList
/-- The stack indices of the simulator, as a list. -/
noncomputable def stks : List (Stk M) := (Finset.univ : Finset (Stk M)).toList

/-- The program. -/
noncomputable def prog : Lbl → Stm M
  | 0 => pop (inp M) setGotB <|
      branch (fun v => (gotB v).isSome)
        (push (lft M M.inputTape) (fun v => M.inputSymbol ((gotB v).getD false)) (goto fun _ => 0))
        (goto fun _ => 1)
  | 1 => pop (lft M M.inputTape) setGot <|
      branch (fun v => (got v).isSome)
        (push (rgt M M.inputTape) (fun v => (got v).getD default) (goto fun _ => 1))
        (goto fun _ => 2)
  | 2 => readAll (tapes M) <|
      branch (fun v => (act v).isSome)
        (stepAll (tapes M) (load (fun v => setQ v (nq v)) (goto fun _ => 2)))
        (load (fun v => setAns v (M.accept v.1)) (goto fun _ => 3))
  | 3 => flagAll (stks M) (popFirst (stks M))

/-- The simulating machine. -/
noncomputable def tm : FinTM2 where
  K := Stk M
  k₀ := inp M
  k₁ := out M
  Γ := SΓ M
  Λ := Lbl
  main := 0
  σ := Var M
  initialState := var0 M
  Γk₀Fin := by change Fintype Bool; infer_instance
  m := prog M

/-! ## Semantics of the building blocks -/

section Sem

variable {M}

/-- The contents of all stacks of the simulator. -/
abbrev Stks := ∀ s : Stk M, List (SΓ M s)

/-- The symbol under head `k`, read from stack `rgt k` (blank if empty). -/
def hd (S : Stks (M := M)) (k : M.K) : M.Γ := ((S (rgt M k)).head? : Option M.Γ).getD default

/-- The buffer after reading heads `ks`. -/
def readBuf (S : Stks (M := M)) : List M.K → Var M → Var M
  | [], v => v
  | k :: ks, v => readBuf S ks (setBuf v k (hd S k))

theorem stepAux_readAll (ks : List M.K) (s : Stm M) (v : Var M) (S : Stks (M := M)) :
    TM2.stepAux (readAll ks s) v S = TM2.stepAux s (readBuf S ks v) S := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp only [readAll, TM2.stepAux, readBuf]; exact ih _

theorem readBuf_fst (S : Stks (M := M)) (ks : List M.K) (v : Var M) : (readBuf S ks v).1 = v.1 := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp only [readBuf]; rw [ih]; rfl

theorem readBuf_rest (S : Stks (M := M)) (ks : List M.K) (v : Var M) :
    afterBuf (readBuf S ks v) = afterBuf v := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp only [readBuf]; rw [ih]; rfl

theorem readBuf_buf (S : Stks (M := M)) (ks : List M.K) (v : Var M) (k : M.K) :
    buf (readBuf S ks v) k = if k ∈ ks then hd S k else (buf v) k := by
  induction ks generalizing v with
  | nil => simp [readBuf]
  | cons j ks ih =>
    simp only [readBuf]; rw [ih]
    by_cases hk : k ∈ ks
    · simp [hk]
    · by_cases hj : k = j
      · subst hj; simp [hk, setBuf]
      · simp [hk, hj, setBuf]

/-- New left stack of tape `k` after writing and moving. -/
def newL (v : Var M) (S : Stks (M := M)) (k : M.K) : List M.Γ :=
  match mv v k with
  | .right => wr v k :: (S (lft M k) : List M.Γ)
  | .stay => S (lft M k)
  | .left => (S (lft M k) : List M.Γ).tail

/-- New right (head) stack of tape `k` after writing and moving. -/
def newR (v : Var M) (S : Stks (M := M)) (k : M.K) : List M.Γ :=
  match mv v k with
  | .right => (S (rgt M k) : List M.Γ).tail
  | .stay => wr v k :: (S (rgt M k) : List M.Γ).tail
  | .left => ((S (lft M k)).head? : Option M.Γ).getD default :: wr v k :: (S (rgt M k) : List
      M.Γ).tail

/-- Stacks after the step on tape `k`. -/
def tapeUpd (v : Var M) (k : M.K) (S : Stks (M := M)) : Stks (M := M) :=
  Function.update (Function.update S (lft M k) (newL v S k)) (rgt M k) (newR v S k)

theorem lft_ne_rgt (k j : M.K) : lft M k ≠ rgt M j := by simp

theorem stepAux_stepTape (k : M.K) (s : Stm M) (v : Var M) (S : Stks (M := M)) :
    ∃ v' : Var M, v'.1 = v.1 ∧ (buf v') = (buf v) ∧
      TM2.stepAux (stepTape k s) v S = TM2.stepAux s v' (tapeUpd v k S) := by
  unfold stepTape tapeUpd newL newR
  have hne : rgt M k ≠ lft M k := (lft_ne_rgt k k).symm
  rcases hm : mv v k with _ | _ | _
  · -- left
    refine ⟨setGot v ((S (lft M k)).head?), rfl, rfl, ?_⟩
    simp only [TM2.stepAux, hm, isRight, isLeft, Bool.cond_false, Bool.cond_true,
        Function.update_self,
      Function.update_of_ne hne, Function.update_of_ne hne.symm, setGot]
    congr 1
    funext x
    by_cases h1 : x = rgt M k
    · subst h1; simp [Function.update]
    · by_cases h2 : x = lft M k
      · subst h2; simp [Function.update, h1]
      · simp [Function.update, h1, h2]
  · -- stay
    refine ⟨v, rfl, rfl, ?_⟩
    simp only [TM2.stepAux, hm, isRight, isLeft, Bool.cond_false, Function.update_self,
      Function.update_idem, Function.update_eq_self]
  · -- right
    refine ⟨v, rfl, rfl, ?_⟩
    simp only [TM2.stepAux, hm, isRight, isLeft, Bool.cond_false, Bool.cond_true,
        Function.update_self,
      Function.update_of_ne hne, Function.update_of_ne hne.symm]
    congr 1
    funext x
    by_cases h1 : x = rgt M k
    · subst h1; simp [Function.update]
    · by_cases h2 : x = lft M k
      · subst h2; simp [Function.update, h1]
      · simp [Function.update, h1, h2]

theorem tapeUpd_congr {v w : Var M} (h1 : v.1 = w.1) (h2 : (buf v) = (buf w)) :
    tapeUpd v = tapeUpd w := by
  funext k S
  simp only [tapeUpd, newL, newR, wr, mv, act, h1, h2]

theorem stepAux_stepAll (ks : List M.K) (s : Stm M) (v : Var M) (S : Stks (M := M)) :
    ∃ v' : Var M, v'.1 = v.1 ∧ (buf v') = (buf v) ∧
      TM2.stepAux (stepAll ks s) v S = TM2.stepAux s v' (ks.foldl (fun S k => tapeUpd v k S) S)
          := by
  induction ks generalizing v S with
  | nil => exact ⟨v, rfl, rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨v1, h1, h2, e1⟩ := stepAux_stepTape k (stepAll ks s) v S
    obtain ⟨v2, h3, h4, e2⟩ := ih v1 (tapeUpd v k S)
    refine ⟨v2, h3.trans h1, h4.trans h2, ?_⟩
    simp only [stepAll, List.foldl_cons]
    rw [e1, e2, tapeUpd_congr h1 h2]

theorem tapeUpd_lft (v : Var M) (k : M.K) (S : Stks (M := M)) :
    tapeUpd v k S (lft M k) = newL v S k := by
  simp [tapeUpd, Function.update]

theorem tapeUpd_rgt (v : Var M) (k : M.K) (S : Stks (M := M)) :
    tapeUpd v k S (rgt M k) = newR v S k := by
  simp [tapeUpd, Function.update]

theorem tapeUpd_other (v : Var M) (k : M.K) (S : Stks (M := M)) (s : Stk M)
    (h1 : s ≠ lft M k) (h2 : s ≠ rgt M k) : tapeUpd v k S s = S s := by
  simp [tapeUpd, Function.update, h1, h2]

theorem newL_congr (v : Var M) (S T : Stks (M := M)) (k : M.K)
    (h1 : S (lft M k) = T (lft M k)) : newL v S k = newL v T k := by
  simp only [newL, h1]

theorem newR_congr (v : Var M) (S T : Stks (M := M)) (k : M.K)
    (h1 : S (lft M k) = T (lft M k)) (h2 : S (rgt M k) = T (rgt M k)) :
    newR v S k = newR v T k := by
  simp only [newR, h1, h2]

theorem foldl_tapeUpd (v : Var M) (ks : List M.K) (hks : ks.Nodup) (S : Stks (M := M)) :
    (∀ k ∈ ks, ks.foldl (fun S k => tapeUpd v k S) S (lft M k) = newL v S k ∧
      ks.foldl (fun S k => tapeUpd v k S) S (rgt M k) = newR v S k) ∧
    (∀ s, (∀ k ∈ ks, s ≠ lft M k ∧ s ≠ rgt M k) →
      ks.foldl (fun S k => tapeUpd v k S) S s = S s) := by
  induction ks generalizing S with
  | nil => exact ⟨by simp, fun _ _ => rfl⟩
  | cons k ks ih =>
    rw [List.nodup_cons] at hks
    obtain ⟨ihA, ihB⟩ := ih hks.2 (tapeUpd v k S)
    have hk : ∀ j ∈ ks, j ≠ k := fun j hj e => hks.1 (e ▸ hj)
    refine ⟨fun j hj => ?_, fun s hs => ?_⟩
    · simp only [List.foldl_cons]
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [ihB _ (fun i hi => ⟨fun e => hk i hi (by
            simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at e; exact e.symm), by simp⟩),
          ihB _ (fun i hi => ⟨by simp, fun e => hk i hi (by
            simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at e; exact e.symm)⟩),
          tapeUpd_lft, tapeUpd_rgt]
        exact ⟨rfl, rfl⟩
      · obtain ⟨a, b⟩ := ihA j hj
        rw [a, b]
        have hjk := hk j hj
        have e1 : tapeUpd v k S (lft M j) = S (lft M j) := tapeUpd_other v k S _ (by simp [hjk])
            (by simp)
        have e2 : tapeUpd v k S (rgt M j) = S (rgt M j) := tapeUpd_other v k S _ (by simp) (by
            simp [hjk])
        exact ⟨newL_congr v _ _ j e1, newR_congr v _ _ j e1 e2⟩
    · simp only [List.foldl_cons]
      rw [ihB s (fun i hi => hs i (List.mem_cons_of_mem _ hi))]
      obtain ⟨a, b⟩ := hs k (List.mem_cons_self ..)
      exact tapeUpd_other v k S s a b

/-! ## Tapes as pairs of stacks -/

/-- Tape `k` of `c` is represented by stacks `lft k` (reversed left part) and `rgt k`. -/
def Rep (c : M.Cfg) (S : Stks (M := M)) : Prop :=
  ∀ k, c.tapes k = Tape.mk₂ (S (lft M k) : List M.Γ) (S (rgt M k) : List M.Γ)

theorem headI_eq {α} [Inhabited α] (l : List α) : l.headI = l.head?.getD default := by
  cases l <;> rfl

theorem head_rep {c : M.Cfg} {S : Stks (M := M)} (h : Rep c S) (k : M.K) :
    (c.tapes k).head = hd S k := by
  rw [h k]; unfold hd
  generalize (S (rgt M k) : List M.Γ) = R
  simp only [Tape.mk₂, Tape.mk'_head, ListBlank.head_mk, headI_eq]

theorem tape_step {c : M.Cfg} {S : Stks (M := M)} (h : Rep c S) {v : Var M}
    {out : M.Q × (M.K → M.Γ) × (M.K → HeadMove)} (hout : act v = some out) (k : M.K) :
    (moves out k).apply ((c.tapes k).write (writes out k)) =
      Tape.mk₂ (newL v S k) (newR v S k) := by
  have hw : wr v k = (writes out) k := by simp [wr, hout]
  have hm : mv v k = moves out k := by simp [mv, hout]
  rw [h k, ← hw, ← hm]
  unfold newL newR
  generalize (S (lft M k) : List M.Γ) = L
  generalize (S (rgt M k) : List M.Γ) = R
  rcases mv v k with _ | _ | _ <;>
    simp [HeadMove.apply, Tape.mk₂, Tape.write_mk', Tape.move_left_mk', Tape.move_right_mk',
      ListBlank.tail_mk, ListBlank.cons_mk, ListBlank.head_mk,
      headI_eq]

/-! ## One simulated step -/

/-- Configurations of the simulating stack machine. -/
abbrev TCfg := TM2.Cfg (SΓ M) Lbl (Var M)

theorem mem_tapes (k : M.K) : k ∈ tapes M := Finset.mem_toList.2 (Finset.mem_univ k)

theorem act_read {c : M.Cfg} {S : Stks (M := M)} (h : Rep c S) {v : Var M} (hq : v.1 = c.q) :
    act (readBuf S (tapes M) v) = M.code c.q (fun k => (c.tapes k).head) := by
  simp only [act, readBuf_fst, hq]
  congr 1; funext k
  rw [readBuf_buf, ite_eq_left (mem_tapes k), head_rep h]

theorem step2_some {c c' : M.Cfg} {v : Var M} {S : Stks (M := M)} (h : Rep c S) (hq : v.1 = c.q)
    (hc : M.step c = some c') :
    ∃ v' S', TM2.step (prog M) (⟨some 2, v, S⟩ : TCfg (M := M)) = some ⟨some 2, v', S'⟩ ∧
      v'.1 = c'.q ∧ Rep c' S' ∧ ∀ i, S' (.inl i) = S (.inl i) := by
  have hact := act_read h hq
  obtain ⟨out, hout, rfl⟩ : ∃ out, M.code c.q (fun k => (c.tapes k).head) = some out ∧
      c' = multiTapeUpdate c out.1 (writes out) (moves out) := by
    simp only [FiniteMultiTapeMachine.step, multiTapeStep] at hc
    rcases e : M.code c.q (fun k => (c.tapes k).head) with _ | out
    · simp [e] at hc
    · simp only [e, Option.map_some, Option.some.injEq] at hc
      exact ⟨out, rfl, hc.symm⟩
  set v1 := readBuf S (tapes M) v with hv1
  have hact' : act v1 = some out := hact.trans hout
  obtain ⟨v2, h1, h2, e⟩ :=
    stepAux_stepAll (tapes M) (load (fun v => setQ v (nq v)) (goto fun _ => 2)) v1 S
  have hF := foldl_tapeUpd v1 (tapes M) (Finset.nodup_toList _) S
  refine ⟨setQ v2 (nq v2), (tapes M).foldl (fun S k => tapeUpd v1 k S) S, ?_, ?_, ?_, ?_⟩
  · simp only [TM2.step, prog, stepAux_readAll, ← hv1, TM2.stepAux, hact', Option.isSome_some,
      Bool.cond_true]
    rw [e]; rfl
  · have : act v2 = act v1 := by simp only [act, h1, h2]
    simp [setQ, nq, this, hact', multiTapeUpdate]
  · intro k
    obtain ⟨A, B⟩ := hF.1 k (mem_tapes k)
    change (moves out k).apply ((c.tapes k).write (writes out k)) = _
    rw [tape_step h hact' k, A, B]
  · intro i
    exact hF.2 _ (fun k _ => ⟨by simp, by simp⟩)

theorem step2_none {c : M.Cfg} {v : Var M} {S : Stks (M := M)} (h : Rep c S) (hq : v.1 = c.q)
    (hc : M.step c = none) :
    ∃ v', TM2.step (prog M) (⟨some 2, v, S⟩ : TCfg (M := M)) = some ⟨some 3, v', S⟩ ∧
      (ans v') = M.accept c.q := by
  have hact := act_read h hq
  have hnone : M.code c.q (fun k => (c.tapes k).head) = none := by
    simp only [FiniteMultiTapeMachine.step, multiTapeStep] at hc
    rcases e : M.code c.q (fun k => (c.tapes k).head) with _ | out
    · rfl
    · simp [e] at hc
  refine ⟨setAns (readBuf S (tapes M) v) (M.accept (readBuf S (tapes M) v).1), ?_, ?_⟩
  · simp only [TM2.step, prog, stepAux_readAll, TM2.stepAux, hact, hnone, Option.isSome_none,
      Bool.cond_false]
  · simp [setAns, readBuf_fst, hq]

/-! ## Multi-step runs -/

/-- `run n a = some b`: `b` is reached from `a` in exactly `n` steps. -/
noncomputable def run (n : ℕ) (a : TCfg (M := M)) : Option (TCfg (M := M)) :=
  (flip bind (TM2.step (prog M)))^[n] (some a)

theorem run_succ (n : ℕ) (a b : TCfg (M := M)) (h : TM2.step (prog M) a = some b) :
    run (n + 1) a = run n b := by
  simp only [run, Function.iterate_succ_apply, flip]; exact congrArg _ h

theorem run_add (m n : ℕ) (a b : TCfg (M := M)) (h : run m a = some b) :
    run (n + m) a = run n b := by
  simp only [run, Function.iterate_add_apply] at h ⊢; rw [h]

theorem run_zero (a : TCfg (M := M)) : run 0 a = some a := rfl

/-! ### Phase 0: move the input onto `lft inputTape` (reversed). -/

theorem step0_nil (v : Var M) (S : Stks (M := M)) (hS : S (inp M) = []) :
    TM2.step (prog M) (⟨some 0, v, S⟩ : TCfg (M := M)) = some ⟨some 1, setGotB v none, S⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_nil, List.tail_nil]
  simp [setGotB, Function.update_eq_self_iff, hS]

theorem step0_cons (v : Var M) (S : Stks (M := M)) (b : Bool) (l : List Bool)
    (hS : S (inp M) = b :: l) :
    TM2.step (prog M) (⟨some 0, v, S⟩ : TCfg (M := M)) = some ⟨some 0, setGotB v (some b),
      Function.update (Function.update S (inp M) l) (lft M M.inputTape)
        (M.inputSymbol b :: (S (lft M M.inputTape) : List M.Γ))⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_cons, List.tail_cons]
  simp [setGotB, Function.update]

theorem phase0 (l : List Bool) (v : Var M) (S : Stks (M := M)) (hS : S (inp M) = l) :
    ∃ v' S', run (l.length + 1) (⟨some 0, v, S⟩ : TCfg (M := M)) = some ⟨some 1, v', S'⟩ ∧
      v'.1 = v.1 ∧ S' (inp M) = [] ∧
      (S' (lft M M.inputTape) : List M.Γ) =
        (l.map M.inputSymbol).reverse ++ (S (lft M M.inputTape) : List M.Γ) ∧
      ∀ s, s ≠ inp M → s ≠ lft M M.inputTape → S' s = S s := by
  induction l generalizing v S with
  | nil =>
    refine ⟨setGotB v none, S, ?_, rfl, hS, by simp, fun _ _ _ => rfl⟩
    rw [List.length_nil, run_succ 0 _ _ (step0_nil v S hS)]; rfl
  | cons b l ih =>
    have hne : inp M ≠ lft M M.inputTape := by simp
    obtain ⟨v', S', hr, hv, ha, hb, hc⟩ := ih (setGotB v (some b))
      (Function.update (Function.update S (inp M) l) (lft M M.inputTape)
        (M.inputSymbol b :: (S (lft M M.inputTape) : List M.Γ)))
      (by simp [Function.update])
    refine ⟨v', S', ?_, hv, ha, ?_, fun s h1 h2 => ?_⟩
    · rw [List.length_cons, run_succ _ _ _ (step0_cons v S b l hS), hr]
    · rw [hb]; simp [Function.update]
    · rw [hc s h1 h2]; simp [Function.update, h1, h2]

/-! ### Phase 1: move `lft inputTape` onto `rgt inputTape`. -/

theorem step1_nil (v : Var M) (S : Stks (M := M)) (hS : S (lft M M.inputTape) = []) :
    TM2.step (prog M) (⟨some 1, v, S⟩ : TCfg (M := M)) = some ⟨some 2, setGot v none, S⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_nil, List.tail_nil]
  simp [setGot, Function.update_eq_self_iff, hS]

theorem step1_cons (v : Var M) (S : Stks (M := M)) (a : M.Γ) (l : List M.Γ)
    (hS : (S (lft M M.inputTape) : List M.Γ) = a :: l) :
    TM2.step (prog M) (⟨some 1, v, S⟩ : TCfg (M := M)) = some ⟨some 1, setGot v (some a),
      Function.update (Function.update S (lft M M.inputTape) l) (rgt M M.inputTape)
        (a :: (S (rgt M M.inputTape) : List M.Γ))⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, hS, List.head?_cons, List.tail_cons]
  simp [setGot, Function.update]

theorem phase1 (l : List M.Γ) (v : Var M) (S : Stks (M := M))
    (hS : (S (lft M M.inputTape) : List M.Γ) = l) :
    ∃ v' S', run (l.length + 1) (⟨some 1, v, S⟩ : TCfg (M := M)) = some ⟨some 2, v', S'⟩ ∧
      v'.1 = v.1 ∧ S' (lft M M.inputTape) = [] ∧
      (S' (rgt M M.inputTape) : List M.Γ) = l.reverse ++ (S (rgt M M.inputTape) : List M.Γ) ∧
      ∀ s, s ≠ lft M M.inputTape → s ≠ rgt M M.inputTape → S' s = S s := by
  induction l generalizing v S with
  | nil =>
    refine ⟨setGot v none, S, ?_, rfl, hS, by simp, fun _ _ _ => rfl⟩
    rw [List.length_nil, run_succ 0 _ _ (step1_nil v S hS)]; rfl
  | cons a l ih =>
    have hne : lft M M.inputTape ≠ rgt M M.inputTape := by simp
    obtain ⟨v', S', hr, hv, ha, hb, hc⟩ := ih (setGot v (some a))
      (Function.update (Function.update S (lft M M.inputTape) l) (rgt M M.inputTape)
        (a :: (S (rgt M M.inputTape) : List M.Γ)))
      (by simp [Function.update, hne])
    refine ⟨v', S', ?_, hv, ha, ?_, fun s h1 h2 => ?_⟩
    · rw [List.length_cons, run_succ _ _ _ (step1_cons v S a l hS), hr]
    · rw [hb]; simp [Function.update]
    · rw [hc s h1 h2]; simp [Function.update, h1, h2]

/-! ### Phase 2: the simulation loop -/

/-- Total length of the tape stacks. -/
def tsz (S : Stks (M := M)) : ℕ :=
  ∑ k : M.K, ((S (lft M k) : List M.Γ).length + (S (rgt M k) : List M.Γ).length)

theorem newLR_len (v : Var M) (S : Stks (M := M)) (k : M.K) :
    (newL v S k).length + (newR v S k).length ≤
      (S (lft M k) : List M.Γ).length + (S (rgt M k) : List M.Γ).length + 2 := by
  unfold newL newR
  generalize (S (lft M k) : List M.Γ) = L
  generalize (S (rgt M k) : List M.Γ) = R
  rcases mv v k with _ | _ | _
  all_goals (dsimp only; simp only [List.length_cons, List.length_tail]; omega)

theorem step2_some' {c c' : M.Cfg} {v : Var M} {S : Stks (M := M)} (h : Rep c S) (hq : v.1 = c.q)
    (hc : M.step c = some c') :
    ∃ v' S', TM2.step (prog M) (⟨some 2, v, S⟩ : TCfg (M := M)) = some ⟨some 2, v', S'⟩ ∧
      v'.1 = c'.q ∧ Rep c' S' ∧ (∀ i, S' (.inl i) = S (.inl i)) ∧
      tsz S' ≤ tsz S + 2 * Fintype.card M.K := by
  have hact := act_read h hq
  obtain ⟨out, hout, rfl⟩ : ∃ out, M.code c.q (fun k => (c.tapes k).head) = some out ∧
      c' = multiTapeUpdate c out.1 (writes out) (moves out) := by
    simp only [FiniteMultiTapeMachine.step, multiTapeStep] at hc
    rcases e : M.code c.q (fun k => (c.tapes k).head) with _ | out
    · simp [e] at hc
    · simp only [e, Option.map_some, Option.some.injEq] at hc
      exact ⟨out, rfl, hc.symm⟩
  set v1 := readBuf S (tapes M) v with hv1
  have hact' : act v1 = some out := hact.trans hout
  obtain ⟨v2, h1, h2, e⟩ :=
    stepAux_stepAll (tapes M) (load (fun v => setQ v (nq v)) (goto fun _ => 2)) v1 S
  have hF := foldl_tapeUpd v1 (tapes M) (Finset.nodup_toList _) S
  refine ⟨setQ v2 (nq v2), (tapes M).foldl (fun S k => tapeUpd v1 k S) S, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [TM2.step, prog, stepAux_readAll, ← hv1, TM2.stepAux, hact', Option.isSome_some,
      Bool.cond_true]
    rw [e]; rfl
  · have : act v2 = act v1 := by simp only [act, h1, h2]
    simp [setQ, nq, this, hact', multiTapeUpdate]
  · intro k
    obtain ⟨A, B⟩ := hF.1 k (mem_tapes k)
    change (moves out k).apply ((c.tapes k).write (writes out k)) = _
    rw [tape_step h hact' k, A, B]
  · intro i
    exact hF.2 _ (fun k _ => ⟨by simp, by simp⟩)
  · unfold tsz
    have hle : ∀ k ∈ (Finset.univ : Finset M.K),
        ((tapes M).foldl (fun S k => tapeUpd v1 k S) S (lft M k) : List M.Γ).length +
          ((tapes M).foldl (fun S k => tapeUpd v1 k S) S (rgt M k) : List M.Γ).length ≤
        ((S (lft M k) : List M.Γ).length + (S (rgt M k) : List M.Γ).length) + 2 := by
      intro k _
      obtain ⟨A, B⟩ := hF.1 k (mem_tapes k)
      rw [A, B]
      exact newLR_len v1 S k
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega

theorem runSteps_none (n : ℕ) : runSteps M.step n none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runSteps, Function.iterate_succ_apply'] at ih ⊢; rw [ih]; rfl

theorem runSteps_succ (n : ℕ) (c : M.Cfg) :
    runSteps M.step (n + 1) (some c) = runSteps M.step n (M.step c) := by
  simp only [runSteps, Function.iterate_succ_apply]; rfl

theorem sim_loop (k : ℕ) : ∀ (c c' : M.Cfg) (v : Var M) (S : Stks (M := M)), Rep c S → v.1 = c.q →
    runSteps M.step k (some c) = some c' → M.step c' = none →
    ∃ v' S', run (k + 1) (⟨some 2, v, S⟩ : TCfg (M := M)) = some ⟨some 3, v', S'⟩ ∧
      (ans v') = M.accept c'.q ∧ (∀ i, S' (.inl i) = S (.inl i)) ∧
      tsz S' ≤ tsz S + k * (2 * Fintype.card M.K) := by
  induction k with
  | zero =>
    intro c c' v S h hq hr hn
    obtain rfl : c = c' := Option.some.inj hr
    obtain ⟨v', e, ha⟩ := step2_none h hq hn
    exact ⟨v', S, by rw [run_succ 0 _ _ e]; rfl, ha, fun _ => rfl, by simp⟩
  | succ k ih =>
    intro c c' v S h hq hr hn
    rw [runSteps_succ] at hr
    rcases hs : M.step c with _ | c1
    · rw [hs, runSteps_none] at hr; cases hr
    rw [hs] at hr
    obtain ⟨v1, S1, e, hq1, h1, hi1, hz1⟩ := step2_some' h hq hs
    obtain ⟨v', S', hr', ha, hi, hz⟩ := ih c1 c' v1 S1 h1 hq1 hr hn
    refine ⟨v', S', ?_, ha, fun i => (hi i).trans (hi1 i), ?_⟩
    · rw [run_succ _ _ _ e, hr']
    · calc tsz S' ≤ tsz S1 + k * (2 * Fintype.card M.K) := hz
        _ ≤ tsz S + 2 * Fintype.card M.K + k * (2 * Fintype.card M.K) := by omega
        _ = tsz S + (k + 1) * (2 * Fintype.card M.K) := by ring

/-! ### Phase 3: clear every stack, then output the answer -/

/-- Total length of all stacks. -/
def sz (S : Stks (M := M)) : ℕ := ∑ s : Stk M, (S s).length


theorem stepAux_flagAll (ts : List (Stk M)) (s : Stm M) (v : Var M) (S : Stks (M := M)) :
    ∃ v' : Var M, ans v' = ans v ∧ (∀ t ∈ ts, flags v' t = (S t).head?.isSome) ∧
      (∀ t, t ∉ ts → flags v' t = flags v t) ∧
      TM2.stepAux (flagAll ts s) v S = TM2.stepAux s v' S := by
  induction ts generalizing v with
  | nil => exact ⟨v, rfl, by simp, fun _ _ => rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨v', ha, hf, hu, e⟩ := ih (setFlag v t (S t).head?.isSome)
    refine ⟨v', ha, fun j hj => ?_, fun j hj => ?_, e⟩
    · by_cases hj' : j ∈ ts
      · exact hf j hj'
      · have : j = t := by simpa [hj'] using hj
        subst this
        rw [hu j hj']; simp [flags, setFlag]
    · rw [List.mem_cons, not_or] at hj
      rw [hu j hj.2]; simp [flags, setFlag, Function.update_of_ne hj.1]

theorem popFirst_none (ts : List (Stk M)) (v : Var M) (S : Stks (M := M))
    (h : ∀ t ∈ ts, flags v t = false) :
    TM2.stepAux (popFirst ts) v S =
      ⟨none, var0 M, Function.update S (out M) (ans v :: S (out M))⟩ := by
  induction ts with
  | nil => simp [popFirst, TM2.stepAux, ans]
  | cons t ts ih =>
    simp only [popFirst, TM2.stepAux, h t (List.mem_cons_self ..), Bool.cond_false]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem popFirst_some (ts : List (Stk M)) (v : Var M) (S : Stks (M := M))
    (hf : ∀ t ∈ ts, flags v t = (S t).head?.isSome) (hn : ∃ t ∈ ts, S t ≠ []) :
    ∃ t, S t ≠ [] ∧ TM2.stepAux (popFirst ts) v S = ⟨some 3, v,
        Function.update S t (S t).tail⟩ := by
  induction ts with
  | nil => simp at hn
  | cons t ts ih =>
    by_cases ht : S t = []
    · have hft : flags v t = false := by rw [hf t (List.mem_cons_self ..), ht]; rfl
      simp only [popFirst, TM2.stepAux, hft, Bool.cond_false]
      apply ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
      obtain ⟨j, hj, hjn⟩ := hn
      rcases List.mem_cons.1 hj with rfl | hj
      · exact absurd ht hjn
      · exact ⟨j, hj, hjn⟩
    · have hft : flags v t = true := by
        rw [hf t (List.mem_cons_self ..)]
        cases h : S t with
        | nil => exact absurd h ht
        | cons _ _ => rfl
      refine ⟨t, ht, ?_⟩
      simp only [popFirst, TM2.stepAux, hft, Bool.cond_true]

theorem sz_update (S : Stks (M := M)) (t : Stk M) (x : List (SΓ M t)) :
    sz (Function.update S t x) + (S t).length = sz S + x.length := by
  unfold sz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  rw [Finset.sum_congr rfl (fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)])]
  simp only [Function.update_self]
  omega

theorem mem_stks (t : Stk M) : t ∈ stks M := Finset.mem_toList.2 (Finset.mem_univ t)

/-- The final configuration: all stacks empty except `out = [b]`. -/
def finalStk (b : Bool) : Stks (M := M) := Function.update (fun _ => []) (out M) [b]

theorem clean (n : ℕ) : ∀ (v : Var M) (S : Stks (M := M)), sz S = n → S (out M) = [] →
    run (n + 1) (⟨some 3, v, S⟩ : TCfg (M := M)) = some ⟨none, var0 M, finalStk (ans v)⟩ := by
  induction n with
  | zero =>
    intro v S hs ho
    have hS : S = fun _ => [] := by
      funext s
      have := (Finset.sum_eq_zero_iff.1 hs) s (Finset.mem_univ s)
      exact List.eq_nil_of_length_eq_zero this
    subst hS
    obtain ⟨v', ha, hf, -, e⟩ := stepAux_flagAll (stks M) (popFirst (stks M)) v (fun _ => [])
    have e2 := popFirst_none (stks M) v' (fun _ => []) (fun t ht => by rw [hf t ht]; rfl)
    have : TM2.step (prog M) (⟨some 3, v, fun _ => []⟩ : TCfg (M := M)) =
        some ⟨none, var0 M, finalStk (ans v)⟩ := by
      simp only [TM2.step, prog]; rw [e, e2, ha]; rfl
    rw [run_succ 0 _ _ this]; rfl
  | succ n ih =>
    intro v S hs ho
    obtain ⟨v', ha, hf, -, e⟩ := stepAux_flagAll (stks M) (popFirst (stks M)) v S
    have hn : ∃ t ∈ stks M, S t ≠ [] := by
      by_contra hc
      push Not at hc
      have : sz S = 0 := Finset.sum_eq_zero (fun s _ => by rw [hc s (mem_stks s)]; rfl)
      omega
    obtain ⟨t, ht, e2⟩ := popFirst_some (stks M) v' S hf hn
    have hto : t ≠ out M := fun h => ht (h ▸ ho)
    have hstep : TM2.step (prog M) (⟨some 3, v, S⟩ : TCfg (M := M)) =
        some ⟨some 3, v', Function.update S t (S t).tail⟩ := by
      simp only [TM2.step, prog]; rw [e, e2]
    rw [run_succ _ _ _ hstep, ← ha]
    apply ih
    · have h1 := sz_update S t (S t).tail
      have h2 : 0 < (S t).length := List.length_pos_iff.2 ht
      simp only [List.length_tail] at h1
      omega
    · rw [Function.update_of_ne hto.symm]; exact ho

theorem sz_eq (S : Stks (M := M)) :
    sz S = (S (inp M)).length + (S (out M)).length + tsz S := by
  unfold sz tsz
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  simp only [inp, out, lft, rgt]
  omega

end Sem

/-! ## Stage B theorem -/

section Main

theorem initList_eq (input : List Bool) :
    ∃ S0 : Stks (M := M), (initList (tm M) input : TCfg (M := M)) =
        (⟨some (0 : Lbl), var0 M, S0⟩ : TCfg (M := M)) ∧
      S0 (inp M) = input ∧ ∀ s, s ≠ inp M → S0 s = [] := by
  refine ⟨(initList (tm M) input).stk, rfl, ?_, fun s hs => ?_⟩
  · simp [initList, tm]; rfl
  · simp [initList, tm, hs]

theorem haltList_eq (b : Bool) :
    (haltList (tm M) [b] : TCfg (M := M)) = (⟨none, var0 M, finalStk b⟩ : TCfg (M := M)) := by
  simp only [haltList, tm]
  congr 1
  funext s
  by_cases hs : s = out M
  · subst hs; simp [finalStk]; rfl
  · simp [finalStk, hs]

/-- **Setup phases.** Copying the input onto the source input tape (phase 0, `|input| + 1` steps)
and moving it onto the head-and-right stack (phase 1, `|input| + 1` steps) reaches label `2` with
the stacks representing `M.init input`, the input and output stacks empty and total tape size
`|input|`. -/
private theorem simulate_setup (input : List Bool) :
    ∃ v S, run (input.length + 1 + (input.length + 1))
        (initList (tm M) input : TCfg (M := M)) = some ⟨some 2, v, S⟩ ∧
      v.1 = (M.init input).q ∧ Rep (M.init input) S ∧ S (inp M) = [] ∧ S (out M) = [] ∧
      tsz S = input.length := by
  obtain ⟨S0, e0, h0i, h0o⟩ := initList_eq M input
  obtain ⟨v1, S1, r1, hv1, h1i, h1l, h1o⟩ := phase0 input (var0 M) S0 h0i
  have hl1 : (S1 (lft M M.inputTape) : List M.Γ) = (input.map M.inputSymbol).reverse := by
    rw [h1l, h0o _ (by simp)]
    simp
  obtain ⟨v2, S2, r2, hv2, h2l, h2r, h2o⟩ := phase1 _ v1 S1 hl1
  rw [List.length_reverse, List.length_map] at r2
  have hS2 : ∀ s, s ≠ lft M M.inputTape → s ≠ rgt M M.inputTape → s ≠ inp M → S2 s = [] := by
    intro s a1 a2 a3
    rw [h2o s a1 a2, h1o s a3 a1, h0o s a3]
  have h2r' : (S2 (rgt M M.inputTape) : List M.Γ) = input.map M.inputSymbol := by
    rw [h2r, h1o _ (by simp) (by simp), h0o _ (by simp)]
    simp
  have r12 := run_add _ (input.length + 1) _ _ r1
  rw [r2] at r12
  refine ⟨v2, S2, by rw [e0]; exact r12, by rw [hv2, hv1]; rfl, fun j => ?_,
    by rw [h2o _ (by simp) (by simp), h1i], hS2 _ (by simp) (by simp) (by simp), ?_⟩
  · by_cases hj : j = M.inputTape
    · subst hj
      simp only [FiniteMultiTapeMachine.init, Tape.mk₁]
      rw [h2l, h2r']
      rfl
    · simp only [FiniteMultiTapeMachine.init, ite_eq_right hj, Tape.mk₁]
      rw [hS2 _ (by simp [hj]) (by simp) (by simp), hS2 _ (by simp) (by simp [hj]) (by simp)]
  · unfold tsz
    rw [Finset.sum_eq_single M.inputTape]
    · rw [h2l, h2r']
      simp
    · intro j _ hj
      rw [hS2 _ (by simp [hj]) (by simp) (by simp), hS2 _ (by simp) (by simp [hj]) (by simp)]
      rfl
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **Linear-overhead simulation.** A run of `M` halting within `t` steps with answer `b` is a run
of the simulating stack machine `tm M` that outputs `[b]` within `(2 |K| + 4) (t + |input| + 1)`
steps, where `|K|` is the number of tapes of `M`. -/
theorem simulate (input : List Bool) (b : Bool) (t : ℕ) (h : MultiTapeHaltsIn M input b t) :
    Nonempty (TM2OutputsInTime (tm M) input (some [b])
      ((2 * Fintype.card M.K + 4) * (t + input.length + 1))) := by
  obtain ⟨k, hk, c, hr, hn, hb⟩ := h
  obtain ⟨v2, S2, r12, hv2, hrep, h2i, h2o, htsz2⟩ := simulate_setup M input
  -- phase 2: one round per source step
  obtain ⟨v3, S3, r3, ha3, hi3, hz3⟩ := sim_loop k (M.init input) c v2 S2 hrep hv2 hr hn
  have hS3i : S3 (inp M) = [] := by
    rw [hi3 0]
    exact h2i
  have hS3o : S3 (out M) = [] := by
    rw [hi3 1]
    exact h2o
  -- phase 3: empty every stack and write the answer
  have r4 := clean (sz S3) v3 S3 rfl hS3o
  have hsz3 : sz S3 ≤ input.length + k * (2 * Fintype.card M.K) := by
    rw [sz_eq, hS3i, hS3o, ← htsz2]
    simp only [List.length_nil, zero_add]
    exact hz3
  -- compose the phases
  have r123 := run_add _ (k + 1) _ _ r12
  rw [r3] at r123
  have r1234 := run_add _ (sz S3 + 1) _ _ r123
  rw [r4] at r1234
  have hrun : run (sz S3 + 1 + (k + 1 + (input.length + 1 + (input.length + 1))))
      (initList (tm M) input : TCfg (M := M)) = some (haltList (tm M) [b]) := by
    rw [haltList_eq, r1234, ← hb, ← ha3]
    rfl
  have hle : sz S3 + 1 + (k + 1 + (input.length + 1 + (input.length + 1))) ≤
      (2 * Fintype.card M.K + 4) * (t + input.length + 1) := by
    have := Nat.mul_le_mul_right (2 * Fintype.card M.K) hk
    nlinarith
  exact ⟨⟨⟨_, hrun⟩, hle⟩⟩

end Main

end Turing.OpenAIMultiTape

namespace Turing.OpenAIMultiTape

open OAI.DepthThreeLowerBound Cslib.Encoding MultiTapeTM

instance (M : FiniteMultiTapeMachine) (k : (tm M).K) : Finite ((tm M).Γ k) := by
  change Finite (SΓ M (k : Stk M))
  cases k <;> exact Finite.of_fintype _

/-- **OpenAI machines run on Mathlib stack machines with linear overhead.** For every OpenAI
finite multitape machine `M` there is a Mathlib `FinTM2` with finite stack alphabets, an input
symbol map and an injective output symbol map, such that a run of `M` halting within `t` steps with
answer `b` gives a stack-machine run that reaches exactly `haltList tm [eout b]` within
`c * (t + |input| + 1)` steps, for one constant `c` (here `2 |K| + 4`).

Conventions: `t` counts steps of `M`, `|input|` is the number of input bits, and `|K|` is the
number of tapes of `M` (a property of the machine, not of the input; in particular not a count of
formula variables). The overhead is linear in `t + |input|`, with the factor `2 |K| + 4` fixed
by `M`. -/
theorem exists_tm2 (M : FiniteMultiTapeMachine) :
    ∃ (tm : FinTM2) (_ : ∀ k, Finite (tm.Γ k)) (ein : Bool → tm.Γ tm.k₀)
      (eout : Bool → tm.Γ tm.k₁) (c : ℕ), Function.Injective eout ∧
      ∀ input b t, MultiTapeHaltsIn M input b t →
        Nonempty (TM2OutputsInTime tm (input.map ein) (some [eout b])
          (c * (t + input.length + 1))) := by
  refine ⟨tm M, inferInstance, fun b => b, fun b => b, 2 * Fintype.card M.K + 4,
    fun _ _ h => h, fun input b t h => ?_⟩
  convert simulate M input b t h using 2
  exact congrArg (fun l => TM2OutputsInTime (tm M) l _ _) (List.map_id' _)

/-- **OpenAI machines run on CSLib machines.** An OpenAI finite multitape machine that halts within
`T a` steps on `enc a` with the answer `g a` gives a CSLib binary multi-tape computation of `g`
within time and space `c (T a + |enc a| + 1) ^ d`.

The bound is measured in `T a` plus the number of input bits `|enc a|`: the linear overhead of
`exists_tm2` is followed by the polynomial overhead of
`Turing.TM2.computableInTimeAndSpace_bool_of_outputsInTime`, so `c` and `d` depend on `M` only.
A statement whose budget also mentions a variable count `v` (as OpenAI's `PowerSavingDecision`
does with `1 + v + |encodeCNF F|`) can be brought to this form whenever `v ≤ |enc a|`, as for
`encodeCNF`, whose first `v + 1` bits encode `v` in unary. -/
theorem computableInTimeAndSpace_of_multiTapeHaltsIn {α : Type} (enc : α ↪ List Bool)
    (M : FiniteMultiTapeMachine) (g : α → Bool) (T : α → ℕ)
    (h : ∀ a, MultiTapeHaltsIn M (enc a) (g a) (T a)) :
    ∃ c d : ℕ, ComputableInTimeAndSpace g enc encBool
      (fun a => c * (T a + (enc a).length + 1) ^ d)
      (fun a => c * (T a + (enc a).length + 1) ^ d) := by
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * Fintype.card M.K + 4 := ⟨_, rfl⟩
  obtain ⟨c, d, hc⟩ := TM2.computableInTimeAndSpace_bool_of_outputsInTime enc (tm M)
    (fun b => b) (fun b => b) (fun _ _ h => h) g (fun a => C * (T a + (enc a).length + 1))
    (fun a => by
      have e := simulate M (enc a) (g a) (T a) (h a)
      rw [← hC] at e
      change Nonempty (TM2OutputsInTime (tm M) ((enc a).map fun b => b) (some [g a]) _)
      convert e using 2
      exact congrArg (fun l => TM2OutputsInTime (tm M) l _ _) (List.map_id' _))
  have hbound (a : α) : c * (C * (T a + (enc a).length + 1) + (enc a).length + 1) ^ d ≤
      c * (C + 1) ^ d * (T a + (enc a).length + 1) ^ d := by
    have hX : C * (T a + (enc a).length + 1) + (enc a).length + 1 ≤
        (C + 1) * (T a + (enc a).length + 1) := by nlinarith
    calc _ ≤ c * ((C + 1) * (T a + (enc a).length + 1)) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hX d)
      _ = _ := by rw [mul_pow, mul_assoc]
  exact ⟨c * (C + 1) ^ d, d, hc.mono hbound hbound⟩

/-- **OpenAI machines run on CSLib machines, as a time bound.** An OpenAI finite multitape machine
that halts within `T a` steps on `enc a` with the answer `g a` gives a CSLib computation of `g`
within time `O((T a + |enc a| + 1) ^ k)` for some `k` depending on `M` only, with the conventions
of `computableInTimeAndSpace_of_multiTapeHaltsIn`. -/
theorem computableInTimeO_of_multiTapeHaltsIn {α : Type} (enc : α ↪ List Bool)
    (M : FiniteMultiTapeMachine) (g : α → Bool) (T : α → ℕ)
    (h : ∀ a, MultiTapeHaltsIn M (enc a) (g a) (T a)) :
    ∃ k : ℕ, Cslib.Complexity.ComputableInTimeO g enc encBool
      fun a => ((T a + (enc a).length + 1 : ℕ) : ℝ) ^ k := by
  obtain ⟨c, d, hc⟩ := computableInTimeAndSpace_of_multiTapeHaltsIn enc M g T h
  refine ⟨d, c, _, _, fun a => ?_, hc⟩
  push_cast
  linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

end Turing.OpenAIMultiTape
