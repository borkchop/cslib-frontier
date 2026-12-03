/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.TM2.Simulation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# From Mathlib TM2 computations to CSLib polynomial time

Mathlib counts one fixed stack-machine statement per transition. The simulation certifies each
statement using CSLib's list and finite-table calculus, then iterates it for the source polynomial
clock. Encoded configurations have linear growth in source time. The resulting certificate is for
an actual tidy binary multi-tape Turing machine, with polynomial time and space.

Input and output words use `encList (encFinite _)`. Their alphabets may differ or be empty.
Typed encoders must be injective, as required by CSLib. Every working alphabet must be finite;
Mathlib's `FinTM2` alone only guarantees finiteness of the input alphabet.

## Main results

* `Turing.TM2ComputableInPolyTime.computableInPolyTime_encList`: transfer a typed Mathlib
  polynomial-time certificate to CSLib.
* `Turing.TM2.computableInTimeAndSpace_of_outputsInTime`: transfer a run within an arbitrary clock
  `T a`, not necessarily polynomial or computable, to CSLib time and space polynomial in
  `T a + |encIn a|`.
* `Turing.TM2.computableInTimeAndSpace_bool_of_outputsInTime`: the same for Boolean answers written
  as one output symbol.

The polynomial-clock bridge counts the source steps with a computed polynomial. The general-clock
bridge instead repeats one step (`Turing.TM2.haltRound`) until the configuration halts, as
`Turing.TM2.isComputable_of_eval` does, and bounds the configurations by the clock.

This is the forward bridge. `TM2.Reverse.Transfer` supplies a direct reverse compiler and
polynomial-time equivalence, including explicit conversions for these word encodings.

## References

The source model and runtime convention are Mathlib's
`Mathlib.Computability.TuringMachine.Computable` and
`Mathlib.Computability.TuringMachine.StackTuringMachine`. This is a direct proof,
independent of the TM2-to-TM0 compiler in
[Complexitylib PR #72](https://github.com/SamuelSchlesinger/complexitylib/pull/72).
-/

@[expose] public section

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

namespace Turing.TM2

open MultiTapeTM ComputableInPolyTime

/-- A source clock may continue after halting without changing the result. -/
theorem stepTotal_of_step {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Stmt Γ Λ σ) (cfg : Cfg Γ Λ σ) :
    stepTotal M cfg = (step M cfg).getD cfg := by
  cases cfg with | mk label v store => cases label <;> rfl

private theorem iterate_bind_none {α : Type} (f : α → Option α) (n : ℕ) :
    (fun value : Option α => value.bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, Option.bind_none]

private theorem iterate_getD_of_bind {α : Type} (f : α → Option α) (n : ℕ) (a b : α)
    (h : (fun value : Option α => value.bind f)^[n] (some a) = some b) :
    (fun value => (f value).getD value)^[n] a = b := by
  induction n generalizing a with
  | zero => exact Option.some.inj h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    rw [Function.iterate_succ_apply]
    cases hf : f a with
    | none => rw [hf, iterate_bind_none] at h; contradiction
    | some c => simpa only [hf, Option.getD_some] using ih c (by simpa only [hf] using h)

/-- Bounded partial execution to a halted configuration agrees with the padded total clock. -/
theorem iterate_stepTotal_of_evals (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (time : ℕ)
    (h : TM2OutputsInTime tm input (some output) time) :
    (stepTotal tm.m)^[time] (initList tm input) = haltList tm output := by
  change StateTransition.EvalsToInTime tm.step (initList tm input)
    (some (haltList tm output)) time at h
  have hexact : (stepTotal tm.m)^[h.steps] (initList tm input) = haltList tm output := by
    rw [show stepTotal tm.m = (fun cfg => (tm.step cfg).getD cfg) from
      funext (stepTotal_of_step tm.m)]
    exact iterate_getD_of_bind tm.step h.steps _ _ h.evals_in_steps
  have hhalt : stepTotal tm.m (haltList tm output) = haltList tm output := rfl
  rw [← Nat.sub_add_cancel h.steps_le_m]
  exact (Function.iterate_add_apply (stepTotal tm.m) _ _ _).trans
    ((congrArg ((stepTotal tm.m)^[time - h.steps]) hexact).trans
      (Function.iterate_fixed hhalt _))

/-- Initialization copies the source input and supplies empty auxiliary stacks. -/
theorem initList_polyTime (tm : FinTM2) [∀ k, Finite (tm.Γ k)] :
    ComputableInPolyTime (initList tm) (encList (encFinite (tm.Γ tm.k₀))) encCfg := by
  apply cfg_mk (const (some tm.main)) (const tm.initialState)
  apply dpi
  intro k
  by_cases hk : k = tm.k₀
  · subst k
    simpa [initList] using
      (id' : ComputableInPolyTime id
        (encList (encFinite (tm.Γ tm.k₀))) (encList (encFinite (tm.Γ tm.k₀))))
  · simpa [initList, hk] using
      (const (encIn := encList (encFinite (tm.Γ tm.k₀)))
        (encOut := encList (encFinite (tm.Γ k))) [])

/-- The configuration after `p.eval input.length` padded source steps from `initList tm input` is
polynomial-time computable from the input word, when every stack alphabet is finite. -/
theorem run_polyTime (tm : FinTM2) [∀ k, Finite (tm.Γ k)] (p : Polynomial ℕ) :
    ComputableInPolyTime
      (fun input => (stepTotal tm.m)^[p.eval input.length] (initList tm input))
      (encList (encFinite (tm.Γ tm.k₀))) encCfg := by
  have hlength := length_list (encFinite (tm.Γ tm.k₀))
  have hcount := (unary_eval p).comp hlength
  obtain ⟨C, hC⟩ := stepTotal_stack_bound tm.m
  obtain ⟨A, hA⟩ := length_encCfg_le (Γ := tm.Γ) (Λ := tm.Λ) (σ := tm.σ)
  apply iterate hcount (initList_polyTime tm) (stepTotal_polyTime tm.m)
    (bound := fun input => A * (input.length + C * p.eval input.length + 1)) (by growth_poly)
  intro input i hi
  exact hA _ _ fun k => (iterate_stepTotal_stack_le tm hC input i k).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left C hi) _)

section HaltRound

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {M : Λ → Stmt Γ Λ σ}

/-- One round of the native loop: advance an unhalted configuration, and stop after a halted
one. -/
def haltRound (M : Λ → Stmt Γ Λ σ) (o : Option (Cfg Γ Λ σ)) : Option (Cfg Γ Λ σ) :=
  o.elim none fun c => if c.l.isSome then some (stepTotal M c) else none

theorem haltRound_polyTime [Fintype K] [Finite Λ] [Finite σ] [∀ k, Finite (Γ k)] :
    ComputableInPolyTime (haltRound M) (encSilentOption encCfg) (encSilentOption encCfg) := by
  refine optionElimWithInput (body := fun _ c => if c.l.isSome then some (stepTotal M c) else none)
    id' (const none) ?_
  have hc := snd (encSilentOption (encCfg (Γ := Γ) (Λ := Λ) (σ := σ)))
    (encCfg (Γ := Γ) (Λ := Λ) (σ := σ))
  exact ite' (encC := encBool) ((of_finite Option.isSome).comp (cfg_label.comp hc))
    ((optionSome encCfg).comp ((stepTotal_polyTime M).comp hc)) (const none)

/-- Along a run through unhalted configurations, the native loop follows the padded run. -/
theorem iterate_haltRound {a : Cfg Γ Λ σ} {T : ℕ}
    (hlt : ∀ n < T, ((stepTotal M)^[n] a).l.isSome) :
    ∀ n ≤ T, (haltRound M)^[n] (some a) = some ((stepTotal M)^[n] a) := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
    simp [haltRound, hlt n (by omega)]

end HaltRound

/-- An exact partial run of `s` steps passes only through unhalted configurations, and agrees
with the padded total run. -/
private theorem iterate_stepTotal_of_bind (tm : FinTM2) {a b : Cfg tm.Γ tm.Λ tm.σ} {s : ℕ}
    (h : (fun value : Option _ => value.bind (step tm.m))^[s] (some a) = some b) :
    (stepTotal tm.m)^[s] a = b ∧ ∀ n < s, ((stepTotal tm.m)^[n] a).l.isSome := by
  induction s generalizing a with
  | zero => exact ⟨Option.some.inj h, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ s ih =>
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    cases hs : step tm.m a with
    | none => rw [hs, iterate_bind_none] at h; contradiction
    | some a' =>
      obtain ⟨h1, h2⟩ := ih (by simpa only [hs] using h)
      have hstep : stepTotal tm.m a = a' := by rw [stepTotal_of_step, hs, Option.getD_some]
      have hl : a.l.isSome := by
        rcases a with ⟨_ | _, _, _⟩
        · simp [step] at hs
        · rfl
      refine ⟨by rw [Function.iterate_succ_apply, hstep, h1], fun n hn => ?_⟩
      cases n with
      | zero => exact hl
      | succ n => rw [Function.iterate_succ_apply, hstep]; exact h2 n (by omega)

/-- **General-clock bridge.** A Mathlib `FinTM2` with finite stack alphabets, started on a word
computed in polynomial time from the instance and halting within `T a` steps with an output stack
that a polynomial-time `read` turns into `encOut (f a)`, gives a CSLib binary multi-tape machine
computing `f` within time and space polynomial in `T a + |encIn a|`. The clock `T` need not be
polynomial or computable. -/
theorem computableInTimeAndSpace_of_outputsInTime (tm : FinTM2) [∀ k, Finite (tm.Γ k)]
    {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    {inp : α → List (tm.Γ tm.k₀)} {read : List (tm.Γ tm.k₁) → List Bool}
    (hinp : ComputableInPolyTime inp encIn (encList (encFinite (tm.Γ tm.k₀))))
    (hread : ComputableInPolyTime read (encList (encFinite (tm.Γ tm.k₁))) encBits)
    (T : α → ℕ)
    (h : ∀ a, ∃ out, read out = encOut (f a) ∧
      Nonempty (TM2OutputsInTime tm (inp a) (some out) (T a))) :
    ∃ c d : ℕ, ComputableInTimeAndSpace f encIn encOut
      (fun a => c * (T a + (encIn a).length + 1) ^ d)
      (fun a => c * (T a + (encIn a).length + 1) ^ d) := by
  choose out hout hev using h
  let ev := fun a => (hev a).some
  have hrun (a : α) := iterate_stepTotal_of_bind tm (b := haltList tm (out a))
    (ev a).evals_in_steps
  have hiter (a : α) := iterate_haltRound (M := tm.m) (hrun a).2
  let start : α → Cfg tm.Γ tm.Λ tm.σ := fun a => initList tm (inp a)
  let fin : Option (Cfg tm.Γ tm.Λ tm.σ) → List Bool :=
    fun o => (o.map fun c => read (c.stk tm.k₁)).getD []
  have hfin : ComputableInPolyTime fin (encSilentOption encCfg) encBits :=
    optionGetDWithInput (optionMapWithInput
      (f := fun _ (c : Cfg tm.Γ tm.Λ tm.σ) => read (c.stk tm.k₁)) id'
      ((hread.comp ((dpi_apply (fun k => encList (encFinite (tm.Γ k))) tm.k₁).comp
        cfg_stacks)).comp (snd _ _))) (const [])
  -- configurations within the clock have size polynomial in `X a = T a + |encIn a| + 1`
  obtain ⟨Cs, hCs⟩ := stepTotal_stack_bound tm.m
  obtain ⟨A, hA⟩ := length_encCfg_le (Γ := tm.Γ) (Λ := tm.Λ) (σ := tm.σ)
  obtain ⟨P, j, hP⟩ := (polyBounded_length hinp).exists_le
  obtain ⟨X, hXd⟩ : ∃ X : α → ℕ, ∀ a, X a = T a + (encIn a).length + 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℕ, B = A * P + A * Cs + A + 1 := ⟨_, rfl⟩
  have hX (a : α) : 1 ≤ X a ^ j := Nat.one_le_pow _ _ (by rw [hXd]; omega)
  have hlen (a : α) : ∀ n ≤ (ev a).steps,
      (encSilentOption encCfg ((haltRound tm.m)^[n] (some (start a)))).length ≤
        B * X a ^ (j + 1) := by
    intro n hn
    rw [hiter a n hn, encSilentOption_some, List.length_cons]
    have hstk := fun k => (iterate_stepTotal_stack_le tm hCs (inp a) n k).trans
      (Nat.add_le_add (length_le_length_encList (encFinite (tm.Γ tm.k₀)) (inp a))
        (Nat.mul_le_mul_left Cs (hn.trans (ev a).steps_le_m)))
    have hXa := hXd a
    have hP' : (encList (encFinite (tm.Γ tm.k₀)) (inp a)).length ≤ P * X a ^ j :=
      (hP a).trans (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by omega) j))
    have hXj : X a ^ (j + 1) = X a ^ j * X a := pow_succ _ _
    have hT : T a ≤ X a ^ j * X a := le_trans (by omega) (Nat.le_mul_of_pos_left _ (hX a))
    have hZ : 1 ≤ X a ^ j * X a := by have := hX a; nlinarith
    have hL : (encList (encFinite (tm.Γ tm.k₀)) (inp a)).length ≤ P * (X a ^ j * X a) :=
      hP'.trans (Nat.mul_le_mul_left P (Nat.le_mul_of_pos_right _ (by omega)))
    have h1 : (encList (encFinite (tm.Γ tm.k₀)) (inp a)).length + Cs * T a + 1 ≤
        (P + Cs + 1) * (X a ^ j * X a) := by nlinarith [Nat.mul_le_mul_left Cs hT]
    have h2 := (hA _ _ hstk).trans (Nat.mul_le_mul_left A h1)
    rw [hXj, hBd]
    nlinarith
  obtain ⟨c, d, hc⟩ := exists_computableInTimeAndSpace_iterateWhile
    (init := fun a => some (start a)) (step := haltRound tm.m) (fin := fin)
    ((optionSome encCfg).comp ((initList_polyTime tm).comp hinp)) haltRound_polyTime hfin
    (r := fun a => (ev a).steps) hlen (fun a n hn => by rw [hiter a (n + 1) hn]; simp)
    (fun a => by
      rw [Function.iterate_succ_apply', hiter a _ le_rfl, (hrun a).1]
      simp [haltRound, haltList])
  have hf : ComputableInTimeAndSpace f encIn encOut
      (fun a => c * ((ev a).steps + 1) * (B * X a ^ (j + 1) + (encIn a).length + 1) ^ d)
      (fun a => c * (B * X a ^ (j + 1) + (encIn a).length + 1) ^ d) := by
    have hval (a : α) : fin ((haltRound tm.m)^[(ev a).steps] (some (start a))) = encOut (f a) := by
      rw [hiter a _ le_rfl, (hrun a).1]
      simp [fin, haltList, hout a]
    obtain ⟨k, State, hState, M', hM⟩ := hc
    exact ⟨k, State, hState, M', fun a => by simpa only [hval a, encBits_apply] using hM a⟩
  refine ⟨c * (B + 1) ^ d, (j + 1) * d + 1,
    ComputableInTimeAndSpace.mono hf (fun a => ?_) (fun a => ?_)⟩
  all_goals
    have hXa := hXd a
    rw [← hXa]
    have hN : B * X a ^ (j + 1) + (encIn a).length + 1 ≤ (B + 1) * X a ^ (j + 1) := by
      have : X a ≤ X a ^ (j + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ X a) (Nat.succ_le_succ (Nat.zero_le j))
      nlinarith
    have hpow := Nat.pow_le_pow_left hN d
    rw [mul_pow, ← pow_mul] at hpow
  · have hs : (ev a).steps + 1 ≤ X a := by have := (ev a).steps_le_m; omega
    calc c * ((ev a).steps + 1) * (B * X a ^ (j + 1) + (encIn a).length + 1) ^ d
        ≤ c * X a * ((B + 1) ^ d * X a ^ ((j + 1) * d)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c hs) hpow
      _ = c * (B + 1) ^ d * X a ^ ((j + 1) * d + 1) := by ring
  · calc c * (B * X a ^ (j + 1) + (encIn a).length + 1) ^ d
        ≤ c * ((B + 1) ^ d * X a ^ ((j + 1) * d)) := Nat.mul_le_mul_left c hpow
      _ ≤ c * (B + 1) ^ d * X a ^ ((j + 1) * d + 1) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

/-- **General-clock bridge for Boolean answers.** A `FinTM2` that reads the bits of `enc a` through
`ein` and halts within `T a` steps with the single output symbol `eout (g a)` gives a CSLib
computation of `g` within time and space polynomial in `T a + |enc a|`. -/
theorem computableInTimeAndSpace_bool_of_outputsInTime {α : Type} (enc : α ↪ List Bool)
    (tm : FinTM2) [∀ k, Finite (tm.Γ k)]
    (ein : Bool → tm.Γ tm.k₀) (eout : Bool → tm.Γ tm.k₁) (heout : Function.Injective eout)
    (g : α → Bool) (T : α → ℕ)
    (h : ∀ a, Nonempty (TM2OutputsInTime tm ((enc a).map ein) (some [eout (g a)]) (T a))) :
    ∃ c d : ℕ, ComputableInTimeAndSpace g enc encBool
      (fun a => c * (T a + (enc a).length + 1) ^ d)
      (fun a => c * (T a + (enc a).length + 1) ^ d) := by
  classical
  let dec : tm.Γ tm.k₁ → Bool := fun x => decide (x = eout true)
  have hinp : ComputableInPolyTime (fun a => (enc a).map ein) enc
      (encList (encFinite (tm.Γ tm.k₀))) :=
    (map (of_finite ein (encIn := encBool))).comp
      (bitsToList.comp (of_eq (encOut := encBits) fun _ => rfl))
  have hread : ComputableInPolyTime (fun o => o.map dec) (encList (encFinite (tm.Γ tm.k₁)))
      encBits := listToBits.comp (map (of_finite dec (encOut := encBool)))
  refine computableInTimeAndSpace_of_outputsInTime tm hinp hread T fun a => ⟨[eout (g a)], ?_, h a⟩
  have : dec (eout (g a)) = g a := by
    cases hg : g a
    · simp only [dec, decide_eq_false_iff_not]
      exact fun he => Bool.false_ne_true (heout he)
    · simp [dec]
  simp [this]

end Turing.TM2

namespace Turing.TM2ComputableInPolyTime

open MultiTapeTM MultiTapeTM.ComputableInPolyTime

/-- A finite-alphabet Mathlib certificate gives CSLib polynomial-time computation under
the standard binary encodings of its input and output words. -/
theorem computableInPolyTime_encList {α β αΓ βΓ : Type} [Finite αΓ]
    {encA : αΓ ↪ List Bool} {encB : βΓ ↪ List Bool}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) [∀ k, Finite (h.tm.Γ k)]
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    ComputableInPolyTime f
      ((⟨ea, ha⟩ : α ↪ List αΓ).trans (encList encA))
      ((⟨eb, hb⟩ : β ↪ List βΓ).trans (encList encB)) := by
  have hinput : ComputableInPolyTime ea
      ((⟨ea, ha⟩ : α ↪ List αΓ).trans (encList encA))
      (encList encA) := of_eq fun _ => rfl
  have hrun := (TM2.run_polyTime h.tm h.time).comp
    ((map (of_finite h.inputAlphabet.symm (encOut := encFinite (h.tm.Γ h.tm.k₀)))).comp hinput)
  have hword := (map (of_finite h.outputAlphabet (encOut := encB))).comp
    ((dpi_apply (fun k => encList (encFinite (h.tm.Γ k))) h.tm.k₁).comp
      (TM2.cfg_stacks.comp hrun))
  refine hword.of_enc_eq fun a => ?_
  have heval := TM2.iterate_stepTotal_of_evals h.tm _ _ _ (h.outputsFun a)
  simp only [Equiv.invFun_as_coe] at heval
  dsimp only [Function.comp_def, Function.Embedding.trans_apply]
  simp [List.length_map, heval, haltList]

end Turing.TM2ComputableInPolyTime
