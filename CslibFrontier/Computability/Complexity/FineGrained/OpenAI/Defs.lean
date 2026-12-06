/-
Copyright (c) 2026 OpenAI, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Daniel M. Borkhus
-/

module
-- upstream: local-only (verbatim pinned external statement)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Finset.Sort

/-!
# OpenAI's multitape Weak ETH statement, verbatim

This module reproduces, unchanged, the definitions of the multitape Weak Exponential Time
Hypothesis from [OpenAI2026MultitapeWeakETH]: lines 19–175 of
[`lean/ComparatorChallenges/MultitapeWeakETH.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean)
at openai/math revision `3344da59991ed94f9ba711217b29c1d760badfa6` (file SHA-256
`b7725b815629c3b275a85988081beb1810016e9334e92b689af5c36e9f3267a3`), Copyright OpenAI, Apache
License 2.0. The declarations keep their namespaces `OAI.*` and names, so that a statement about
`OAI.Computability.MultitapeWeakETH.WeakETH` here is literally about OpenAI's definition.

The only change inside the excerpt is a closing `end OAI.Computability`, added because the excerpt
stops before the source closes that namespace. Docstrings for the excerpt's declarations are
attached after it with `add_decl_doc`, leaving the excerpt itself unchanged. Outside the excerpt,
the source's `import Mathlib` is replaced by the three Mathlib modules the definitions use, and the
declarations are public and exposed so that the equivalence proofs can unfold them. The rest of the
source file (the integer-multiplication statements) is not reproduced.

## Main definitions

* `OAI.DepthThreeLowerBound.FiniteMultiTapeMachine`, `OAI.DepthThreeLowerBound.MultiTapeHaltsIn`:
  OpenAI's finite multitape machines and their halting within a step bound.
* `OAI.Algorithms.SubexponentialSAT.SAT.CNF`, `OAI.Algorithms.SubexponentialSAT.Encoding.encodeCNF`:
  CNF formulas over `Fin v` as finite sets of finite sets of literals, and their binary encoding.
* `OAI.Computability.MultitapeWeakETH.WeakETH`: no power saving in the variable count for 3-SAT.

## References

* [OpenAI2026MultitapeWeakETH]
-/

@[expose] public section

namespace OAI.DepthThreeLowerBound

universe uS uK uGamma uQ

def runSteps {S : Type uS} (step : S → Option S) (n : ℕ) (c : Option S) : Option S :=
  (fun oc => oc.bind step)^[n] c

inductive HeadMove
  | left
  | stay
  | right

def HeadMove.apply {Γ : Type uGamma} [Inhabited Γ] : HeadMove → Turing.Tape Γ → Turing.Tape Γ
  | .left, t => t.move Turing.Dir.left
  | .stay, t => t
  | .right, t => t.move Turing.Dir.right

structure MultiTapeCfg (K : Type uK) (Γ : Type uGamma) (Q : Type uQ) [Inhabited Γ] where
  q : Q
  tapes : K → Turing.Tape Γ

abbrev MultiTapeCode (K : Type uK) (Γ : Type uGamma) (Q : Type uQ) :=
  Q → (K → Γ) → Option (Q × (K → Γ) × (K → HeadMove))

def multiTapeUpdate {K : Type uK} {Γ : Type uGamma} {Q : Type uQ} [Inhabited Γ]
    (c : MultiTapeCfg K Γ Q) (q : Q) (writes : K → Γ) (moves : K → HeadMove) :
    MultiTapeCfg K Γ Q :=
  ⟨q, fun k => (moves k).apply ((c.tapes k).write (writes k))⟩

def multiTapeStep {K : Type uK} {Γ : Type uGamma} {Q : Type uQ} [Inhabited Γ]
    (code : MultiTapeCode K Γ Q) (c : MultiTapeCfg K Γ Q) : Option (MultiTapeCfg K Γ Q) :=
  (code c.q (fun k => (c.tapes k).head)).map fun out =>
    multiTapeUpdate c out.1 out.2.1 out.2.2

structure FiniteMultiTapeMachine where
  K : Type
  [tapeFinite : Fintype K]
  [tapeDecidableEq : DecidableEq K]
  inputTape : K
  Γ : Type
  [alphabetInhabited : Inhabited Γ]
  [alphabetFinite : Fintype Γ]
  Q : Type
  [stateFinite : Fintype Q]
  initialState : Q
  inputSymbol : Bool → Γ
  input_injective : Function.Injective inputSymbol
  input_ne_blank : ∀ b, inputSymbol b ≠ default
  code : MultiTapeCode K Γ Q
  accept : Q → Bool

attribute [instance] FiniteMultiTapeMachine.tapeFinite
  FiniteMultiTapeMachine.tapeDecidableEq FiniteMultiTapeMachine.alphabetInhabited
  FiniteMultiTapeMachine.alphabetFinite FiniteMultiTapeMachine.stateFinite

namespace FiniteMultiTapeMachine

abbrev Cfg (M : FiniteMultiTapeMachine) := MultiTapeCfg M.K M.Γ M.Q

abbrev step (M : FiniteMultiTapeMachine) : M.Cfg → Option M.Cfg :=
  multiTapeStep M.code

def init (M : FiniteMultiTapeMachine) (input : List Bool) : M.Cfg :=
  ⟨M.initialState, fun k =>
    if k = M.inputTape then Turing.Tape.mk₁ (input.map M.inputSymbol)
    else Turing.Tape.mk₁ []⟩

end FiniteMultiTapeMachine

def MultiTapeHaltsIn (M : FiniteMultiTapeMachine) (input : List Bool)
    (output : Bool) (time : ℕ) : Prop :=
  ∃ k ≤ time, ∃ c : M.Cfg,
    runSteps M.step k (some (M.init input)) = some c ∧
    M.step c = none ∧ M.accept c.q = output

end OAI.DepthThreeLowerBound

namespace OAI.Algorithms.SubexponentialSAT.SAT

universe u

abbrev Assignment (V : Type u) := V → Bool

structure Literal (V : Type u) where
  «variable» : V
  positive : Bool
  deriving DecidableEq

abbrev Clause (V : Type u) := Finset (Literal V)
abbrev CNF (V : Type u) := Finset (Clause V)

variable {V : Type u}

def Literal.eval (a : Assignment V) (l : Literal V) : Bool :=
  a l.variable == l.positive

variable [DecidableEq V]

def Clause.eval (a : Assignment V) (C : Clause V) : Bool :=
  decide (∃ l ∈ C, l.eval a = true)

def CNF.eval (a : Assignment V) (F : CNF V) : Bool :=
  decide (∀ C ∈ F, C.eval a = true)

def Satisfiable (F : CNF V) : Prop := ∃ a : Assignment V, F.eval a = true

def WidthAtMost (k : ℕ) (F : CNF V) : Prop := ∀ C ∈ F, C.card ≤ k

end OAI.Algorithms.SubexponentialSAT.SAT

namespace OAI.Algorithms.SubexponentialSAT.Encoding

def encodeNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

def frame (bits : List Bool) : List Bool :=
  bits.foldr (fun b rest => true :: b :: rest) [false]

def encodeList {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: (frame (enc a) ++ encodeList enc as)

def literalCode {n : ℕ} (l : SAT.Literal (Fin n)) : ℕ :=
  2 * l.variable.val + if l.positive then 1 else 0

def clauseNumbers {n : ℕ} (C : SAT.Clause (Fin n)) : List ℕ :=
  (C.image literalCode).sort (· ≤ ·)

def cnfNumbers {n : ℕ} (F : SAT.CNF (Fin n)) : List (List ℕ) :=
  (F.image clauseNumbers).sort (· ≤ ·)

def encodeCNFBody {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeList (encodeList encodeNat) (cnfNumbers F)

def encodeCNF {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeNat n ++ encodeCNFBody F

end OAI.Algorithms.SubexponentialSAT.Encoding

namespace OAI.Computability

namespace MultitapeWeakETH

open OAI.DepthThreeLowerBound OAI.Algorithms.SubexponentialSAT

def PowerSavingDecision (answer : ∀ v, SAT.CNF (Fin v) → Bool) : Prop :=
  ∃ (η : ℝ) (C d : ℕ) (M : FiniteMultiTapeMachine), 0 < η ∧ η < 1 ∧
    ∀ v (formula : SAT.CNF (Fin v)), SAT.WidthAtMost 3 formula →
      ∃ t : ℕ, MultiTapeHaltsIn M (Encoding.encodeCNF formula) (answer v formula) t ∧
        (t : ℝ) ≤ (2 : ℝ) ^ (C * (v : ℝ) ^ (1 - η)) *
          (1 + v + (Encoding.encodeCNF formula).length : ℕ) ^ d

noncomputable def satAnswer (v : ℕ) (formula : SAT.CNF (Fin v)) : Bool := by
  classical exact decide (SAT.Satisfiable formula)

def WeakETH : Prop := ¬ PowerSavingDecision satAnswer

end MultitapeWeakETH

end OAI.Computability

/-! ### Docstrings

The excerpt above is reproduced without docstrings; they are attached here with `add_decl_doc`,
so that the excerpt itself stays verbatim. -/

/-- `n` steps of a partial step function `step`, starting from `c`: `none` once a step fails. -/
add_decl_doc OAI.DepthThreeLowerBound.runSteps

/-- A head move of a multitape machine: left, stay or right. -/
add_decl_doc OAI.DepthThreeLowerBound.HeadMove

/-- Moves a Mathlib tape according to a head move. -/
add_decl_doc OAI.DepthThreeLowerBound.HeadMove.apply

/-- A multitape configuration: a control state and one bidirectional tape per tape index. -/
add_decl_doc OAI.DepthThreeLowerBound.MultiTapeCfg

/-- The control state. -/
add_decl_doc OAI.DepthThreeLowerBound.MultiTapeCfg.q

/-- The tape of each tape index. -/
add_decl_doc OAI.DepthThreeLowerBound.MultiTapeCfg.tapes

/-- A multitape transition function: from the state and the symbols under all heads, either halt
(`none`) or give the next state, the symbol written on each tape and each head move. -/
add_decl_doc OAI.DepthThreeLowerBound.MultiTapeCode

/-- Writes `writes k` on each tape `k`, moves each head by `moves k` and enters state `q`. -/
add_decl_doc OAI.DepthThreeLowerBound.multiTapeUpdate

/-- One step of a multitape machine with transition function `code`: `none` when it halts. -/
add_decl_doc OAI.DepthThreeLowerBound.multiTapeStep

/-- A multitape Turing machine with finitely many tapes, tape symbols and states, a designated input
tape, an injective non-blank encoding of input bits and an accepting predicate on states. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine

/-- The tape indices. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine.K

/-- The tape holding the input. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine.inputTape

/-- The tape alphabet; its default element is the blank. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine.Γ

/-- The control states. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine.Q

/-- The initial control state. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine.initialState

/-- The tape symbol encoding each input bit. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine.inputSymbol

/-- The transition function. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine.code

/-- The output read off the halting state. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine.accept

/-- The configurations of a finite multitape machine. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine.Cfg

/-- One step of a finite multitape machine: `none` when it halts. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine.step

/-- The initial configuration on an input: the encoded input on the input tape, every other tape
blank, all heads on the first cell. -/
add_decl_doc OAI.DepthThreeLowerBound.FiniteMultiTapeMachine.init

/-- `M` halts on `input` within `time` steps with output `output`. -/
add_decl_doc OAI.DepthThreeLowerBound.MultiTapeHaltsIn

/-- A truth assignment to the variables `V`. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.SAT.Assignment

/-- A literal: a variable with a sign. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.SAT.Literal

/-- The variable of the literal. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.SAT.Literal.«variable»

/-- Whether the literal is the variable itself (`true`) or its negation (`false`). -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.SAT.Literal.positive

/-- A clause: a finite set of literals. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.SAT.Clause

/-- A CNF formula: a finite set of clauses. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.SAT.CNF

/-- The value of a literal under an assignment. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.SAT.Literal.eval

/-- The value of a clause under an assignment: some literal is true. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.SAT.Clause.eval

/-- The value of a CNF formula under an assignment: every clause is true. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.SAT.CNF.eval

/-- A CNF formula is satisfiable when some assignment makes it true. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.SAT.Satisfiable

/-- Every clause has at most `k` literals. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost

/-- The unary encoding of a natural number: `n` ones followed by a zero. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.Encoding.encodeNat

/-- A self-delimiting encoding of a bit string: each bit preceded by a one, then a final zero. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.Encoding.frame

/-- Encodes a list by framing the encoding of each element, with a one before each element and a
final zero. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.Encoding.encodeList

/-- The code of a literal over `Fin n`: twice its variable index, plus one if it is positive. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.Encoding.literalCode

/-- The sorted list of the codes of the literals of a clause. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.Encoding.clauseNumbers

/-- The sorted list of the code lists of the clauses of a CNF formula. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.Encoding.cnfNumbers

/-- The encoding of the clauses of a CNF formula. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.Encoding.encodeCNFBody

/-- The binary encoding of a CNF formula over `Fin n`: the variable count in unary, then the
clauses. -/
add_decl_doc OAI.Algorithms.SubexponentialSAT.Encoding.encodeCNF

/-- Some finite multitape machine computes `answer` on every 3-CNF formula with `v` variables within
`2 ^ (C v ^ (1 - η)) (1 + v + |encoding|) ^ d` steps, for some `0 < η < 1`: a power saving in the
variable count. -/
add_decl_doc OAI.Computability.MultitapeWeakETH.PowerSavingDecision

/-- The satisfiability of a CNF formula, as a Boolean. -/
add_decl_doc OAI.Computability.MultitapeWeakETH.satAnswer

/-- **The multitape Weak Exponential Time Hypothesis**: 3-SAT has no power-saving multitape
decision procedure. -/
add_decl_doc OAI.Computability.MultitapeWeakETH.WeakETH
