/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.BigOperators

/-!
# Divisibility of proper colorings by an edge

If `G` has an edge, the proper `k`-colorings are equidistributed among the `k (k - 1)` ordered
pairs of distinct colors on that edge: relabeling colors by a permutation of `Fin k` that carries
one ordered pair to another is a bijection of fibers. Consequently `k (k - 1)` divides
`Fintype.card (G.Coloring (Fin k))`. For `k = 0` and `k = 1` the count is `0`, and every natural
number divides `0`.

## Main results

* `SimpleGraph.card_coloring_fin_dvd_mul_sub`: `k (k - 1)` divides the number of proper
  `k`-colorings whenever `G` has an edge.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private def recolor {k : ℕ} (σ : Fin k ≃ Fin k) (C : G.Coloring (Fin k)) : G.Coloring (Fin k) :=
  Coloring.mk (fun x => σ (C x)) fun {_ _} h => σ.injective.ne (C.valid h)

private lemma recolor_apply {k : ℕ} (σ : Fin k ≃ Fin k) (C : G.Coloring (Fin k)) (x : V) :
    recolor σ C x = σ (C x) := rfl

private lemma recolor_symm {k : ℕ} (σ : Fin k ≃ Fin k) (C : G.Coloring (Fin k)) :
    recolor σ.symm (recolor σ C) = C := by
  ext x
  simp [recolor_apply]

/-- Swap colors so that the ordered pair `(a, b)` is sent to `(c, d)`. -/
private def colorPerm {k : ℕ} (a b c d : Fin k) : Fin k ≃ Fin k :=
  (Equiv.swap a c).trans (Equiv.swap ((Equiv.swap a c) b) d)

private lemma colorPerm_right {k : ℕ} (a b c d : Fin k) : colorPerm a b c d b = d := by
  simp [colorPerm, Equiv.trans_apply, Equiv.swap_apply_left]

private lemma swap_ne_right {k : ℕ} {a b c : Fin k} (hab : a ≠ b) : Equiv.swap a c b ≠ c := by
  rw [Equiv.swap_apply_def]
  split_ifs with hba hbc
  · exact False.elim (hab hba.symm)
  · intro h
    exact hab (h.trans hbc.symm)
  · exact hbc

private lemma colorPerm_left {k : ℕ} {a b c d : Fin k} (hab : a ≠ b) (hcd : c ≠ d) :
    colorPerm a b c d a = c := by
  have hfix : Equiv.swap ((Equiv.swap a c) b) d c = c :=
    Equiv.swap_apply_of_ne_of_ne (swap_ne_right hab).symm hcd
  simpa [colorPerm, Equiv.trans_apply, Equiv.swap_apply_left] using hfix

private def pairFiber {k : ℕ} {u v : V} (p q : Fin k) :=
  {C : G.Coloring (Fin k) // C u = p ∧ C v = q}

private def pairFiberEquiv {k : ℕ} {u v : V} {a b c d : Fin k} (hab : a ≠ b) (hcd : c ≠ d) :
    pairFiber (G := G) (u := u) (v := v) a b ≃
      pairFiber (G := G) (u := u) (v := v) c d :=
  let σ := colorPerm a b c d
  { toFun := fun C => ⟨recolor σ C.val, by
      refine ⟨?_, ?_⟩
      · rw [recolor_apply, C.property.left, colorPerm_left hab hcd]
      · rw [recolor_apply, C.property.right, colorPerm_right]⟩
    invFun := fun C => ⟨recolor σ.symm C.val, by
      refine ⟨?_, ?_⟩
      · rw [recolor_apply, C.property.left, ← colorPerm_left hab hcd, Equiv.symm_apply_apply]
      · rw [recolor_apply, C.property.right, ← colorPerm_right a b c d, Equiv.symm_apply_apply]⟩
    left_inv := fun C => Subtype.ext (recolor_symm σ C.val)
    right_inv := fun C => Subtype.ext (recolor_symm σ.symm C.val) }

private lemma card_diag (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.fst = p.snd} = k := by
  classical
  let f : Fin k → {p : Fin k × Fin k // p.fst = p.snd} := fun i => ⟨(i, i), rfl⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      exact congrArg (fun p => p.val.fst) hij
    · intro p
      refine ⟨p.val.fst, ?_⟩
      apply Subtype.ext
      exact Prod.ext rfl p.property
  calc
    Fintype.card {p : Fin k × Fin k // p.fst = p.snd}
      = Fintype.card (Fin k) := (Fintype.card_congr (Equiv.ofBijective f hbij)).symm
    _ = k := Fintype.card_fin k

private lemma card_colorPairs (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 ≠ p.2} = k * (k - 1) := by
  classical
  have hcompl := Fintype.card_subtype_compl (fun p : Fin k × Fin k => p.1 = p.2)
  rw [hcompl, Fintype.card_prod, Fintype.card_fin, card_diag]
  exact (Nat.mul_sub_one k k).symm

/-- If `G` has an edge, then `k (k - 1)` divides the number of proper `k`-colorings.

The fibers of `C ↦ (C u, C v)` over the `k (k - 1)` ordered pairs of distinct colors are in
bijection by color permutation, so they have equal size. For `k < 2` an edge admits no proper
coloring, the count is `0`, and `k (k - 1) ∣ 0`. -/
theorem card_coloring_fin_dvd_mul_sub {u v : V} [Fintype V] (huv : G.Adj u v) (k : ℕ) :
    k * (k - 1) ∣ Fintype.card (G.Coloring (Fin k)) := by
  classical
  match k with
  | 0 =>
    have h0 : Fintype.card (G.Coloring (Fin 0)) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun C => (C u).elim0⟩
    rw [h0]
  | 1 =>
    have h0 : Fintype.card (G.Coloring (Fin 1)) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun C => (C.valid huv) (Subsingleton.elim (C u) (C v))⟩
    rw [h0]
  | n + 2 =>
    let P := {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2}
    let φ : G.Coloring (Fin (n + 2)) → P := fun C => ⟨(C u, C v), C.valid huv⟩
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv φ), Fintype.card_sigma]
    let p0 : P := ⟨(0, 1), Fin.zero_ne_one⟩
    have hfiber : ∀ p : P, Fintype.card {C // φ C = p} = Fintype.card {C // φ C = p0} := by
      intro p
      let e₁ : {C // φ C = p} ≃
          pairFiber (G := G) (u := u) (v := v) p.val.fst p.val.snd :=
        { toFun := fun C => ⟨C.val, by
            have h := congrArg Subtype.val C.property
            exact Prod.ext_iff.mp h⟩
          invFun := fun C => ⟨C.val, Subtype.ext (Prod.ext C.property.left C.property.right)⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
      let e₀ : {C // φ C = p0} ≃ pairFiber (G := G) (u := u) (v := v) 0 1 :=
        { toFun := fun C => ⟨C.val, by
            have h := congrArg Subtype.val C.property
            exact Prod.ext_iff.mp h⟩
          invFun := fun C => ⟨C.val, Subtype.ext (Prod.ext C.property.left C.property.right)⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
      exact Fintype.card_congr ((e₁.trans (pairFiberEquiv p.property p0.property)).trans e₀.symm)
    rw [Finset.sum_congr rfl fun p _ => hfiber p, Finset.sum_const, Finset.card_univ,
      card_colorPairs]
    exact dvd_mul_right _ _

end SimpleGraph
