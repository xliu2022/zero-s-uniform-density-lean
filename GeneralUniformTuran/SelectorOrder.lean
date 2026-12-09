/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ConsecutiveSelector
public import Mathlib.Order.PiLex
public import Mathlib.Order.Sigma

/-!
# Order preservation in the consecutive-position selector

Parts are consecutive, and each word power has its lexicographic order. The
first variable coordinate of a combinatorial line preserves the order inside
each part; part indices preserve the order between parts. Hence the already
constructed injective vertex map is an actual order embedding.
-/

@[expose] public section

namespace GeneralUniformTuran.ConsecutiveSelector

open Finset Combinatorics
open scoped Classical

noncomputable section

variable {r m : ℕ} {A : Type*} {V : Fin r → Type*}

theorem linePartEmbedding_lex_lt [∀ i, LT (V i)]
    (x : A → ∀ i, V i) (l : Line A (Fin m)) (i : Fin r)
    {v v' : V i} (hv : v < v') :
    Pi.Lex (· < ·) (· < ·) (linePartEmbedding x l i v) (linePartEmbedding x l i v') := by
  let D : Finset (Fin m) := Finset.univ.filter (fun j => l.idxFun j = none)
  have hD : D.Nonempty := by
    obtain ⟨j, hj⟩ := l.proper
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ := D.min' hD
  have hj₀ : l.idxFun j₀ = none := (Finset.mem_filter.mp (Finset.min'_mem D hD)).2
  refine ⟨j₀, ?_, ?_⟩
  · intro j hj
    have hfixed : l.idxFun j ≠ none := by
      intro hnone
      have hle : j₀ ≤ j := Finset.min'_le D j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩)
      exact (not_lt_of_ge hle) hj
    cases hcoord : l.idxFun j with
    | none => exact False.elim (hfixed hcoord)
    | some a => simp [linePartEmbedding, hcoord]
  · simpa [linePartEmbedding, hj₀] using hv

/-- Source vertices with consecutive parts. -/
abbrev OrderedSource (V : Fin r → Type*) := _root_.Lex (Σ i, V i)

/-- The host has consecutive parts, each ordered lexicographically. -/
abbrev OrderedHost (V : Fin r → Type*) (m : ℕ) :=
  _root_.Lex (Σ i, _root_.Lex (Fin m → V i))

theorem lineVertexEmbedding_strictMono [∀ i, LinearOrder (V i)]
    (x : A → ∀ i, V i) (l : Line A (Fin m)) :
    StrictMono (α := OrderedSource V) (β := OrderedHost V m)
      (fun v => lineVertexEmbedding x l v) := by
  intro v v' h
  change Sigma.Lex (· < ·) (fun i => (· < · : V i → V i → Prop)) v v' at h
  change Sigma.Lex (· < ·)
    (fun i => Pi.Lex (· < ·) (fun {_j : Fin m} (u v : V i) => u < v))
    (lineVertexEmbedding x l v) (lineVertexEmbedding x l v')
  cases h with
  | left a b hab => exact Sigma.Lex.left _ _ hab
  | right a b hab =>
    exact Sigma.Lex.right _ _ (linePartEmbedding_lex_lt x l _ hab)

/-- A bundled increasing embedding, with the same underlying map used for
the actual edge-copy and all face-color identities. -/
def lineOrderEmbedding [∀ i, LinearOrder (V i)]
    (x : A → ∀ i, V i) (l : Line A (Fin m)) :
    OrderedSource V ↪o OrderedHost V m :=
  OrderEmbedding.ofStrictMono (α := OrderedSource V) (β := OrderedHost V m)
    (fun v => lineVertexEmbedding x l v)
    (lineVertexEmbedding_strictMono x l)

@[simp] theorem lineOrderEmbedding_apply [∀ i, LinearOrder (V i)]
    (x : A → ∀ i, V i) (l : Line A (Fin m)) (v : OrderedSource V) :
    lineOrderEmbedding x l v = lineVertexEmbedding x l v := rfl

end

end GeneralUniformTuran.ConsecutiveSelector
