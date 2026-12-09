/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.SelectorFaceColors

/-!
# A finite colored partite Ramsey lemma

For a fixed finite nonempty set of edge colors, choose the word-power host
using the probability selector at marginal density `1 / card K`. For any
coloring of its edges, retain the edges of one uniformly random color. Every
edge then has exactly that marginal. A fixed combinatorial line has positive
probability of surviving, so one color contains its entire embedded partite
graph.

The resulting embedding is increasing and preserves all original face colors
up to any specified arity `Q`, including arities at least the graph rank. The
only compatibility assumption is that the coordinate faces of the source
edges have their prescribed common type. No Ramsey theorem is assumed.
-/

@[expose] public section

namespace GeneralUniformTuran.ConsecutiveSelector

open Finset Combinatorics UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

section ColorClasses

variable {r : ℕ} {W K : Type*} [Fintype W] [DecidableEq W]

/-- The actual uniform hypergraph formed by all edges of one color. -/
def colorClass (χ : Finset W → K) (c : K) : UHypergraph r W where
  edges := ((Finset.univ : Finset W).powersetCard r).filter (fun e => χ e = c)
  uniform := by
    intro e he
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

@[simp] theorem mem_colorClass (χ : Finset W → K) (c : K) (e : Finset W) :
    e ∈ (colorClass (r := r) χ c).edges ↔ e.card = r ∧ χ e = c := by
  simp [colorClass]

/-- A uniformly selected color retains every actual `r`-edge with exactly
probability `1 / card K`. -/
theorem prob_mem_colorClass [Fintype K] [Nonempty K]
    (χ : Finset W → K) (e : Finset W) (he : e.card = r) :
    (FinLaw.uniform K).prob (fun c => e ∈ (colorClass (r := r) χ c).edges) =
      1 / (Fintype.card K : ℝ) := by
  rw [FinLaw.prob_eq_expect, FinLaw.expect_uniform]
  simp [mem_colorClass, he, one_div]

end ColorClasses

variable {r m : ℕ} {A K : Type*} {V : Fin r → Type*}

/- Match the equality instances in the previously constructed partite graph.
Finiteness and the linear orders are additional structure on those vertices. -/
local instance (i : Fin r) : DecidableEq (V i) := Classical.decEq _

/-- At every dimension beyond the proved probability-selector threshold,
every edge coloring contains an increasing monochromatic copy preserving all
face colors through arity `Q`. The finite part types ensure a finite host. -/
theorem colored_partite_ramsey_at_dimension
    [Fintype A] [Nonempty A] [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    (x : A → ∀ i, V i) (Q : ℕ) (Colors : ℕ → Type*)
    (color : ∀ q, Finset (Σ i, V i) → Colors q)
    (base : ∀ q, Finset (Fin r) → Colors q) (fallback : ∀ q, Colors q)
    (hedge : ∀ q, 0 < q → q ≤ Q → ∀ a I, I.card = q →
      color q (edgeFace x a I) = base q I)
    (K : Type*) [Fintype K] [Nonempty K]
    (hm : SelectorDHJ.dimension (Fintype.card A) (1 / (Fintype.card K : ℝ)) ≤ m)
    (χ : Finset (Σ i, Fin m → V i) → K) :
    ∃ φ : OrderedSource V ↪o OrderedHost V m,
      (∀ v, (φ v).fst = v.fst) ∧
      (∀ q, 0 < q → q ≤ Q → ∀ F : Finset (Σ i, V i), F.card = q →
        liftedFaceColor (color q) (base q) (fallback q) (F.map φ.toEmbedding) = color q F) ∧
      ∃ c : K, ∀ e ∈ (partiteGraph x).edges, χ (e.map φ.toEmbedding) = c := by
  have hρ : 0 < 1 / (Fintype.card K : ℝ) := by positivity
  let μ := FinLaw.uniform K
  let X : K → UHypergraph r (Σ i, Fin m → V i) := colorClass χ
  have hmarginal (w : Fin m → A) : 1 / (Fintype.card K : ℝ) ≤
      μ.prob (fun c => w ∈ presentWords x (X c)) := by
    change 1 / (Fintype.card K : ℝ) ≤
      (FinLaw.uniform K).prob (fun c => w ∈ presentWords x (colorClass χ c))
    simp only [mem_presentWords]
    exact (prob_mem_colorClass χ (wordEdge x w) (card_wordEdge x w)).ge
  obtain ⟨l, hl⟩ := SelectorDHJ.exists_line_probability hρ hm μ
    (fun c => presentWords x (X c)) hmarginal
  have hpositive : 0 < μ.prob (fun c => ∀ a, l a ∈ presentWords x (X c)) :=
    (SelectorDHJ.lineProbability_pos _ _ hρ).trans_le hl
  have hex : ∃ c : K, ∀ a, l a ∈ presentWords x (X c) := by
    by_contra hnone
    have hzero : μ.prob (fun c => ∀ a, l a ∈ presentWords x (X c)) = 0 := by
      calc
        _ = μ.prob (fun _ => False) :=
          μ.prob_congr (fun c => iff_false_intro ((not_exists.mp hnone) c))
        _ = 0 := μ.prob_false
    exact (ne_of_gt hpositive) hzero
  obtain ⟨c, hc⟩ := hex
  refine ⟨lineOrderEmbedding x l, lineVertexEmbedding_part x l, ?_, c, ?_⟩
  · intro q hq hQ F hF
    exact liftedFaceColor_map_line x l (color q) (base q) (fallback q) q
      (hedge q hq hQ) F hF
  · intro e he
    have heX := (line_present_iff_copy x l (X c)).mp hc e he
    exact (mem_colorClass χ c (e.map (lineVertexEmbedding x l))).mp heX |>.2

/-- A fixed finite ordered face-colored host works for every coloring with
colors in `K`. Its dimension and face-color maps do not depend on that coloring. -/
theorem exists_colored_partite_ramsey
    [Fintype A] [Nonempty A] [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    (x : A → ∀ i, V i) (Q : ℕ) (Colors : ℕ → Type*)
    (color : ∀ q, Finset (Σ i, V i) → Colors q)
    (base : ∀ q, Finset (Fin r) → Colors q) (fallback : ∀ q, Colors q)
    (hedge : ∀ q, 0 < q → q ≤ Q → ∀ a I, I.card = q →
      color q (edgeFace x a I) = base q I)
    (K : Type*) [Fintype K] [Nonempty K] :
    ∃ m : ℕ, 0 < m ∧
      ∀ χ : Finset (Σ i, Fin m → V i) → K,
        ∃ φ : OrderedSource V ↪o OrderedHost V m,
          (∀ v, (φ v).fst = v.fst) ∧
          (∀ q, 0 < q → q ≤ Q → ∀ F : Finset (Σ i, V i), F.card = q →
            liftedFaceColor (color q) (base q) (fallback q) (F.map φ.toEmbedding) =
              color q F) ∧
          ∃ c : K, ∀ e ∈ (partiteGraph x).edges, χ (e.map φ.toEmbedding) = c := by
  refine ⟨SelectorDHJ.dimension (Fintype.card A) (1 / (Fintype.card K : ℝ)),
    SelectorDHJ.dimension_pos _ _, ?_⟩
  intro χ
  exact colored_partite_ramsey_at_dimension x Q Colors color base fallback hedge K le_rfl χ

/-- The proper-face version used for `r`-uniform hypergraphs. -/
theorem exists_proper_face_colored_partite_ramsey
    [Fintype A] [Nonempty A] [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    (x : A → ∀ i, V i) (Colors : ℕ → Type*)
    (color : ∀ q, Finset (Σ i, V i) → Colors q)
    (base : ∀ q, Finset (Fin r) → Colors q) (fallback : ∀ q, Colors q)
    (hedge : ∀ q, 0 < q → q < r → ∀ a I, I.card = q →
      color q (edgeFace x a I) = base q I)
    (K : Type*) [Fintype K] [Nonempty K] :
    ∃ m : ℕ, 0 < m ∧
      ∀ χ : Finset (Σ i, Fin m → V i) → K,
        ∃ φ : OrderedSource V ↪o OrderedHost V m,
          (∀ v, (φ v).fst = v.fst) ∧
          (∀ q, 0 < q → q < r → ∀ F : Finset (Σ i, V i), F.card = q →
            liftedFaceColor (color q) (base q) (fallback q) (F.map φ.toEmbedding) =
              color q F) ∧
          ∃ c : K, ∀ e ∈ (partiteGraph x).edges, χ (e.map φ.toEmbedding) = c := by
  obtain ⟨m, hm, h⟩ := exists_colored_partite_ramsey x (r - 1) Colors color base fallback
    (fun q hq hqr => hedge q hq (by omega)) K
  refine ⟨m, hm, ?_⟩
  intro χ
  obtain ⟨φ, hparts, hcolors, c, hc⟩ := h χ
  exact ⟨φ, hparts, fun q hq hqr => hcolors q hq (by omega), c, hc⟩

end

end GeneralUniformTuran.ConsecutiveSelector
