/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.CloneStructures
public import GeneralUniformTuran.PositionPartiteModel

/-!
# Splitting every vertex into its position copies

The clone assigned to a vertex is determined by its position in that edge.
An arbitrary permutation of the clones is allowed independently at each
vertex. Every such split graph has a genuine position map, and the projected
coloring retains the common proper-face pattern of the original graph.
-/

@[expose] public section

namespace GeneralUniformTuran.CloneSplitting

open UniformTuran PositionPartiteModel
open scoped Classical

noncomputable section

variable {r : ℕ} {V : Type*} [LinearOrder V]

abbrev SplitHost (V : Type*) (r : ℕ) := CloneStructures.Host V (fun _ => r)

local instance : DecidableEq (SplitHost V r) := LinearOrder.toDecidableEq

variable (G : UHypergraph r V) (σ : V → Equiv.Perm (Fin r))

/-- The edge keeps its original vertex order; the second coordinate only
records which clone is used at each original vertex. -/
def edgeEmbedding (e : EdgeAlphabet G) : Fin r ↪o SplitHost V r :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨orderedEdge G e i, σ (orderedEdge G e i) i⟩) (by
      intro i j hij
      exact Sigma.Lex.left _ _ ((orderedEdge G e).strictMono hij))

@[simp] theorem projection_edgeEmbedding (e : EdgeAlphabet G) (i : Fin r) :
    CloneStructures.projection (edgeEmbedding G σ e i) = orderedEdge G e i := rfl

def edge (e : EdgeAlphabet G) : Finset (SplitHost V r) :=
  Finset.univ.map (edgeEmbedding G σ e).toEmbedding

@[simp] theorem edge_card (e : EdgeAlphabet G) : (edge G σ e).card = r := by
  simp [edge]

@[simp] theorem edge_projection (e : EdgeAlphabet G) :
    (edge G σ e).image CloneStructures.projection = e.val := by
  simp only [edge, Finset.map_eq_image, Finset.image_image]
  change Finset.univ.image (orderedEdge G e) = e.val
  exact (Finset.map_eq_image (orderedEdge G e).toEmbedding Finset.univ).symm.trans
    (Finset.map_orderEmbOfFin_univ _ _)

theorem edge_injective : Function.Injective (edge G σ) := by
  intro e f hef
  apply Subtype.ext
  have h := congrArg (fun s : Finset (SplitHost V r) =>
    s.image CloneStructures.projection) hef
  simpa using h

/-- All actual split edges, with no additional edges. -/
def graph : UHypergraph r (SplitHost V r) where
  edges := Finset.univ.image (edge G σ)
  uniform := by
    intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    exact edge_card G σ f

@[simp] theorem mem_graph {e : Finset (SplitHost V r)} :
    e ∈ (graph G σ).edges ↔ ∃ f : EdgeAlphabet G, edge G σ f = e := by
  simp [graph]

theorem graph_nonempty (hG : G.edges.Nonempty) : (graph G σ).edges.Nonempty := by
  obtain ⟨e, he⟩ := hG
  exact ⟨edge G σ ⟨e, he⟩, (mem_graph G σ).mpr ⟨⟨e, he⟩, rfl⟩⟩

@[simp] theorem orderedEdge_graph (e : EdgeAlphabet G)
    (he : edge G σ e ∈ (graph G σ).edges) :
    orderedEdge (graph G σ) ⟨edge G σ e, he⟩ = edgeEmbedding G σ e := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- Recover the edge position from the clone label assigned by `σ`. -/
def position (x : SplitHost V r) : Fin r := (σ x.1).symm x.2

@[simp] theorem position_edgeEmbedding (e : EdgeAlphabet G) (i : Fin r) :
    position σ (edgeEmbedding G σ e i) = i := (σ _).symm_apply_apply i

/-- Splitting by positions produces a position-consistent graph for every
independent permutation of the clone blocks. -/
theorem positionMap : PositionMap (graph G σ) (position σ) := by
  intro e i
  obtain ⟨f, hf⟩ := (mem_graph G σ).mp e.property
  have he : e = ⟨edge G σ f, (mem_graph G σ).mpr ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
  subst e
  rw [orderedEdge_graph]
  exact position_edgeEmbedding G σ f i

variable {Colors : ℕ → Type*}

/-- Every coordinate face of every split edge has its original color. -/
theorem color_coordinateFace (C : FaceColoring Colors V) (fallback : ∀ q, Colors q)
    (e : EdgeAlphabet G) (q : ℕ) (I : Finset (Fin r)) :
    CloneStructures.coloring C (fun _ => r) fallback q
      (I.map (edgeEmbedding G σ e).toEmbedding) =
        C q (I.map (orderedEdge G e).toEmbedding) :=
  ProjectedFaceColoring.coloring_map C CloneStructures.projection fallback
    (edgeEmbedding G σ e).toEmbedding (orderedEdge G e).toEmbedding
    (projection_edgeEmbedding G σ e) q I

/-- The common pattern is unchanged by splitting, including singleton colors. -/
theorem commonPattern (C : FaceColoring Colors V)
    (base : ∀ q, Finset (Fin r) → Colors q) (fallback : ∀ q, Colors q)
    (hpattern : CommonPattern G C base) :
    CommonPattern (graph G σ) (CloneStructures.coloring C (fun _ => r) fallback) base := by
  intro q hq hqr e I hI
  obtain ⟨f, hf⟩ := (mem_graph G σ).mp e.property
  have he : e = ⟨edge G σ f, (mem_graph G σ).mpr ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
  subst e
  rw [orderedEdge_graph, color_coordinateFace]
  exact hpattern q hq hqr f I hI

end

end GeneralUniformTuran.CloneSplitting
