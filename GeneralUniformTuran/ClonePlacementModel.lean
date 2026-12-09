/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.CloneSplitting
public import GeneralUniformTuran.SelectorModel

/-!
# Actual edge placements in blocks of clones

Each incidence of a vertex with an edge receives a clone indexed by the
vertex's position in that edge. Assignments need not be injective. A partial
split uses independent position choices at the remaining split vertices and
one common clone at every already merged vertex.
-/

@[expose] public section

namespace GeneralUniformTuran.ClonePlacementModel

open UniformTuran UniformTuran.Probability PositionPartiteModel
open scoped Classical

noncomputable section

variable {r n M N : ℕ}

abbrev Host (n M : ℕ) := CloneStructures.Host (Fin n) (fun _ => M)

local instance : DecidableEq (Host n M) := LinearOrder.toDecidableEq

abbrev Assignment (r n M : ℕ) := Fin n → Fin r → Fin M

variable (G : UHypergraph r (Fin n)) (a : Assignment r n M)

/-- An individual edge retains its original order regardless of clone choices. -/
def edgeEmbedding (e : EdgeAlphabet G) : Fin r ↪o Host n M :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨orderedEdge G e i, a (orderedEdge G e i) i⟩) (by
      intro i j hij
      exact Sigma.Lex.left _ _ ((orderedEdge G e).strictMono hij))

@[simp] theorem projection_edgeEmbedding (e : EdgeAlphabet G) (i : Fin r) :
    CloneStructures.projection (edgeEmbedding G a e i) = orderedEdge G e i := rfl

def edge (e : EdgeAlphabet G) : Finset (Host n M) :=
  Finset.univ.map (edgeEmbedding G a e).toEmbedding

@[simp] theorem edge_card (e : EdgeAlphabet G) : (edge G a e).card = r := by
  simp [edge]

@[simp] theorem edge_projection (e : EdgeAlphabet G) :
    (edge G a e).image CloneStructures.projection = e.val := by
  simp only [edge, Finset.map_eq_image, Finset.image_image]
  change Finset.univ.image (orderedEdge G e) = e.val
  exact (Finset.map_eq_image (orderedEdge G e).toEmbedding Finset.univ).symm.trans
    (Finset.map_orderEmbOfFin_univ _ _)

/-- Exactly the required placed edges. -/
def graph : UHypergraph r (Host n M) where
  edges := Finset.univ.image (edge G a)
  uniform := by
    intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    exact edge_card G a f

@[simp] theorem mem_graph {e : Finset (Host n M)} :
    e ∈ (graph G a).edges ↔ ∃ f : EdgeAlphabet G, edge G a f = e := by
  simp [graph]

theorem edge_congr (b : Assignment r n M) (e : EdgeAlphabet G)
    (h : ∀ i, a (orderedEdge G e i) i = b (orderedEdge G e i) i) :
    edge G a e = edge G b e := by
  unfold edge
  congr 1
  ext i
  exact Sigma.ext rfl (heq_of_eq (h i))

@[simp] theorem graph_permutation (σ : Fin n → Equiv.Perm (Fin r)) :
    graph G (fun v i => σ v i) = CloneSplitting.graph G σ := rfl

theorem edge_map_blocks {K : ℕ} (f : ∀ _v : Fin n, Fin M ↪o Fin K)
    (e : EdgeAlphabet G) :
    (edge G a e).map (CloneStructures.blockEmbedding f).toEmbedding =
      edge G (fun v i => f v (a v i)) e := by
  simp only [edge, Finset.map_map]
  rfl

theorem graph_map_blocks {K : ℕ} (f : ∀ _v : Fin n, Fin M ↪o Fin K) :
    (graph G a).map (CloneStructures.blockEmbedding f).toEmbedding =
      graph G (fun v i => f v (a v i)) := by
  apply UHypergraph.ext_edges
  simp only [UHypergraph.map, graph, Finset.image_image]
  apply Finset.image_congr
  intro e _
  exact edge_map_blocks G a f e

/-- The actual event in a finite configuration, indexed by original edges. -/
def event (f : Host n M ↪ Fin N) (x : Configuration r N) : Prop :=
  ∀ e : EdgeAlphabet G, (edge G a e).map f ∈ x.toHypergraph.edges

theorem event_iff_copyEvent (f : Host n M ↪ Fin N) (x : Configuration r N) :
    event G a f x ↔ Selector.copyEvent (graph G a) f x := by
  constructor
  · intro h e he
    obtain ⟨d, rfl⟩ := (mem_graph G a).mp he
    exact h d
  · intro h e
    exact h _ ((mem_graph G a).mpr ⟨e, rfl⟩)

/-- Still-split vertices use their position injection; merged vertices use one clone. -/
def partialAssignment (S : Finset (Fin n)) (s : Fin n → (Fin r ↪ Fin M))
    (x : Fin n → Fin M) : Assignment r n M :=
  fun v i => if v ∈ S then s v i else x v

@[simp] theorem partialAssignment_univ (s : Fin n → (Fin r ↪ Fin M))
    (x : Fin n → Fin M) : partialAssignment Finset.univ s x = fun v i => s v i := by
  funext v i
  simp [partialAssignment]

@[simp] theorem partialAssignment_empty (s : Fin n → (Fin r ↪ Fin M))
    (x : Fin n → Fin M) : partialAssignment ∅ s x = fun v _ => x v := by
  funext v i
  simp [partialAssignment]

/-- Once all vertices are merged, the actual placed graph is an ordinary copy. -/
theorem edge_constant (x : Fin n → Fin M) (e : EdgeAlphabet G) :
    edge G (fun v _ => x v) e = e.val.map (CloneStructures.placement x).toEmbedding := by
  have he := Finset.map_orderEmbOfFin_univ e.val (G.uniform e.val e.property)
  rw [← he, Finset.map_map]
  rfl

theorem graph_constant (x : Fin n → Fin M) :
    graph G (fun v _ => x v) = G.map (CloneStructures.placement x).toEmbedding := by
  apply UHypergraph.ext_edges
  ext e
  constructor
  · intro he
    obtain ⟨d, rfl⟩ := (mem_graph G _).mp he
    exact UHypergraph.mem_map.mpr ⟨d.val, d.property, (edge_constant G x d).symm⟩
  · intro he
    obtain ⟨d, hd, rfl⟩ := UHypergraph.mem_map.mp he
    exact (mem_graph G _).mpr ⟨⟨d, hd⟩, edge_constant G x ⟨d, hd⟩⟩

variable {Colors : ℕ → Type*}

theorem color_coordinateFace (C : FaceColoring Colors (Fin n))
    (fallback : ∀ q, Colors q) (e : EdgeAlphabet G) (q : ℕ) (I : Finset (Fin r)) :
    CloneStructures.coloring C (fun _ => M) fallback q
      (I.map (edgeEmbedding G a e).toEmbedding) =
        C q (I.map (orderedEdge G e).toEmbedding) :=
  ProjectedFaceColoring.coloring_map C CloneStructures.projection fallback
    (edgeEmbedding G a e).toEmbedding (orderedEdge G e).toEmbedding
    (projection_edgeEmbedding G a e) q I

end

end GeneralUniformTuran.ClonePlacementModel
