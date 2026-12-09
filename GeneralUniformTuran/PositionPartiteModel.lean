/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ConsecutiveDistribution
public import UniformTuran.PositionConsistency
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Sorting a hypergraph into its vertex-position classes

A position map gives each vertex its fixed index inside every incident edge.
Its fibers can therefore be placed in consecutive blocks. Forgetting the
fiber index recovers every vertex and every edge of the original graph, and
preserves the original order within each edge. Isolated vertices remain in
the fiber assigned to them by the position map.
-/

@[expose] public section

namespace GeneralUniformTuran.PositionPartiteModel

open UniformTuran ConsecutiveSelector
open scoped Classical

noncomputable section

variable {r : ℕ} {V : Type*} [LinearOrder V]

/-- The actual edges provide the alphabet for the consecutive selector. -/
abbrev EdgeAlphabet (G : UHypergraph r V) := {e // e ∈ G.edges}

/-- The increasing enumeration of one actual edge. -/
def orderedEdge (G : UHypergraph r V) (e : EdgeAlphabet G) : Fin r ↪o V :=
  e.val.orderEmbOfFin (G.uniform e.val e.property)

/-- Every incident edge gives a vertex the same prescribed position. -/
def PositionMap (G : UHypergraph r V) (θ : V → Fin r) : Prop :=
  ∀ e : EdgeAlphabet G, ∀ i : Fin r, θ (orderedEdge G e i) = i

/-- Increasing edge enumeration agrees with the natural-number vertex rank
on every finite linearly ordered carrier. -/
theorem vertexRank_orderedEdge (G : UHypergraph r V) (e : EdgeAlphabet G)
    (i : Fin r) : vertexRank e.val (orderedEdge G e i) = i.val := by
  have hmap : (Finset.univ : Finset (Fin r)).map (orderedEdge G e).toEmbedding = e.val :=
    Finset.map_orderEmbOfFin_univ e.val (G.uniform e.val e.property)
  have hu : vertexRank (Finset.univ : Finset (Fin r)) i = i.val := by
    change (Finset.univ.filter (fun j : Fin r => j < i)).card = i.val
    have hs : Finset.univ.filter (fun j : Fin r => j < i) = Finset.Iio i := by
      ext j
      simp
    rw [hs, Fin.card_Iio]
  calc
    vertexRank e.val (orderedEdge G e i) =
        vertexRank (Finset.univ.map (orderedEdge G e).toEmbedding) (orderedEdge G e i) :=
      congrArg (fun s => vertexRank s (orderedEdge G e i)) hmap.symm
    _ = vertexRank Finset.univ i := vertexRank_map (orderedEdge G e) _ i
    _ = i.val := hu

/-- Choose an incident edge to assign a rank; isolated vertices are assigned
position zero. Consistency will make the incident-edge choice irrelevant. -/
def rankPosition (G : UHypergraph r V) (hr : 0 < r) (v : V) : Fin r :=
  if h : ∃ e : EdgeAlphabet G, v ∈ e.val then
    ⟨vertexRank h.choose.val v, by
      exact (vertexRank_lt_card h.choose_spec).trans_eq
        (G.uniform h.choose.val h.choose.property)⟩
  else ⟨0, hr⟩

theorem rankPosition_eq_of_mem (G : UHypergraph r V) (hr : 0 < r)
    (hG : UHypergraph.PositionConsistent 1 G) (e : EdgeAlphabet G)
    {v : V} (hv : v ∈ e.val) :
    (rankPosition G hr v).val = vertexRank e.val v := by
  have hex : ∃ f : EdgeAlphabet G, v ∈ f.val := ⟨e, hv⟩
  unfold rankPosition
  rw [dite_eq_left hex]
  have hm : v ∈ hex.choose.val ∩ e.val := Finset.mem_inter.mpr ⟨hex.choose_spec, hv⟩
  have hcard : 1 ≤ (hex.choose.val ∩ e.val).card := Finset.one_le_card.mpr ⟨v, hm⟩
  exact UHypergraph.sharedRankConsistent_of_positionConsistent (by decide) hG
    hex.choose.val hex.choose.property e.val e.property hcard v hm

/-- The upstream singleton-position consistency condition supplies a concrete
position map on the entire vertex set, including isolated vertices. -/
theorem exists_positionMap (G : UHypergraph r V) (hr : 0 < r)
    (hG : UHypergraph.PositionConsistent 1 G) :
    ∃ θ : V → Fin r, PositionMap G θ := by
  refine ⟨rankPosition G hr, ?_⟩
  intro e i
  apply Fin.ext
  exact (rankPosition_eq_of_mem G hr hG e
    (e.val.orderEmbOfFin_mem (G.uniform e.val e.property) i)).trans
      (vertexRank_orderedEdge G e i)

/-- The vertices with one prescribed position, with their original order. -/
abbrev Fiber (θ : V → Fin r) (i : Fin r) := {v : V // θ v = i}

/-- The original vertices, placed in consecutive position classes. -/
abbrev SortedVertices (θ : V → Fin r) := OrderedSource (Fiber θ)

/-- Forgetting the position label is a bijection, including isolated vertices. -/
def forget (θ : V → Fin r) : SortedVertices θ ≃ V :=
  Equiv.sigmaFiberEquiv θ

omit [LinearOrder V] in
@[simp] theorem forget_apply (θ : V → Fin r) (v : SortedVertices θ) :
    forget θ v = v.snd.val := rfl

omit [LinearOrder V] in
@[simp] theorem forget_symm_apply (θ : V → Fin r) (v : V) :
    (forget θ).symm v = ⟨θ v, ⟨v, rfl⟩⟩ := rfl

/-- One vertex of each position class, read from the corresponding edge. -/
def edgeChoice (G : UHypergraph r V) (θ : V → Fin r) (hθ : PositionMap G θ) :
    EdgeAlphabet G → ∀ i, Fiber θ i :=
  fun e i => ⟨orderedEdge G e i, hθ e i⟩

@[simp] theorem edgeChoice_val (G : UHypergraph r V) (θ : V → Fin r)
    (hθ : PositionMap G θ) (e : EdgeAlphabet G) (i : Fin r) :
    (edgeChoice G θ hθ e i).val = orderedEdge G e i := rfl

/-- The positions enumerate each partite edge in increasing order. -/
def edgeOrderEmbedding (G : UHypergraph r V) (θ : V → Fin r)
    (hθ : PositionMap G θ) (e : EdgeAlphabet G) : Fin r ↪o SortedVertices θ :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i, edgeChoice G θ hθ e i⟩)
    (fun _ _ hij => Sigma.Lex.left _ _ hij)

@[simp] theorem edgeOrderEmbedding_apply (G : UHypergraph r V) (θ : V → Fin r)
    (hθ : PositionMap G θ) (e : EdgeAlphabet G) (i : Fin r) :
    edgeOrderEmbedding G θ hθ e i = ⟨i, edgeChoice G θ hθ e i⟩ := rfl

@[simp] theorem forget_edgeOrderEmbedding (G : UHypergraph r V) (θ : V → Fin r)
    (hθ : PositionMap G θ) (e : EdgeAlphabet G) (i : Fin r) :
    forget θ (edgeOrderEmbedding G θ hθ e i) = orderedEdge G e i := rfl

local instance (θ : V → Fin r) (i : Fin r) : DecidableEq (Fiber θ i) :=
  Classical.decEq _

local instance (θ : V → Fin r) : DecidableEq (SortedVertices θ) :=
  inferInstanceAs (DecidableEq (Σ i, Fiber θ i))

/-- The relabeling recovers the actual finite set of vertices of every edge. -/
theorem partiteEdge_map_forget (G : UHypergraph r V) (θ : V → Fin r)
    (hθ : PositionMap G θ) (e : EdgeAlphabet G) :
    (partiteEdge (edgeChoice G θ hθ e)).map (forget θ).toEmbedding = e.val := by
  change (partiteEdge (edgeChoice G θ hθ e)).map
    (Equiv.sigmaFiberEquiv θ).toEmbedding = e.val
  unfold partiteEdge
  rw [Finset.map_map]
  exact Finset.map_orderEmbOfFin_univ e.val (G.uniform e.val e.property)

/-- The whole encoded graph is exactly the original graph after relabeling. -/
theorem partiteGraph_map_forget (G : UHypergraph r V) (θ : V → Fin r)
    (hθ : PositionMap G θ) :
    (partiteGraph (edgeChoice G θ hθ)).map (forget θ).toEmbedding = G := by
  change (partiteGraph (edgeChoice G θ hθ)).map
    (Equiv.sigmaFiberEquiv θ).toEmbedding = G
  apply UHypergraph.ext_edges
  ext e
  constructor
  · intro he
    obtain ⟨s, hs, rfl⟩ := UHypergraph.mem_map.mp he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    have ha : (partiteEdge (edgeChoice G θ hθ a)).map
        (Equiv.sigmaFiberEquiv θ).toEmbedding = a.val := partiteEdge_map_forget G θ hθ a
    exact ha.symm ▸ a.property
  · intro he
    let a : EdgeAlphabet G := ⟨e, he⟩
    exact UHypergraph.mem_map.mpr
      ⟨partiteEdge (edgeChoice G θ hθ a),
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
        partiteEdge_map_forget G θ hθ a⟩

/-- Coordinate faces are unchanged as actual vertex sets by forgetting labels. -/
theorem edgeFace_map_forget (G : UHypergraph r V) (θ : V → Fin r)
    (hθ : PositionMap G θ) (e : EdgeAlphabet G) (I : Finset (Fin r)) :
    (edgeFace (edgeChoice G θ hθ) e I).map (forget θ).toEmbedding =
      I.map (orderedEdge G e).toEmbedding := by
  change (edgeFace (edgeChoice G θ hθ) e I).map
    (Equiv.sigmaFiberEquiv θ).toEmbedding = I.map (orderedEdge G e).toEmbedding
  unfold edgeFace
  rw [Finset.map_map]
  rfl

/-- Although the total vertex order may change, it agrees with the old order
on each actual partite edge. -/
theorem forget_strictMonoOn_partiteEdge (G : UHypergraph r V) (θ : V → Fin r)
    (hθ : PositionMap G θ) (e : EdgeAlphabet G) :
    StrictMonoOn (forget θ)
      {v : SortedVertices θ | v ∈ partiteEdge (edgeChoice G θ hθ e)} := by
  intro v hv w hw hvw
  change v ∈ Finset.univ.map (edgeOrderEmbedding G θ hθ e).toEmbedding at hv
  change w ∈ Finset.univ.map (edgeOrderEmbedding G θ hθ e).toEmbedding at hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hw
  have hij : i < j := (edgeOrderEmbedding G θ hθ e).lt_iff_lt.mp hvw
  exact (orderedEdge G e).strictMono hij

/-- The actual relabeling is increasing on every edge of the encoded graph. -/
theorem forget_strictMonoOn_edges (G : UHypergraph r V) (θ : V → Fin r)
    (hθ : PositionMap G θ) :
    ∀ e ∈ (partiteGraph (edgeChoice G θ hθ)).edges,
      StrictMonoOn (forget θ) {v : SortedVertices θ | v ∈ e} := by
  intro e he
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
  exact forget_strictMonoOn_partiteEdge G θ hθ a

/-- A nonempty edge set supplies the nonempty alphabet required by DHJ. -/
theorem edgeAlphabet_nonempty (G : UHypergraph r V) (hG : G.edges.Nonempty) :
    Nonempty (EdgeAlphabet G) := by
  obtain ⟨e, he⟩ := hG
  exact ⟨⟨e, he⟩⟩

variable {Colors : ℕ → Type*}

/-- All actual edges have the same prescribed colors at their proper
nonempty coordinate faces. -/
def CommonPattern (G : UHypergraph r V) (C : FaceColoring Colors V)
    (base : ∀ q, Finset (Fin r) → Colors q) : Prop :=
  ∀ q, 0 < q → q < r → ∀ e : EdgeAlphabet G, ∀ I, I.card = q →
    C q (I.map (orderedEdge G e).toEmbedding) = base q I

/-- The coloring on all vertex sets is transported along the actual bijection. -/
def sortedColor (θ : V → Fin r) (C : FaceColoring Colors V) :
    FaceColoring Colors (SortedVertices θ) :=
  pullbackColoring C (forget θ).toEmbedding

omit [LinearOrder V] in
/-- Transporting back recovers the full original coloring, including faces
that are not contained in any edge. -/
theorem sortedColor_pullback_forget (θ : V → Fin r) (C : FaceColoring Colors V) :
    pullbackColoring (sortedColor θ C) (forget θ).symm.toEmbedding = C := by
  funext q s
  change C q ((s.map (forget θ).symm.toEmbedding).map (forget θ).toEmbedding) = C q s
  rw [Finset.map_map]
  have hcomp : (forget θ).symm.toEmbedding.trans (forget θ).toEmbedding =
      Function.Embedding.refl V := by
    ext v
    exact (forget θ).apply_symm_apply v
  rw [hcomp, Finset.map_refl]

/-- The exact coordinate-color hypothesis used by the consecutive selector
follows from the common pattern of the original edges. -/
theorem commonPattern_sorted (G : UHypergraph r V) (θ : V → Fin r)
    (hθ : PositionMap G θ) (C : FaceColoring Colors V)
    (base : ∀ q, Finset (Fin r) → Colors q) (hpattern : CommonPattern G C base) :
    ∀ q, 0 < q → q < r → ∀ e : EdgeAlphabet G, ∀ I, I.card = q →
      sortedColor θ C q (edgeFace (edgeChoice G θ hθ) e I) = base q I := by
  intro q hq hqr e I hI
  unfold sortedColor pullbackColoring
  rw [edgeFace_map_forget]
  exact hpattern q hq hqr e I hI

/-- The consecutive-position selector now applies to the actual relabeled
graph, with every original vertex still present. -/
theorem sorted_distributionProperty [Fintype V]
    (G : UHypergraph r V) (θ : V → Fin r) (hθ : PositionMap G θ)
    (hG : G.edges.Nonempty) (C : FaceColoring Colors V)
    (base : ∀ q, Finset (Fin r) → Colors q) (hpattern : CommonPattern G C base) :
    Selector.DistributionProperty (r - 1) (sortedColor θ C)
      (partiteGraph (edgeChoice G θ hθ)) := by
  let : Nonempty (EdgeAlphabet G) := edgeAlphabet_nonempty G hG
  exact ConsecutiveSelector.distributionProperty (edgeChoice G θ hθ) Colors
    (sortedColor θ C) base (fun q => C q ∅)
    (commonPattern_sorted G θ hθ C base hpattern)

end

end GeneralUniformTuran.PositionPartiteModel
