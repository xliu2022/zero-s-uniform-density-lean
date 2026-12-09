/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.PositionPartiteModel
public import GeneralUniformTuran.DistributionOrderInvariance
public import GeneralUniformTuran.EmptySelector

/-!
# The selector for position-consistent ordered colored hypergraphs

Sort the vertices by their fixed positions inside edges, apply the consecutive
selector to this actual partite graph, and restore the original global order.
The restoration is valid because every edge retains its internal order.
An empty edge set is handled directly, retaining the entire colored vertex
structure. The final theorem uses the upstream position-consistency condition
and constructs the position map, including the assignment of isolated vertices.
-/

@[expose] public section

namespace GeneralUniformTuran.PositionPartiteModel

open UniformTuran ConsecutiveSelector
open scoped Classical

noncomputable section

variable {r : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
variable {Colors : ℕ → Type*}

local instance (θ : V → Fin r) (i : Fin r) : DecidableEq (Fiber θ i) :=
  Classical.decEq _

local instance (θ : V → Fin r) : DecidableEq (SortedVertices θ) :=
  inferInstanceAs (DecidableEq (Σ i, Fiber θ i))

/-- Position classes need not be consecutive in the prescribed vertex order.
The common edge pattern still gives the actual distribution property. -/
theorem distributionProperty (G : UHypergraph r V) (θ : V → Fin r)
    (hθ : PositionMap G θ) (C : FaceColoring Colors V)
    (base : ∀ q, Finset (Fin r) → Colors q) (hpattern : CommonPattern G C base) :
    Selector.DistributionProperty (r - 1) C G := by
  by_cases hempty : G.edges = ∅
  · exact Selector.DistributionProperty.of_edges_empty hempty
  let H : UHypergraph r (SortedVertices θ) := partiteGraph (edgeChoice G θ hθ)
  have hG : Selector.DistributionProperty (r - 1) (sortedColor θ C) H :=
    sorted_distributionProperty G θ hθ
      (Finset.nonempty_iff_ne_empty.mpr hempty) C base hpattern
  have h := hG.edgewise_relabel (forget θ) (forget_strictMonoOn_edges G θ hθ)
  have hgraph : H.map (forget θ).toEmbedding = G := by
    exact partiteGraph_map_forget G θ hθ
  simpa only [sortedColor_pullback_forget, hgraph] using h

/-- Singleton-position consistency, stated in the upstream face-position
language, and a common proper-face pattern imply the distribution property.
No separate representation or position-map hypothesis remains. -/
theorem distributionProperty_of_positionConsistent (G : UHypergraph r V)
    (hr : 0 < r) (hG : UHypergraph.PositionConsistent 1 G)
    (C : FaceColoring Colors V) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : CommonPattern G C base) :
    Selector.DistributionProperty (r - 1) C G := by
  obtain ⟨θ, hθ⟩ := exists_positionMap G hr hG
  exact distributionProperty G θ hθ C base hpattern

end

end GeneralUniformTuran.PositionPartiteModel
