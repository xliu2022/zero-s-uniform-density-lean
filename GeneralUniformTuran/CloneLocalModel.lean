/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.CloneMergeEvents
public import GeneralUniformTuran.CloneMomentComparison

/-!
# Common colored source structures for actual clone row events

Keep a single clone at the selected vertex and all clones elsewhere. Every
original edge has a concrete lift to this source. Mapping its one selected
clone to `t` gives exactly the placed edge with the constant update `t`.
Consequently the row and diagonal events in a merge step are genuine copy
events of one fixed colored source, to which canonization applies.
-/

@[expose] public section

namespace GeneralUniformTuran.ClonePlacementModel

open UniformTuran UniformTuran.Probability PositionPartiteModel
open scoped Classical

noncomputable section

variable {r n M N : ℕ}

abbrev OneHost (v : Fin n) (M : ℕ) :=
  CloneStructures.Host (Fin n) (CloneComparison.width v M 1)

local instance (v : Fin n) : DecidableEq (OneHost v M) := LinearOrder.toDecidableEq

def oneIndex (a : Assignment r n M) (v w : Fin n) (i : Fin r) :
    Fin (CloneComparison.width v M 1 w) :=
  if h : w = v then ⟨0, by simp [CloneComparison.width, h]⟩
  else ⟨(a w i).val, by simp [CloneComparison.width, h]⟩

variable (G : UHypergraph r (Fin n)) (a : Assignment r n M) (v : Fin n)

def oneEdgeEmbedding (e : EdgeAlphabet G) : Fin r ↪o OneHost v M :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨orderedEdge G e i, oneIndex a v (orderedEdge G e i) i⟩) (by
      intro i j hij
      exact Sigma.Lex.left _ _ ((orderedEdge G e).strictMono hij))

theorem single_oneEdgeEmbedding (t : Fin M) (e : EdgeAlphabet G) (i : Fin r) :
    CloneComparison.singleEmbedding v t (oneEdgeEmbedding G a v e i) =
      edgeEmbedding G (Function.update a v (fun _ => t)) e i := by
  change (⟨orderedEdge G e i,
    CloneComparison.candidateIndex v (IntervalReplication.singleIndex t)
      (orderedEdge G e i) (oneIndex a v (orderedEdge G e i) i)⟩ : Host n M) =
    ⟨orderedEdge G e i, (Function.update a v (fun _ => t)) (orderedEdge G e i) i⟩
  apply congrArg (fun j : Fin M => (⟨orderedEdge G e i, j⟩ : Host n M))
  by_cases h : orderedEdge G e i = v
  · simp [CloneComparison.candidateIndex, oneIndex, h, IntervalReplication.singleIndex]
  · simp [CloneComparison.candidateIndex, oneIndex, h]

def oneEdge (e : EdgeAlphabet G) : Finset (OneHost v M) :=
  Finset.univ.map (oneEdgeEmbedding G a v e).toEmbedding

@[simp] theorem oneEdge_card (e : EdgeAlphabet G) : (oneEdge G a v e).card = r := by
  simp [oneEdge]

theorem oneEdge_map_single (t : Fin M) (e : EdgeAlphabet G) :
    (oneEdge G a v e).map (CloneComparison.singleEmbedding v t).toEmbedding =
      edge G (Function.update a v (fun _ => t)) e := by
  simp only [oneEdge, edge, Finset.map_map]
  congr 1
  ext i
  exact single_oneEdgeEmbedding G a v t e i

/-- The prescribed family of actual original edges on the one-clone source. -/
def oneGraph (E : Finset (EdgeAlphabet G)) : UHypergraph r (OneHost v M) where
  edges := E.image (oneEdge G a v)
  uniform := by
    intro e he
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
    exact oneEdge_card G a v d

theorem copyEvent_oneGraph (E : Finset (EdgeAlphabet G)) (t : Fin M)
    (f : Host n M ↪ Fin N) (x : Configuration r N) :
    Selector.copyEvent (oneGraph G a v E)
      ((CloneComparison.singleEmbedding v t).toEmbedding.trans f) x ↔
        ∀ e ∈ E, (edge G (Function.update a v (fun _ => t)) e).map f ∈ x.toHypergraph.edges := by
  constructor
  · intro h e he
    have hm := h (oneEdge G a v e) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    rw [← Finset.map_map, oneEdge_map_single] at hm
    exact hm
  · intro h e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rw [← Finset.map_map, oneEdge_map_single]
    exact h d hd

def rowFamily (i : Fin r) : Finset (EdgeAlphabet G) :=
  Finset.univ.filter (fun e => orderedEdge G e i = v)

/-- The actual incident-row event is a copy event of one fixed source graph. -/
theorem rowEvent_eq_oneGraph (i : Fin r) (t : Fin M) (f : Host n M ↪ Fin N) :
    rowEvent G a v i t f = CloneComparison.rowEvent v
      (oneGraph G a v (rowFamily G v i)) f t := by
  funext x
  apply propext
  rw [CloneComparison.rowEvent, copyEvent_oneGraph]
  simp only [rowFamily, Finset.mem_filter, Finset.mem_univ, true_and, rowEvent]

/-- The entire constant-update event is also one fixed-source copy event. -/
theorem event_constant_update_eq_oneGraph (t : Fin M) (f : Host n M ↪ Fin N) :
    event G (Function.update a v (fun _ => t)) f =
      CloneComparison.rowEvent v (oneGraph G a v Finset.univ) f t := by
  funext x
  apply propext
  rw [CloneComparison.rowEvent, copyEvent_oneGraph]
  simp only [event, Finset.mem_univ, forall_true_left]

end

end GeneralUniformTuran.ClonePlacementModel
