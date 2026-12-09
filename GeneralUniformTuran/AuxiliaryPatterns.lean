/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.HeadIndependentRestriction
public import GeneralUniformTuran.CloneHeadGeometry
public import GeneralUniformTuran.LayeringStages

/-!
# Complete patterns on arbitrary auxiliary colored structures

All candidate edges are represented by their actual vertex sets. A stage
pattern becomes an option-valued face-color pattern; the extra color handles
faces outside the proper-coordinate range. Exposure is read from the actual
face color on any auxiliary host and does not require a layering of its graph.
-/

@[expose] public section

namespace GeneralUniformTuran.AuxiliaryProduct

open UniformTuran PositionPartiteModel HeadIndependentLaw
open scoped Classical

noncomputable section

variable {r n m : ℕ} {L : Type*}

/-- The complete actual candidate graph on the finite host. -/
def allEdges (r n : ℕ) : UHypergraph r (Fin n) :=
  UHypergraph.fromPattern Finset.univ

/-- An actual `r`-set, regarded as an edge of the complete candidate graph. -/
def fullEdge (e : RSubset r n) : EdgeAlphabet (allEdges r n) :=
  ⟨e.val, by
    rw [← UHypergraph.mem_toPattern]
    simp only [allEdges, UHypergraph.toPattern_fromPattern, Finset.mem_univ]⟩

@[simp] theorem fullEdge_val (e : RSubset r n) : (fullEdge e).val = e.val := rfl

@[simp] theorem orderedEdge_fullEdge (e : RSubset r n) :
    orderedEdge (allEdges r n) (fullEdge e) = e.val.orderEmbOfFin e.property := rfl

/-- The actual face in the indicated coordinate positions of a candidate edge. -/
def edgeFace (e : RSubset r n) (A : ProperCoordinate r) : ActualFace r n :=
  orderedFace (allEdges r n) (fullEdge e) A

@[simp] theorem edgeFace_val (e : RSubset r n) (A : ProperCoordinate r) :
    (edgeFace e A).val = A.val.map (e.val.orderEmbOfFin e.property).toEmbedding := rfl

@[simp] theorem edgeFace_card (e : RSubset r n) (A : ProperCoordinate r) :
    (edgeFace e A).val.card = A.val.card := by simp

theorem orderedFace_eq_edgeFace (F : UHypergraph r (Fin n)) (e : EdgeAlphabet F)
    (A : ProperCoordinate r) :
    orderedFace F e A = edgeFace ⟨e.val, F.uniform e.val e.property⟩ A := rfl

/-- Increasing vertex embeddings transport each actual coordinate face. -/
theorem edgeFace_map (f : Fin n ↪o Fin m) (e : RSubset r n)
    (A : ProperCoordinate r) :
    edgeFace (RSubset.map f.toEmbedding e) A = actualFaceMap f.toEmbedding (edgeFace e A) := by
  apply Subtype.ext
  change A.val.map ((RSubset.map f.toEmbedding e).val.orderEmbOfFin
    (RSubset.map f.toEmbedding e).property).toEmbedding =
      (A.val.map (e.val.orderEmbOfFin e.property).toEmbedding).map f.toEmbedding
  rw [orderedRSubset_map, Finset.map_map]
  rfl

/-- Extend a complete proper-coordinate pattern to the all-rank coloring API. -/
def stageBase (s : PatternStage (ProperCoordinate r) L) (_q : ℕ)
    (I : Finset (Fin r)) : Option L :=
  if h : IsProperFace I then some (s.pattern ⟨I, h⟩) else none

@[simp] theorem stageBase_coordinate (s : PatternStage (ProperCoordinate r) L)
    (q : ℕ) (A : ProperCoordinate r) :
    stageBase s q A.val = some (s.pattern A) := by
  simp [stageBase, A.property]

/-- Color every actual proper face by its label and all other faces by `none`. -/
def labelColoring (label : ActualFace r n → L) :
    FaceColoring (fun _ => Option L) (Fin n) :=
  fun _ U => if h : U.Nonempty ∧ U.card < r then some (label ⟨U, h⟩) else none

@[simp] theorem labelColoring_actual (label : ActualFace r n → L) (q : ℕ)
    (U : ActualFace r n) : labelColoring label q U.val = some (label U) := by
  simp [labelColoring, U.property]

/-- A matching edge reads the indicated stage label at every actual face. -/
theorem matches_iff (C : FaceColoring (fun _ => Option L) (Fin n))
    (s : PatternStage (ProperCoordinate r) L) (e : RSubset r n) :
    Matches C (stageBase s) e ↔
      ∀ A : ProperCoordinate r, C A.val.card (edgeFace e A).val = some (s.pattern A) := by
  simp only [Matches, edgeFace_val, stageBase_coordinate]

/-- The source labeling gives exactly its stated complete color pattern. -/
theorem matches_labelColoring_iff (label : ActualFace r n → L)
    (s : PatternStage (ProperCoordinate r) L) (e : RSubset r n) :
    Matches (labelColoring label) (stageBase s) e ↔
      ∀ A : ProperCoordinate r, label (edgeFace e A) = s.pattern A := by
  rw [matches_iff]
  simp only [labelColoring_actual, Option.some.injEq]

/-- A complete pattern of the actual face array is a matching colored edge. -/
theorem matches_of_labeling_pattern (F : UHypergraph r (Fin n))
    {labelType : L → Fin r} (labeling : (faceArray F).Labeling labelType)
    (e : EdgeAlphabet F) (s : PatternStage (ProperCoordinate r) L)
    (hpattern : labeling.pattern e = s.pattern) :
    Matches (labelColoring labeling.label) (stageBase s)
      ⟨e.val, F.uniform e.val e.property⟩ := by
  apply (matches_labelColoring_iff labeling.label s _).mpr
  intro A
  exact congrFun hpattern A

/-- Every edge of a layered source belongs to one of the actual stage patterns. -/
theorem layering_edge_matches (F : UHypergraph r (Fin n))
    {labelType : L → Fin r} {masks : Set (Finset (ProperCoordinate r))}
    (w : (faceArray F).Layering labelType masks) (e : EdgeAlphabet F) :
    ∃ s ∈ w.stages, Matches (labelColoring w.labeling.label) (stageBase s)
      ⟨e.val, F.uniform e.val e.property⟩ := by
  obtain ⟨s, hs, hpattern⟩ := w.covers e
  exact ⟨s, hs, matches_of_labeling_pattern F w.labeling e s hpattern.symm⟩

/-- The old-label test, including the unused color, on a single actual face. -/
def exposedColor (stages before : List (PatternStage (ProperCoordinate r) L)) :
    Option L → Prop
  | none => True
  | some l => l ∈ LayeringExposure.oldLabels stages before

/-- Actual exposed faces of an arbitrary auxiliary colored host. -/
def exposedFaces (C : FaceColoring (fun _ => Option L) (Fin n))
    (stages before : List (PatternStage (ProperCoordinate r) L)) :
    Finset (ActualFace r n) :=
  Finset.univ.filter (fun U => exposedColor stages before (C U.val.card U.val))

@[simp] theorem mem_exposedFaces (C : FaceColoring (fun _ => Option L) (Fin n))
    (stages before : List (PatternStage (ProperCoordinate r) L)) (U : ActualFace r n) :
    U ∈ exposedFaces C stages before ↔
      exposedColor stages before (C U.val.card U.val) := by
  simp [exposedFaces]

end

end GeneralUniformTuran.AuxiliaryProduct
