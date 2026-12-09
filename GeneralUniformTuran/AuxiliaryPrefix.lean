/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.AuxiliaryExposure
public import GeneralUniformTuran.LayeredProductModel

/-!
# All matching prefix requirements on auxiliary colored copies

The prefix event quantifies over every edge of the auxiliary target having
one of the specified complete patterns. Restricting the target by a colored
embedding preserves every such requirement. When the actual faces of the
earlier patterns are exposed, this entire event, including the existence of
a suitable colored embedding, is determined by the old coordinates.
-/

@[expose] public section

namespace GeneralUniformTuran.AuxiliaryProduct

open UniformTuran UniformTuran.Probability HeadIndependentLaw
open ProductExposure LayeredProductModel
open scoped Classical

noncomputable section

variable {r : ℕ} {L : Type*}
variable {J K A : FiniteColoredStructure (fun _ => Option L)}
variable {Cell : ActualFace r K.size → Type*}

/-- Success of every matching source edge of the current complete pattern. -/
def stageOccurs (s : PatternStage (ProperCoordinate r) L)
    (kernel : Kernels (allEdges r K.size) Cell)
    (f : ColoredEmbedding (r - 1) J.color K.color)
    (x : (U : ActualFace r K.size) → Cell U) : Prop :=
  ∀ e : RSubset r J.size, Matches J.color (stageBase s) e →
    edgeEvent (allEdges r K.size) kernel (fullEdge (RSubset.map f.toEmbedding e)) x

/-- The complete prefix requirement on an auxiliary copy. This includes all
matching source edges, whether or not they belong to the original target. -/
def prefixOccurs (before : List (PatternStage (ProperCoordinate r) L))
    (kernel : Kernels (allEdges r K.size) Cell)
    (f : ColoredEmbedding (r - 1) J.color K.color)
    (x : (U : ActualFace r K.size) → Cell U) : Prop :=
  ∀ s ∈ before, stageOccurs s kernel f x

@[simp] theorem prefixOccurs_nil (kernel : Kernels (allEdges r K.size) Cell)
    (f : ColoredEmbedding (r - 1) J.color K.color)
    (x : (U : ActualFace r K.size) → Cell U) : prefixOccurs [] kernel f x := by
  intro s hs
  exact False.elim (List.not_mem_nil hs)

/-- Adding one stage adds exactly its matching-edge requirements. -/
theorem prefixOccurs_append_singleton_iff
    (before : List (PatternStage (ProperCoordinate r) L))
    (s : PatternStage (ProperCoordinate r) L)
    (kernel : Kernels (allEdges r K.size) Cell)
    (f : ColoredEmbedding (r - 1) J.color K.color)
    (x : (U : ActualFace r K.size) → Cell U) :
    prefixOccurs (before ++ [s]) kernel f x ↔
      prefixOccurs before kernel f x ∧ stageOccurs s kernel f x := by
  simp only [prefixOccurs, List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun t ht => h t (Or.inl ht), h s (Or.inr rfl)⟩
  · rintro ⟨hbefore, hs⟩ t ht
    rcases ht with ht | rfl
    · exact hbefore t ht
    · exact hs

/-- A colored subcopy preserves all earlier requirements because each of
its matching edges maps to a matching edge of the intermediate structure. -/
theorem prefixOccurs_comp (before : List (PatternStage (ProperCoordinate r) L))
    (kernel : Kernels (allEdges r K.size) Cell)
    (f : ColoredEmbedding (r - 1) A.color K.color)
    (g : ColoredEmbedding (r - 1) J.color A.color)
    (x : (U : ActualFace r K.size) → Cell U)
    (h : prefixOccurs before kernel f x) :
    prefixOccurs before kernel (g.trans f) x := by
  intro s hs e he
  have hh := h s hs (RSubset.map g.toEmbedding e) (he.map g)
  simpa only [RSubset.map_trans, ColoredEmbedding.trans_toEmbedding] using hh

/-- A configuration that records the actual kernels on matching target
edges records exactly the current-stage requirements on every colored copy.
Its values on other target edges are irrelevant to this event. -/
theorem stageOccurs_iff_copyEvent (s : PatternStage (ProperCoordinate r) L)
    (kernel : Kernels (allEdges r K.size) Cell)
    (f : ColoredEmbedding (r - 1) J.color K.color)
    (x : (U : ActualFace r K.size) → Cell U) (X : Configuration r K.size)
    (hX : ∀ e : RSubset r K.size, Matches K.color (stageBase s) e →
      (edgeEvent (allEdges r K.size) kernel (fullEdge e) x ↔ X e = true)) :
    stageOccurs s kernel f x ↔
      Selector.copyEvent (matchingGraph J.color (stageBase s)) f.toEmbedding X := by
  constructor
  · intro h e he
    let d : RSubset r J.size :=
      ⟨e, (matchingGraph J.color (stageBase s)).uniform e he⟩
    have hd : Matches J.color (stageBase s) d :=
      (mem_matchingGraph J.color (stageBase s) d).mp he
    exact (Configuration.mem_toHypergraph X (RSubset.map f.toEmbedding d)).mpr
      ((hX (RSubset.map f.toEmbedding d) (hd.map f)).mp (h d hd))
  · intro h e he
    apply (hX (RSubset.map f.toEmbedding e) (he.map f)).mpr
    apply (Configuration.mem_toHypergraph X (RSubset.map f.toEmbedding e)).mp
    exact h e.val ((mem_matchingGraph J.color (stageBase s) e).mpr he)

/-- A geometric statement about actual faces of all prefix-matching edges.
Freshness will supply it for the actual exposed set on an auxiliary host. -/
def EarlierFacesExposed (before : List (PatternStage (ProperCoordinate r) L))
    (C : FaceColoring (fun _ => Option L) (Fin K.size))
    (S : Finset (ActualFace r K.size)) : Prop :=
  ∀ s ∈ before, ∀ e : RSubset r K.size, Matches C (stageBase s) e →
    ∀ B : ProperCoordinate r, edgeFace e B ∈ S

/-- The actual local values of a fully exposed candidate edge. -/
def oldEdgeValues (S : Finset (ActualFace r K.size)) (e : RSubset r K.size)
    (he : ∀ B : ProperCoordinate r, edgeFace e B ∈ S)
    (old : Old (β := Cell) S) : EdgeValues (allEdges r K.size) Cell (fullEdge e) :=
  fun B => old ⟨edgeFace e B, he B⟩

/-- Read the prefix requirements directly from old values, retaining the
same actual source edges, embedding, and ambient kernels. -/
def oldPrefixOccurs (before : List (PatternStage (ProperCoordinate r) L))
    (S : Finset (ActualFace r K.size))
    (hOld : EarlierFacesExposed before K.color S)
    (kernel : Kernels (allEdges r K.size) Cell)
    (f : ColoredEmbedding (r - 1) J.color K.color) (old : Old (β := Cell) S) : Prop :=
  ∀ (s : PatternStage (ProperCoordinate r) L) (hs : s ∈ before),
    ∀ e : RSubset r J.size, ∀ he : Matches J.color (stageBase s) e,
    kernel (fullEdge (RSubset.map f.toEmbedding e))
      (oldEdgeValues S (RSubset.map f.toEmbedding e)
        (hOld s hs (RSubset.map f.toEmbedding e) (he.map f)) old)

/-- Reassembling arbitrary future values does not alter a fully exposed edge. -/
theorem rowValues_assemble_eq_old (S : Finset (ActualFace r K.size))
    (e : RSubset r K.size) (he : ∀ B : ProperCoordinate r, edgeFace e B ∈ S)
    (old : Old (β := Cell) S) (future : Future (β := Cell) S) :
    rowValues (allEdges r K.size) (fullEdge e) (assemble S old future) =
      oldEdgeValues S e he old := by
  funext B
  exact assemble_old S old future ⟨edgeFace e B, he B⟩

/-- The entire matching-prefix event is an event of the actual old block. -/
theorem prefixOccurs_assemble_iff_old
    (before : List (PatternStage (ProperCoordinate r) L))
    (S : Finset (ActualFace r K.size))
    (hOld : EarlierFacesExposed before K.color S)
    (kernel : Kernels (allEdges r K.size) Cell)
    (f : ColoredEmbedding (r - 1) J.color K.color)
    (old : Old (β := Cell) S) (future : Future (β := Cell) S) :
    prefixOccurs before kernel f (assemble S old future) ↔
      oldPrefixOccurs before S hOld kernel f old := by
  constructor
  · intro h s hs e he
    have hh := h s hs e he
    unfold edgeEvent at hh
    rwa [rowValues_assemble_eq_old S _ (hOld s hs _ (he.map f))] at hh
  · intro h s hs e he
    unfold edgeEvent
    rw [rowValues_assemble_eq_old S _ (hOld s hs _ (he.map f))]
    exact h s hs e he

/-- The existence of an auxiliary prefix copy also depends only on old. -/
theorem exists_prefixOccurs_assemble_iff_old
    (before : List (PatternStage (ProperCoordinate r) L))
    (S : Finset (ActualFace r K.size))
    (hOld : EarlierFacesExposed before K.color S)
    (kernel : Kernels (allEdges r K.size) Cell)
    (old : Old (β := Cell) S) (future : Future (β := Cell) S) :
    (∃ f : ColoredEmbedding (r - 1) J.color K.color,
      prefixOccurs before kernel f (assemble S old future)) ↔
        ∃ f : ColoredEmbedding (r - 1) J.color K.color,
          oldPrefixOccurs before S hOld kernel f old := by
  exact exists_congr (fun f => prefixOccurs_assemble_iff_old before S hOld kernel f old future)

/-- The actual product probability of an adaptive auxiliary prefix copy is
exactly its probability on the old coordinates. -/
theorem prob_exists_prefixOccurs_eq_old [∀ U, Fintype (Cell U)]
    (μ : (U : ActualFace r K.size) → FinLaw (Cell U))
    (before : List (PatternStage (ProperCoordinate r) L))
    (S : Finset (ActualFace r K.size))
    (hOld : EarlierFacesExposed before K.color S)
    (kernel : Kernels (allEdges r K.size) Cell) :
    (FinLaw.pi μ).prob (fun x => ∃ f : ColoredEmbedding (r - 1) J.color K.color,
      prefixOccurs before kernel f x) =
      (oldLaw μ S).prob (fun old => ∃ f : ColoredEmbedding (r - 1) J.color K.color,
        oldPrefixOccurs before S hOld kernel f old) := by
  rw [prob_pi_split μ S, FinLaw.prob_eq_expect]
  apply FinLaw.expect_congr
  intro old
  rw [(futureLaw μ S).prob_congr (fun future =>
    exists_prefixOccurs_assemble_iff_old (J := J) before S hOld kernel old future)]
  by_cases h : ∃ f : ColoredEmbedding (r - 1) J.color K.color,
      oldPrefixOccurs before S hOld kernel f old <;> simp [h]

/-- Freshness supplies the exposed-face condition on every auxiliary host.
No layering witness for the auxiliary graph is required. -/
theorem earlierFacesExposed_of_fresh {Θ : Type*}
    {coordType : ProperCoordinate r → Θ} {labelType : L → Θ}
    {masks : Set (Finset (ProperCoordinate r))} {seen : Set L}
    {stages before after : List (PatternStage (ProperCoordinate r) L)}
    (C : FaceColoring (fun _ => Option L) (Fin K.size))
    (hfresh : FreshSequence coordType labelType masks seen stages)
    (hstages : stages = before ++ after) :
    EarlierFacesExposed before C (AuxiliaryProduct.exposedFaces C stages before) := by
  intro s hs e he B
  exact earlier_face_exposed C hfresh hstages hs he B

end

end GeneralUniformTuran.AuxiliaryProduct
