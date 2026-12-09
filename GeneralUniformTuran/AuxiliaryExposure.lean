/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.AuxiliaryPatterns

/-!
# Fresh-pattern exposure on arbitrary auxiliary hosts

Every edge with the current complete color pattern has exactly its input
faces exposed. Every earlier matching edge has all of its faces exposed.
The statements quantify over all candidate edges of an arbitrary colored
host, without assigning a layering witness to that host.
-/

@[expose] public section

namespace GeneralUniformTuran.AuxiliaryProduct

open UniformTuran HeadIndependentLaw HeadShadowGeometry
open scoped Classical

noncomputable section

variable {r n : ℕ} {L Θ : Type*}
variable {coordType : ProperCoordinate r → Θ} {labelType : L → Θ}
variable {masks : Set (Finset (ProperCoordinate r))} {seen : Set L}
variable {stages before after : List (PatternStage (ProperCoordinate r) L)}
variable {s : PatternStage (ProperCoordinate r) L}

/-- On a matching edge, actual exposure is read from its stage label. -/
theorem matching_face_exposed_iff
    (C : FaceColoring (fun _ => Option L) (Fin n))
    (stages before : List (PatternStage (ProperCoordinate r) L))
    {e : RSubset r n} (hmatch : Matches C (stageBase s) e) (A : ProperCoordinate r) :
    edgeFace e A ∈ exposedFaces C stages before ↔
      s.pattern A ∈ LayeringExposure.oldLabels stages before := by
  rw [mem_exposedFaces, edgeFace_card, (matches_iff C s e).mp hmatch A]
  rfl

/-- Exactly the current input faces are exposed, on every matching edge of
any auxiliary colored host. -/
theorem current_input_iff_exposed
    (C : FaceColoring (fun _ => Option L) (Fin n))
    (hfresh : FreshSequence coordType labelType masks seen stages)
    (hstages : stages = before ++ s :: after)
    {e : RSubset r n} (hmatch : Matches C (stageBase s) e) (A : ProperCoordinate r) :
    A ∈ s.input ↔ edgeFace e A ∈ exposedFaces C stages before := by
  rw [matching_face_exposed_iff C stages before hmatch A, hstages]
  exact (LayeringExposure.current_old_iff_input (hstages ▸ hfresh) A).symm

/-- Every actual face of every earlier matching edge is already exposed. -/
theorem earlier_face_exposed
    (C : FaceColoring (fun _ => Option L) (Fin n))
    (hfresh : FreshSequence coordType labelType masks seen stages)
    (hstages : stages = before ++ after) (hs : s ∈ before)
    {e : RSubset r n} (hmatch : Matches C (stageBase s) e) (A : ProperCoordinate r) :
    edgeFace e A ∈ exposedFaces C stages before := by
  rw [matching_face_exposed_iff C stages before hmatch A, hstages]
  exact LayeringExposure.earlier_pattern_old (hstages ▸ hfresh) hs A

/-- A typed equality of option-valued coordinate colors determines the
underlying stage label, even when the coordinates have different arities. -/
theorem pattern_eq_of_coordinateLabel_eq (s : PatternStage (ProperCoordinate r) L)
    {A B : ProperCoordinate r}
    (h : CloneHeadGeometry.coordinateLabel (stageBase s) A =
      CloneHeadGeometry.coordinateLabel (stageBase s) B) :
    s.pattern A = s.pattern B := by
  have h' := congrArg (fun x : Σ _ : ℕ, Option L => x.2) h
  simpa only [CloneHeadGeometry.coordinateLabel, stageBase_coordinate, Option.some.injEq] using h'

/-- Freshness makes each current head label unique among all coordinates,
including the input coordinates. This is the head-selector hypothesis. -/
theorem head_coordinateLabel_unique
    (hfresh : FreshSequence coordType labelType masks seen stages) (hs : s ∈ stages) :
    ∀ A ∈ (Finset.univ \ s.input : Finset (ProperCoordinate r)), ∀ B,
      CloneHeadGeometry.coordinateLabel (stageBase s) A =
        CloneHeadGeometry.coordinateLabel (stageBase s) B → A = B := by
  intro A hA B h
  have hhead := (Finset.mem_sdiff.mp hA).2
  have heq := pattern_eq_of_coordinateLabel_eq s h
  by_cases hB : B ∈ s.input
  · exact False.elim (FreshSequence.head_avoids_own_input hfresh hs hhead hB heq)
  · exact (FreshSequence.shared_head hfresh hs hs hhead hB heq).2

/-- Every stage in the fresh sequence uses one of the permitted input masks. -/
theorem stage_input_mem
    (hfresh : FreshSequence coordType labelType masks seen stages) (hs : s ∈ stages) :
    s.input ∈ masks := by
  induction stages generalizing seen with
  | nil => exact False.elim (List.not_mem_nil hs)
  | cons t ts ih =>
      obtain ⟨hmask, _, _, hrest⟩ := hfresh
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hmask
      · exact ih hrest hs

/-- Heads complementary to any permitted permuted input mask are upward closed. -/
theorem heads_upward_of_permutedInputMask (S : TestFamily r)
    {I : Finset (ProperCoordinate r)} (hI : I ∈ permutedInputMasks S) :
    UpwardClosed (Finset.univ \ I) := by
  obtain ⟨σ, rfl⟩ := hI
  exact upwardClosed_of_inputMask (permuteTests σ S)

/-- The geometric upward-closure hypothesis follows from the actual stage mask. -/
theorem stage_heads_upward (S : TestFamily r)
    (hfresh : FreshSequence coordType labelType (permutedInputMasks S) seen stages)
    (hs : s ∈ stages) : UpwardClosed (Finset.univ \ s.input) :=
  heads_upward_of_permutedInputMask S (stage_input_mem hfresh hs)

end

end GeneralUniformTuran.AuxiliaryProduct
