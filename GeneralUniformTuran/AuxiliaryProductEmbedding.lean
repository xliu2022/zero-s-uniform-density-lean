/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.AuxiliaryStageSelection
public import GeneralUniformTuran.AuxiliaryExposure
public import Mathlib.Data.List.Induction

/-!
# Recursive product selection on arbitrary auxiliary targets

The induction target is an arbitrary finite colored structure. For the next
stage we first take its head-selector host, and apply the earlier-stage
induction to that larger target. An old successful copy retains all earlier
matching edges. A current colored subcopy therefore preserves those earlier
requirements under composition, while its conditional success probability
is supplied by the genuine frozen head law.
-/

@[expose] public section

namespace GeneralUniformTuran.AuxiliaryProduct

open UniformTuran UniformTuran.Probability HeadIndependentLaw PositionPartiteModel
open ProductExposure
open scoped Classical

noncomputable section

variable {r : ℕ} {L Θ : Type*}
variable {coordType : ProperCoordinate r → Θ} {labelType : L → Θ}
variable {seen : Set L}

/-- Every auxiliary target has a larger host and a uniform positive chance
of an adaptive colored copy satisfying all matching requirements in a prefix.
The host and bound precede the actual face spaces, laws, and full-face kernels. -/
theorem exists_auxiliary_prefix_bound (S : TestFamily r)
    (stages : List (PatternStage (ProperCoordinate r) L))
    (hfresh : FreshSequence coordType labelType (permutedInputMasks S) seen stages)
    (before after : List (PatternStage (ProperCoordinate r) L))
    (hstages : stages = before ++ after)
    (J : FiniteColoredStructure (fun _ => Option L))
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ K : FiniteColoredStructure (fun _ => Option L), ∃ α : ℝ, 0 < α ∧
      ∀ (Cell : ActualFace r K.size → Type*) [∀ U, Fintype (Cell U)]
        (μ : (U : ActualFace r K.size) → FinLaw (Cell U))
        (kernel : LayeredProductModel.Kernels (allEdges r K.size) Cell),
        SupportedCompletions K before μ kernel ρ →
          α ≤ (FinLaw.pi μ).prob (fun x =>
            ∃ f : ColoredEmbedding (r - 1) J.color K.color, prefixOccurs before kernel f x) := by
  induction before using List.reverseRecOn generalizing after J with
  | nil =>
      refine ⟨J, 1, zero_lt_one, ?_⟩
      intro Cell _ μ kernel _
      have hp : (FinLaw.pi μ).prob (fun x =>
          ∃ f : ColoredEmbedding (r - 1) J.color J.color, prefixOccurs [] kernel f x) = 1 := by
        have h := (FinLaw.pi μ).prob_congr (p := fun x =>
          ∃ f : ColoredEmbedding (r - 1) J.color J.color, prefixOccurs [] kernel f x)
          (q := fun _ => True) (fun x =>
            ⟨fun _ => trivial, fun _ =>
              ⟨ColoredEmbedding.refl (r - 1) J.color, prefixOccurs_nil kernel _ x⟩⟩)
        simpa using h
      exact hp.ge
  | append_singleton before s ih =>
      have hstages' : stages = before ++ s :: after := by
        simpa only [List.append_assoc, List.singleton_append] using hstages
      have hs : s ∈ stages := by
        rw [hstages']
        exact List.mem_append.mpr (Or.inr List.mem_cons_self)
      obtain ⟨A, δ, hδ, hA⟩ := exists_stage_extension J s
        (stage_heads_upward S hfresh hs) (head_coordinateLabel_unique hfresh hs) ρ hρ hρ₁
      obtain ⟨K, α, hα, hK⟩ := ih (s :: after) hstages' A
      refine ⟨K, α * δ, mul_pos hα hδ, ?_⟩
      intro Cell _ μ kernel hcomplete
      have hprevious : SupportedCompletions K before μ kernel ρ :=
        hcomplete.mono (by intro t ht; exact List.mem_append.mpr (Or.inl ht))
      have hcurrent : SupportedCompletions K [s] μ kernel ρ :=
        hcomplete.mono (by intro t ht; exact List.mem_append.mpr (Or.inr ht))
      let O := exposedFaces K.color stages before
      have hOld : EarlierFacesExposed before K.color O :=
        earlierFacesExposed_of_fresh K.color hfresh hstages'
      have hinput (e : EdgeAlphabet (matchingGraph K.color (stageBase s)))
          (B : ProperCoordinate r) :
          B ∈ s.input ↔ orderedFace (matchingGraph K.color (stageBase s)) e B ∈ O := by
        let d : RSubset r K.size :=
          ⟨e.val, (matchingGraph K.color (stageBase s)).uniform e.val e.property⟩
        exact current_input_iff_exposed K.color hfresh hstages'
          ((mem_matchingGraph K.color (stageBase s) d).mp e.property) B
      have hold := hK Cell μ kernel hprevious
      rw [prob_exists_prefixOccurs_eq_old μ before O hOld kernel] at hold
      have hstep := prob_exists_continuation_ge_mul μ O
        (fun (f : ColoredEmbedding (r - 1) A.color K.color) old =>
          oldPrefixOccurs before O hOld kernel f old)
        (fun f old future => ∃ g : ColoredEmbedding (r - 1) J.color A.color,
          stageOccurs s kernel (g.trans f) (assemble O old future)) α δ hδ.le hold
        (fun old hmass f _ => hA K Cell μ kernel O hinput hcurrent old hmass f)
      refine hstep.trans ((FinLaw.pi μ).prob_mono ?_)
      intro x hx
      obtain ⟨f, hf, g, hg⟩ := hx
      refine ⟨g.trans f, (prefixOccurs_append_singleton_iff before s kernel (g.trans f) x).mpr
        ⟨?_, ?_⟩⟩
      · have hprev := (prefixOccurs_assemble_iff_old before O hOld kernel f
          (fun U : O => x U.val) (fun U : {U : ActualFace r K.size // U ∉ O} => x U.val)).mpr hf
        rw [assemble_restrict] at hprev
        exact prefixOccurs_comp before kernel f g x hprev
      · simpa only [assemble_restrict] using hg

/-- In particular, the whole fresh sequence has a uniformly positive
adaptive copy probability in the original heterogeneous face product. -/
theorem exists_auxiliary_product_bound (S : TestFamily r)
    (stages : List (PatternStage (ProperCoordinate r) L))
    (hfresh : FreshSequence coordType labelType (permutedInputMasks S) seen stages)
    (J : FiniteColoredStructure (fun _ => Option L))
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ K : FiniteColoredStructure (fun _ => Option L), ∃ α : ℝ, 0 < α ∧
      ∀ (Cell : ActualFace r K.size → Type*) [∀ U, Fintype (Cell U)]
        (μ : (U : ActualFace r K.size) → FinLaw (Cell U))
        (kernel : LayeredProductModel.Kernels (allEdges r K.size) Cell),
        SupportedCompletions K stages μ kernel ρ →
          α ≤ (FinLaw.pi μ).prob (fun x =>
            ∃ f : ColoredEmbedding (r - 1) J.color K.color, prefixOccurs stages kernel f x) :=
  exists_auxiliary_prefix_bound S stages hfresh stages [] (by simp) J ρ hρ hρ₁

end

end GeneralUniformTuran.AuxiliaryProduct
