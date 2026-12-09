/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.AuxiliaryCompletion
public import GeneralUniformTuran.AuxiliaryPrefix
public import GeneralUniformTuran.FrozenHeadLaw
public import GeneralUniformTuran.HeadSelector

/-!
# Selecting one whole stage inside an auxiliary colored copy

The stage selector first fixes an auxiliary host and a positive probability
bound. In any larger actual product model, freeze an arbitrary old face block
whose intersections with current matching edges are exactly their inputs.
Completion gives the frozen marginals, and the actual future product gives
head independence. Restricting to an already chosen colored copy therefore
allows the head selector to select all current matching edges simultaneously.
-/

@[expose] public section

namespace GeneralUniformTuran.AuxiliaryProduct

open UniformTuran UniformTuran.Probability PositionPartiteModel HeadIndependentLaw
open ProductExposure LayeredProductModel HeadShadowGeometry CloneHeadGeometry
open scoped Classical

noncomputable section

variable {r : ℕ} {L : Type*}
variable {J K : FiniteColoredStructure (fun _ => Option L)}
variable {Cell : ActualFace r K.size → Type*}

/-- On the graph of a complete pattern, a frozen copy event is exactly the
stage occurrence event for the original candidate-edge kernels. -/
theorem copyEvent_frozen_matching_iff_stageOccurs
    (s : PatternStage (ProperCoordinate r) L)
    (S : Finset (ActualFace r K.size))
    (kernel : Kernels (allEdges r K.size) Cell)
    (old : Old (β := Cell) S) (future : Future (β := Cell) S)
    (f : ColoredEmbedding (r - 1) J.color K.color) :
    Selector.copyEvent (matchingGraph J.color (stageBase s)) f.toEmbedding
        (FrozenHeadLaw.frozenConfiguration (matchingGraph K.color (stageBase s))
          S (matchingKernels K s kernel) old future) ↔
      stageOccurs s kernel f (assemble S old future) := by
  rw [FrozenHeadLaw.copyEvent_frozenConfiguration_iff
    (matchingGraph K.color (stageBase s)) S
    (matchingGraph J.color (stageBase s)) f.toEmbedding
    (matchingGraph_map (stageBase s) f)]
  constructor
  · intro h e he
    let d : EdgeAlphabet (matchingGraph J.color (stageBase s)) :=
      ⟨e.val, (mem_matchingGraph J.color (stageBase s) e).mpr he⟩
    exact h d
  · intro h e
    let d : RSubset r J.size :=
      ⟨e.val, (matchingGraph J.color (stageBase s)).uniform e.val e.property⟩
    exact h d ((mem_matchingGraph J.color (stageBase s) d).mp e.property)

/-- The configuration-law copy probability is the actual future-product
probability of the whole current pattern. -/
theorem prob_frozen_matching_stageOccurs [∀ B, Fintype (Cell B)]
    (s : PatternStage (ProperCoordinate r) L)
    (μ : (B : ActualFace r K.size) → FinLaw (Cell B))
    (S : Finset (ActualFace r K.size))
    (kernel : Kernels (allEdges r K.size) Cell) (old : Old (β := Cell) S)
    (f : ColoredEmbedding (r - 1) J.color K.color) :
    (FrozenHeadLaw.frozenLaw (matchingGraph K.color (stageBase s)) μ S
        (matchingKernels K s kernel) old).prob
      (Selector.copyEvent (matchingGraph J.color (stageBase s)) f.toEmbedding) =
        (futureLaw μ S).prob (fun future => stageOccurs s kernel f (assemble S old future)) := by
  rw [FrozenHeadLaw.prob_frozenLaw]
  exact (futureLaw μ S).prob_congr
    (fun future => copyEvent_frozen_matching_iff_stageOccurs s S kernel old future f)

/-- The auxiliary host and positive stage bound precede every larger host,
face alphabet, product law, kernel, exposed block, and old successful copy. -/
theorem exists_stage_extension
    (J : FiniteColoredStructure (fun _ => Option L))
    (s : PatternStage (ProperCoordinate r) L)
    (hup : UpwardClosed (Finset.univ \ s.input))
    (hunique : ∀ A ∈ (Finset.univ \ s.input : Finset (ProperCoordinate r)),
      ∀ B, coordinateLabel (stageBase s) A = coordinateLabel (stageBase s) B → A = B)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ A : FiniteColoredStructure (fun _ => Option L), ∃ δ : ℝ, 0 < δ ∧
      ∀ (K : FiniteColoredStructure (fun _ => Option L))
        (Cell : ActualFace r K.size → Type*) [∀ B, Fintype (Cell B)]
        (μ : (B : ActualFace r K.size) → FinLaw (Cell B))
        (kernel : Kernels (allEdges r K.size) Cell) (S : Finset (ActualFace r K.size)),
        (∀ (e : EdgeAlphabet (matchingGraph K.color (stageBase s)))
          (B : ProperCoordinate r),
          B ∈ s.input ↔ orderedFace (matchingGraph K.color (stageBase s)) e B ∈ S) →
        SupportedCompletions K [s] μ kernel ρ →
          ∀ old : Old (β := Cell) S, 0 < (oldLaw μ S).weight old →
            ∀ f : ColoredEmbedding (r - 1) A.color K.color,
              δ ≤ (futureLaw μ S).prob (fun future =>
                ∃ g : ColoredEmbedding (r - 1) J.color A.color,
                  stageOccurs s kernel (g.trans f) (assemble S old future)) := by
  obtain ⟨A, δ, hδ, hA⟩ := HeadSelector.exists_copy_bound
    (matchingGraph J.color (stageBase s)) J.color (stageBase s) (fun _ => none)
    (commonPattern_matchingGraph J.color (stageBase s))
    (Finset.univ \ s.input) hup hunique ρ hρ hρ₁
  refine ⟨A, δ, hδ, ?_⟩
  intro K Cell _ μ kernel S hinput hcomplete old hold f
  let F := matchingGraph K.color (stageBase s)
  let ν := FrozenHeadLaw.frozenLaw F μ S (matchingKernels K s kernel) old
  have hν : Selector.EdgeMarginals ν ρ :=
    FrozenHeadLaw.edgeMarginals F S s.input hinput μ (matchingKernels K s kernel)
      old hold ρ hρ₁ (hcomplete.matching (List.mem_singleton_self s))
  have hhead : HeadIndependent K.color (stageBase s) (Finset.univ \ s.input) ν :=
    FrozenHeadLaw.headIndependentOn F S s.input hinput μ (matchingKernels K s kernel) old
  obtain ⟨g, hg⟩ := hA (ν.restrict f.toEmbedding)
    (hν.restrict f.toEmbedding) (hhead.restrict f)
  have hcopy : δ ≤ ν.prob (Selector.copyEvent (matchingGraph J.color (stageBase s))
      (g.trans f).toEmbedding) := by
    simpa only [Selector.prob_copyEvent_restrict, ColoredEmbedding.trans_toEmbedding] using hg
  have hstage : δ ≤ (futureLaw μ S).prob (fun future =>
      stageOccurs s kernel (g.trans f) (assemble S old future)) := by
    simpa only [ν, F, prob_frozen_matching_stageOccurs] using hcopy
  exact hstage.trans ((futureLaw μ S).prob_mono (fun _ h => ⟨g, h⟩))

end

end GeneralUniformTuran.AuxiliaryProduct
