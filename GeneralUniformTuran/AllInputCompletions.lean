/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.AuxiliaryCompletion
public import GeneralUniformTuran.AuxiliaryExposure

/-!
# Actual completion for every permitted input mask

This condition concerns individual kernels on all actual candidate edges.
It does not refer to auxiliary face colors or a chosen fresh sequence. Every
sequence of permitted stage masks therefore inherits the matching-edge
completion bounds needed by the auxiliary product induction.
-/

@[expose] public section

namespace GeneralUniformTuran.AuxiliaryProduct

open UniformTuran UniformTuran.Probability ProductExposure
open scoped Classical

noncomputable section

variable {r N : ℕ} {Cell : ActualFace r N → Type*} [∀ U, Fintype (Cell U)]

/-- Every actual edge kernel has the prescribed completion probability at
every supported input for every mask allowed by the test family. -/
def AllSupportedCompletions (S : TestFamily r)
    (μ : (U : ActualFace r N) → FinLaw (Cell U))
    (kernel : LayeredProductModel.Kernels (allEdges r N) Cell) (ρ : ℝ) : Prop :=
  ∀ I ∈ permutedInputMasks S, ∀ e : RSubset r N,
    ∀ input : Old (β := fun A => Cell (edgeFace e A)) I,
      0 < (oldLaw (fun A => μ (edgeFace e A)) I).weight input →
        ρ ≤ (futureLaw (fun A => μ (edgeFace e A)) I).prob
          (fun heads => kernel (fullEdge e) (assemble I input heads))

/-- A fresh sequence uses only permitted masks, so the actual all-mask
condition supplies all of its matching-edge completion requirements. -/
theorem AllSupportedCompletions.supported {L Θ : Type*}
    {K : FiniteColoredStructure (fun _ => Option L)}
    {Cell : ActualFace r K.size → Type*} [∀ U, Fintype (Cell U)]
    {coordType : ProperCoordinate r → Θ} {labelType : L → Θ}
    {S : TestFamily r} {seen : Set L}
    {stages : List (PatternStage (ProperCoordinate r) L)}
    {μ : (U : ActualFace r K.size) → FinLaw (Cell U)}
    {kernel : LayeredProductModel.Kernels (allEdges r K.size) Cell} {ρ : ℝ}
    (h : AllSupportedCompletions S μ kernel ρ)
    (hfresh : FreshSequence coordType labelType (permutedInputMasks S) seen stages) :
    SupportedCompletions K stages μ kernel ρ := by
  intro s hs e _
  exact h s.input (stage_input_mem hfresh hs) e

end

end GeneralUniformTuran.AuxiliaryProduct
