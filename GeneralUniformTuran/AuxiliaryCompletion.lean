/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.AuxiliaryPatterns
public import GeneralUniformTuran.LayeredProductModel

/-!
# Supported completion on all matching edges of an auxiliary host

The hypothesis records only the success probability of an individual actual
edge kernel after a supported input has been fixed. It includes no whole-copy
or selection conclusion. Kernels of the complete candidate graph restrict to
the actual graph of edges with any one prescribed complete pattern.
-/

@[expose] public section

namespace GeneralUniformTuran.AuxiliaryProduct

open UniformTuran UniformTuran.Probability PositionPartiteModel HeadIndependentLaw
open ProductExposure
open scoped Classical

noncomputable section

variable {r : ℕ} {L : Type*}

/-- A local completion bound for every matching edge and every supported input. -/
def SupportedCompletions (K : FiniteColoredStructure (fun _ => Option L))
    (before : List (PatternStage (ProperCoordinate r) L))
    {Cell : ActualFace r K.size → Type*} [∀ A, Fintype (Cell A)]
    (μ : (A : ActualFace r K.size) → FinLaw (Cell A))
    (kernel : LayeredProductModel.Kernels (allEdges r K.size) Cell) (ρ : ℝ) : Prop :=
  ∀ s ∈ before, ∀ e : RSubset r K.size, Matches K.color (stageBase s) e →
    ∀ input : Old (β := fun A => Cell (edgeFace e A)) s.input,
      0 < (oldLaw (fun A => μ (edgeFace e A)) s.input).weight input →
        ρ ≤ (futureLaw (fun A => μ (edgeFace e A)) s.input).prob
          (fun heads => kernel (fullEdge e) (assemble s.input input heads))

theorem SupportedCompletions.mono
    {K : FiniteColoredStructure (fun _ => Option L)}
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {Cell : ActualFace r K.size → Type*} [∀ A, Fintype (Cell A)]
    {μ : (A : ActualFace r K.size) → FinLaw (Cell A)}
    {kernel : LayeredProductModel.Kernels (allEdges r K.size) Cell} {ρ : ℝ}
    (h : SupportedCompletions K after μ kernel ρ) (hsub : before ⊆ after) :
    SupportedCompletions K before μ kernel ρ := by
  intro s hs
  exact h s (hsub hs)

/-- Restrict the complete candidate kernels to the matching-edge graph. -/
def matchingKernels (K : FiniteColoredStructure (fun _ => Option L))
    (s : PatternStage (ProperCoordinate r) L) {Cell : ActualFace r K.size → Type*}
    (kernel : LayeredProductModel.Kernels (allEdges r K.size) Cell) :
    LayeredProductModel.Kernels (matchingGraph K.color (stageBase s)) Cell :=
  fun e => kernel (fullEdge ⟨e.val, (matchingGraph K.color (stageBase s)).uniform
    e.val e.property⟩)

theorem edgeEvent_matchingKernels (K : FiniteColoredStructure (fun _ => Option L))
    (s : PatternStage (ProperCoordinate r) L) {Cell : ActualFace r K.size → Type*}
    (kernel : LayeredProductModel.Kernels (allEdges r K.size) Cell)
    (e : EdgeAlphabet (matchingGraph K.color (stageBase s)))
    (x : (A : ActualFace r K.size) → Cell A) :
    LayeredProductModel.edgeEvent (matchingGraph K.color (stageBase s))
        (matchingKernels K s kernel) e x =
      LayeredProductModel.edgeEvent (allEdges r K.size) kernel
        (fullEdge ⟨e.val, (matchingGraph K.color (stageBase s)).uniform e.val e.property⟩) x :=
  rfl

/-- The current matching graph inherits exactly the individual completion
bounds of the auxiliary candidate graph. -/
theorem SupportedCompletions.matching
    {K : FiniteColoredStructure (fun _ => Option L)}
    {before : List (PatternStage (ProperCoordinate r) L)}
    {Cell : ActualFace r K.size → Type*} [∀ A, Fintype (Cell A)]
    {μ : (A : ActualFace r K.size) → FinLaw (Cell A)}
    {kernel : LayeredProductModel.Kernels (allEdges r K.size) Cell} {ρ : ℝ}
    (h : SupportedCompletions K before μ kernel ρ)
    {s : PatternStage (ProperCoordinate r) L} (hs : s ∈ before)
    (e : EdgeAlphabet (matchingGraph K.color (stageBase s))) :
    ∀ input : Old (β := fun A => Cell (orderedFace (matchingGraph K.color (stageBase s)) e A))
      s.input,
      0 < (oldLaw (fun A => μ (orderedFace (matchingGraph K.color (stageBase s)) e A))
        s.input).weight input →
        ρ ≤ (futureLaw (fun A => μ (orderedFace (matchingGraph K.color (stageBase s)) e A))
          s.input).prob
          (fun heads => matchingKernels K s kernel e (assemble s.input input heads)) := by
  let d : RSubset r K.size :=
    ⟨e.val, (matchingGraph K.color (stageBase s)).uniform e.val e.property⟩
  exact h s hs d ((mem_matchingGraph K.color (stageBase s) d).mp e.property)

end

end GeneralUniformTuran.AuxiliaryProduct
