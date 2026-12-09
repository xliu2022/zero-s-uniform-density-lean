/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.HeadSelector
public import GeneralUniformTuran.PatternCopies

/-!
# A positive selector directly on the actual head-variable product

The fixed colored copy supplied by the head selector consists entirely of
matching edges. Its probability can therefore be read directly as joint
success of the actual local rules on the heterogeneous product space. No
auxiliary edge values occur in the event in the conclusion.
-/

@[expose] public section

namespace GeneralUniformTuran.HeadSelector

open UniformTuran UniformTuran.Probability PositionPartiteModel
open HeadIndependentLaw HeadShadowGeometry CloneHeadGeometry PatternCopies
open scoped Classical

noncomputable section

variable {r n : ℕ} {Colors : ℕ → Type*}

/-- A host and a positive bound force one fixed colored copy on which all
actual local rules succeed with uniformly positive product probability. -/
theorem exists_product_rule_bound (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (fallback : ∀ q, Colors q) (hpattern : CommonPattern G C base)
    (H : Finset (ProperCoordinate r)) (hup : UpwardClosed H)
    (hunique : ∀ A ∈ H, ∀ B, coordinateLabel base A = coordinateLabel base B → A = B)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ T : FiniteColoredStructure Colors, ∃ η : ℝ, 0 < η ∧
      ∀ (Cell : ActualFace r T.size → Type*) [∀ s, Fintype (Cell s)]
        (μ : (s : ActualFace r T.size) → FinLaw (Cell s))
        (rule : HeadShadowGenerator.LocalRule (matchingGraph T.color base) H Cell),
        (∀ e : EdgeAlphabet (matchingGraph T.color base),
          ρ ≤ (FinLaw.pi μ).prob (fun x =>
            HeadShadowGenerator.configuration (matchingGraph T.color base) H rule x e = true)) →
        ∃ f : ColoredEmbedding (r - 1) C T.color,
          η ≤ (FinLaw.pi μ).prob (fun x => ∀ e : EdgeAlphabet G,
            HeadShadowGenerator.configuration (matchingGraph T.color base) H rule x
              (mappedPatternEdge G C base hpattern f e) = true) := by
  obtain ⟨T, η, hη, hT⟩ :=
    exists_product_copy_bound G C base fallback hpattern H hup hunique ρ hρ hρ₁
  refine ⟨T, η, hη, ?_⟩
  intro Cell _ μ rule hallowed
  obtain ⟨f, hf⟩ := hT Cell μ rule hallowed
  refine ⟨f, ?_⟩
  rw [prob_copyEvent_generatedLaw G C base hpattern f H μ rule] at hf
  exact hf

end

end GeneralUniformTuran.HeadSelector
