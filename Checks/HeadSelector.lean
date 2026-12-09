module

import GeneralUniformTuran.HeadProductSelector

/-!
# Expanded quantifiers of the head selector

The finite host and the positive bound are uniform in the configuration law.
The one colored embedding is fixed before sampling the configuration. The
claim is about the whole copy event, not separate edge probabilities.
-/

open GeneralUniformTuran UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

example {r n : ℕ} {Colors : ℕ → Type*} (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (fallback : ∀ q, Colors q)
    (hpattern : ∀ q, 0 < q → q < r → ∀ e : {e // e ∈ G.edges},
      ∀ I : Finset (Fin r), I.card = q →
        C q (I.map (e.val.orderEmbOfFin (G.uniform e.val e.property)).toEmbedding) = base q I)
    (H : Finset (ProperCoordinate r)) (hup : HeadShadowGeometry.UpwardClosed H)
    (hunique : ∀ A ∈ H, ∀ B : ProperCoordinate r,
      (⟨A.val.card, base A.val.card A.val⟩ : Σ q, Colors q) =
        ⟨B.val.card, base B.val.card B.val⟩ → A = B)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ T : FiniteColoredStructure Colors, ∃ η : ℝ, 0 < η ∧
      ∀ ν : FinLaw (Configuration r T.size),
        (∀ e : RSubset r T.size, ρ ≤ ν.prob (fun x => x e = true)) →
          HeadIndependentLaw.HeadIndependent T.color base H ν →
            ∃ f : ColoredEmbedding (r - 1) C T.color,
              η ≤ ν.prob (fun x => ∀ e ∈ G.edges,
                e.map f.toEmbedding ∈ x.toHypergraph.edges) :=
  HeadSelector.exists_copy_bound G C base fallback hpattern H hup hunique ρ hρ hρ₁

/-- For independently sampled actual face variables, head independence is
proved internally. The sole probability premise concerns individual rules. -/
example {r n : ℕ} {Colors : ℕ → Type*} (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (fallback : ∀ q, Colors q) (hpattern : PositionPartiteModel.CommonPattern G C base)
    (H : Finset (ProperCoordinate r)) (hup : HeadShadowGeometry.UpwardClosed H)
    (hunique : ∀ A ∈ H, ∀ B, CloneHeadGeometry.coordinateLabel base A =
      CloneHeadGeometry.coordinateLabel base B → A = B)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ T : FiniteColoredStructure Colors, ∃ η : ℝ, 0 < η ∧
      ∀ (Cell : ActualFace r T.size → Type*) [∀ s, Fintype (Cell s)]
        (μ : (s : ActualFace r T.size) → FinLaw (Cell s))
        (rule : HeadShadowGenerator.LocalRule
          (HeadIndependentLaw.matchingGraph T.color base) H Cell),
        (∀ e : PositionPartiteModel.EdgeAlphabet (HeadIndependentLaw.matchingGraph T.color base),
          ρ ≤ (FinLaw.pi μ).prob (fun x => HeadShadowGenerator.configuration
            (HeadIndependentLaw.matchingGraph T.color base) H rule x e = true)) →
        ∃ f : ColoredEmbedding (r - 1) C T.color,
          η ≤ (FinLaw.pi μ).prob (fun x => ∀ e : PositionPartiteModel.EdgeAlphabet G,
            HeadShadowGenerator.configuration (HeadIndependentLaw.matchingGraph T.color base)
              H rule x (PatternCopies.mappedPatternEdge G C base hpattern f e) = true) :=
  HeadSelector.exists_product_rule_bound G C base fallback hpattern H hup hunique ρ hρ hρ₁

end
