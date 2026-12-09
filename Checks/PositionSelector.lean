module

import GeneralUniformTuran.PositionSelector
import GeneralUniformTuran.SimultaneousSelector

/-!
# Expanded quantifiers of the general position selector

The statement uses the upstream position-consistency predicate and actual
configuration edge marginals. The host and the positive bound precede the law;
the increasing colored copy precedes the sampled configuration.
-/

open GeneralUniformTuran GeneralUniformTuran.PositionPartiteModel
open UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

example {r : ℕ} {V : Type} [LinearOrder V] [Fintype V] {Colors : ℕ → Type}
    (G : UHypergraph r V) (hr : 0 < r) (hG : UHypergraph.PositionConsistent 1 G)
    (C : FaceColoring Colors V) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : ∀ q, 0 < q → q < r → ∀ e : {e // e ∈ G.edges},
      ∀ I : Finset (Fin r), I.card = q →
        C q (I.map (e.val.orderEmbOfFin (G.uniform e.val e.property)).toEmbedding) = base q I)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ B : FiniteColoredStructure Colors, ∃ δ : ℝ, 0 < δ ∧
      ∀ ν : FinLaw (Configuration r B.size),
        (∀ e : RSubset r B.size, ρ ≤ ν.prob (fun x => x e = true)) →
          ∃ f : ColoredEmbedding (r - 1) C B.color,
            δ ≤ ν.prob (fun x => ∀ e ∈ G.edges, e.map f.toEmbedding ∈ x.toHypergraph.edges) :=
  distributionProperty_of_positionConsistent G hr hG C base hpattern ρ hρ hρ₁

/-- The conclusion gives separate probabilities on one copy, with no
independence premise and no intersection-probability conclusion. -/
example {r Q : ℕ} {V ι : Type} [LinearOrder V] [Fintype V] [Fintype ι]
    {Colors : ℕ → Type} (C : FaceColoring Colors V) (L : ι → UHypergraph r V)
    (hL : ∀ i, Selector.DistributionProperty Q C (L i))
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ B : FiniteColoredStructure Colors, ∃ δ : ℝ, 0 < δ ∧
      ∀ ν : FinLaw (Configuration r B.size),
        (∀ e : RSubset r B.size, ρ ≤ ν.prob (fun x => x e = true)) →
          ∃ f : ColoredEmbedding Q C B.color, ∀ i,
            δ ≤ ν.prob (fun x => ∀ e ∈ (L i).edges,
              e.map f.toEmbedding ∈ x.toHypergraph.edges) :=
  Selector.DistributionProperty.simultaneous hL ρ hρ hρ₁

end
