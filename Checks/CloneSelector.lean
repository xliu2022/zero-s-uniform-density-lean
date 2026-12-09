module

import GeneralUniformTuran.CloneSelector
import GeneralUniformTuran.ColoredCopyCanonization

/-!
# Actual split variants and same-type copy probabilities

All split variants use one fixed copy and separate success events. Canonization
is applied to actual restrictions of a law, without conditioning on an event.
-/

open GeneralUniformTuran GeneralUniformTuran.CloneSplitting
open UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

section Clones

variable {r : ℕ} {V : Type} [LinearOrder V] [Fintype V]
local instance : DecidableEq (SplitHost V r) := LinearOrder.toDecidableEq

example {Colors : ℕ → Type} (G : UHypergraph r V) (C : FaceColoring Colors V)
    (base : ∀ q, Finset (Fin r) → Colors q) (fallback : ∀ q, Colors q)
    (hpattern : PositionPartiteModel.CommonPattern G C base)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ B : FiniteColoredStructure Colors, ∃ δ : ℝ, 0 < δ ∧
      ∀ ν : FinLaw (Configuration r B.size),
        (∀ e : RSubset r B.size, ρ ≤ ν.prob (fun x => x e = true)) →
          ∃ f : ColoredEmbedding (r - 1)
              (CloneStructures.coloring C (fun _ => r) fallback) B.color,
            ∀ σ : V → Equiv.Perm (Fin r),
              δ ≤ ν.prob (fun x => ∀ e ∈ (graph G σ).edges,
                e.map f.toEmbedding ∈ x.toHypergraph.edges) :=
  exists_simultaneous_split_copy_bound G C base fallback hpattern ρ hρ hρ₁

end Clones

example {Colors : ℕ → Type} (Q r K : ℕ) (A : FiniteColoredStructure Colors)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FiniteColoredStructure Colors, ∀ ν : FinLaw (Configuration r B.size),
      ∃ f : ColoredEmbedding Q A.color B.color,
        ∀ q, q ≤ K → ∀ C : FaceColoring Colors (Fin q),
          ∀ g h : ColoredEmbedding Q C A.color, ∀ L : UHypergraph r (Fin q),
            |(ν.restrict f.toEmbedding).prob
                (fun x => ∀ e ∈ L.edges, e.map g.toEmbedding ∈ x.toHypergraph.edges) -
              (ν.restrict f.toEmbedding).prob
                (fun x => ∀ e ∈ L.edges, e.map h.toEmbedding ∈ x.toHypergraph.edges)| ≤ ε :=
  ColoredLaw.exists_colored_copy_canonization Q r K A hε

end
