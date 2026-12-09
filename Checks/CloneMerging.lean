module

import GeneralUniformTuran.CloneMergeStep
import GeneralUniformTuran.CloneMergeInduction
import GeneralUniformTuran.CloneRowIndependence

/-!
# Actual event statements used by clone merging

The one-vertex statement assumes copy-law homogeneity and whole-row
independence, with no separate moment or diagonal-comparison certificate.
The row-independence statement derives the required condition for arbitrary
placements from the natural head-law condition on the colored pattern.
-/

open GeneralUniformTuran UniformTuran UniformTuran.Probability
open GeneralUniformTuran.ClonePlacementModel
open scoped Classical

noncomputable section

example {r n M Q K : ℕ} {Colors : ℕ → Type*}
    (G : UHypergraph r (Fin n)) (a : Assignment r n M) (v : Fin n)
    {A : FiniteColoredStructure Colors} (ν : FinLaw (Configuration r A.size))
    (C : FaceColoring Colors (Fin n)) (fallback : ∀ q, Colors q)
    (f : ColoredEmbedding Q (CloneStructures.coloring C (fun _ => M) fallback) A.color)
    {ε p : ℝ} (hε : 0 ≤ ε) (hp1 : p ≤ 1) (hM : 2 ≤ M)
    (hcanon : ColoredLaw.CopyHomogeneous Q r K A ν ε)
    (hcard : Fintype.card (Host n M) ≤ K)
    (hInd : ν.Independent (fun i x => fun t => rowIndicator G a v f.toEmbedding i t x))
    (hlower : ∀ z : Fin r → Fin M, Function.Injective z →
      p ≤ ν.prob (event G (Function.update a v z) f.toEmbedding)) :
    ∀ t : Fin M, p - (r : ℝ) ^ 2 / M - Real.sqrt (1 / M + 4 * r * ε) - ε ≤
      ν.prob (fun x => ∀ e : PositionPartiteModel.EdgeAlphabet G,
        (edge G (Function.update a v (fun _ => t)) e).map f.toEmbedding ∈
          x.toHypergraph.edges) :=
  merge_lower_of_copyHomogeneous G a v ν C fallback f hε hp1 hM
    hcanon hcard hInd hlower

example {r n M N : ℕ} {Colors : ℕ → Type*}
    (G : UHypergraph r (Fin n)) (a : Assignment r n M) (v : Fin n)
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : PositionPartiteModel.CommonPattern G C base) (fallback : ∀ q, Colors q)
    (D : FaceColoring Colors (Fin N))
    (f : ColoredEmbedding (r - 1) (CloneStructures.coloring C (fun _ => M) fallback) D)
    (H : Finset (ProperCoordinate r)) (hup : HeadShadowGeometry.UpwardClosed H)
    (hunique : ∀ A ∈ H, ∀ B, CloneHeadGeometry.coordinateLabel base A =
      CloneHeadGeometry.coordinateLabel base B → A = B)
    (ν : FinLaw (Configuration r N)) (hν : HeadIndependentLaw.HeadIndependent D base H ν) :
    ν.Independent (fun i x => fun t =>
      if ∀ e : PositionPartiteModel.EdgeAlphabet G,
        PositionPartiteModel.orderedEdge G e i = v →
          (edge G (Function.update a v (fun _ => t)) e).map f.toEmbedding ∈
            x.toHypergraph.edges then (1 : ℝ) else 0) :=
  by
    convert CloneRowIndependence.rowIndicators_independent G a v C base hpattern
      fallback D f H hup hunique ν hν using 1
    funext i x t
    unfold rowIndicator rowEvent
    split_ifs <;> rfl

end
