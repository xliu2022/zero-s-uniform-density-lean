module

import GeneralUniformTuran.IntervalReplication
import GeneralUniformTuran.IntervalOverlap

/-!
# Interval replication and dependence-free positive overlap

The two-block host has arbitrary colors on faces crossing its two blocks,
including such faces that also meet the common outside. Every increasing
block pair in the replicated host preserves all protected face colors.
The probability checks retain the same finite law for all events and impose
no independence assumption.
-/

open GeneralUniformTuran GeneralUniformTuran.IntervalReplication
open UniformTuran.Probability
open scoped BigOperators

universe u v w z

section Geometry

variable {L : Type u} {I : Type v} {R : Type w}
variable [LinearOrder L] [LinearOrder I] [LinearOrder R]
variable {Colors : ℕ → Type z}

example [Fintype L] [Fintype I] [Fintype R] (N : ℕ) :
    Fintype (BlockHost L I R N) := inferInstance

/-- The same actual block maps preserve every relevant face, with no bound
on how many vertices of a face may lie in the common outside. -/
example (Q N : ℕ)
    (C₁ : FaceColoring Colors (BlockHost L I R 1))
    (C₂ : FaceColoring Colors (BlockHost L I R 2))
    (hC : ∀ j : Fin 2, ∀ q, 0 < q → q ≤ Q →
      ∀ s : Finset (BlockHost L I R 1), s.card = q →
        C₂ q (s.map (single j).toEmbedding) = C₁ q s) :
    ∃ D : FaceColoring Colors (BlockHost L I R N),
      (∀ ι : Fin 2 ↪o Fin N, ∀ q, 0 < q → q ≤ Q →
        ∀ s : Finset (BlockHost L I R 2), s.card = q →
          D q (s.map (blockEmbedding ι).toEmbedding) = C₂ q s) ∧
      (2 ≤ N → ∀ j : Fin N, ∀ q, 0 < q → q ≤ Q →
        ∀ s : Finset (BlockHost L I R 1), s.card = q →
          D q (s.map (single j).toEmbedding) = C₁ q s) :=
  exists_replication C₁ C₂ hC N

/-- The natural maps on either side of a selected pair agree exactly. -/
example {N : ℕ} (i j : Fin N) (hij : i < j) :
    (single (L := L) (I := I) (R := R) (0 : Fin 2)).trans
      (blockEmbedding (pairIndex i j hij)) = single i ∧
    (single (L := L) (I := I) (R := R) (1 : Fin 2)).trans
      (blockEmbedding (pairIndex i j hij)) = single j := by
  simp

/-- The equality concerns the transported faces used in the copy events. -/
example {N : ℕ} (i j : Fin N) (hij : i < j)
    (s : Finset (BlockHost L I R 1)) :
    (s.map (single (0 : Fin 2)).toEmbedding).map
        (blockEmbedding (pairIndex i j hij)).toEmbedding = s.map (single i).toEmbedding := by
  simp

end Geometry

section Probability

variable {Ω : Type u} [Fintype Ω]

example (μ : FinLaw Ω) {N : ℕ} (E : Fin N → Ω → Prop) :
    (∑ i, μ.prob (E i)) - 1 ≤
      ∑ p ∈ IntervalOverlap.pairs N, μ.prob (fun ω => E p.1 ω ∧ E p.2 ω) :=
  IntervalOverlap.sum_pair_prob_ge μ E

/-- A fixed pair has the positive quantitative bound from interval duplication. -/
example (μ : FinLaw Ω) {N : ℕ} (hN : 2 ≤ N)
    (E : Fin N → Ω → Prop) (δ : ℝ) (hδ : 1 < (N : ℝ) * δ)
    (hE : ∀ i, δ ≤ μ.prob (E i)) :
    ∃ i j : Fin N, i < j ∧
      0 < ((N : ℝ) * δ - 1) / (N.choose 2 : ℝ) ∧
      ((N : ℝ) * δ - 1) / (N.choose 2 : ℝ) ≤ μ.prob (fun ω => E i ω ∧ E j ω) :=
  IntervalOverlap.exists_positive_pair μ hN E δ hδ hE

end Probability

/-- The replication count and lower bound precede the law and the events. -/
example {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ {Ω : Type u} [Fintype Ω] (μ : FinLaw Ω) (E : Fin N → Ω → Prop),
        (∀ i, δ ≤ μ.prob (E i)) →
        ∃ i j : Fin N, i < j ∧ ε ≤ μ.prob (fun ω => E i ω ∧ E j ω) :=
  IntervalOverlap.exists_uniform_overlap_bound hδ
