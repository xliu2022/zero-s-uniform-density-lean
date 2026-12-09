/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.CloneLocalModel

/-!
# One actual clone merge in a canonized colored law

The row moments and the comparison between constant updates are deduced from
copy-event canonization of concrete one-clone and two-clone source structures.
The only probabilistic independence used here concerns the actual whole row
vectors. The head-shadow construction supplies that independence separately.
-/

@[expose] public section

namespace GeneralUniformTuran.ClonePlacementModel

open UniformTuran UniformTuran.Probability PositionPartiteModel
open scoped Classical BigOperators

noncomputable section

variable {r n M Q K : ℕ} {Colors : ℕ → Type*}

local instance (v : Fin n) :
    DecidableEq (CloneStructures.Host (Fin n) (CloneComparison.width v M 2)) :=
  LinearOrder.toDecidableEq

theorem rowIndicator_eq_oneGraph {N : ℕ} (G : UHypergraph r (Fin n))
    (a : Assignment r n M) (v : Fin n) (i : Fin r) (f : Host n M ↪ Fin N) :
    rowIndicator G a v f i = CloneComparison.rowIndicator v
      (oneGraph G a v (rowFamily G v i)) f := by
  funext t x
  unfold rowIndicator CloneComparison.rowIndicator
  rw [rowEvent_eq_oneGraph]

/-- Merge one vertex. The moment and diagonal-comparison bounds are proved
from the colored law, rather than assumed as separate hypotheses. -/
theorem merge_lower_of_copyHomogeneous (G : UHypergraph r (Fin n))
    (a : Assignment r n M) (v : Fin n)
    {A : FiniteColoredStructure Colors} (ν : FinLaw (Configuration r A.size))
    (C : FaceColoring Colors (Fin n)) (fallback : ∀ q, Colors q)
    (f : ColoredEmbedding Q (CloneStructures.coloring C (fun _ => M) fallback) A.color)
    {ε p : ℝ} (hε : 0 ≤ ε) (hp1 : p ≤ 1) (hM : 2 ≤ M)
    (hcanon : ColoredLaw.CopyHomogeneous Q r K A ν ε)
    (hcard : Fintype.card (Host n M) ≤ K)
    (hInd : ν.Independent (fun i x => fun t => rowIndicator G a v f.toEmbedding i t x))
    (hlower : ∀ z : Fin r → Fin M, Function.Injective z →
      p ≤ ν.prob (event G (Function.update a v z) f.toEmbedding)) (t : Fin M) :
    p - (r : ℝ) ^ 2 / M - Real.sqrt (1 / M + 4 * r * ε) - ε ≤
      ν.prob (event G (Function.update a v (fun _ => t)) f.toEmbedding) := by
  let t₀ : Fin M := ⟨0, by omega⟩
  let u₀ : Fin M := ⟨1, by omega⟩
  have h₀ : t₀ < u₀ := by change (0 : ℕ) < 1; omega
  let L (i : Fin r) := oneGraph G a v (rowFamily G v i)
  let α (i : Fin r) := ν.prob (CloneComparison.rowEvent v (L i) f.toEmbedding t₀)
  let γ (i : Fin r) := ν.prob (fun x =>
    CloneComparison.rowEvent v (L i) f.toEmbedding t₀ x ∧
      CloneComparison.rowEvent v (L i) f.toEmbedding u₀ x)
  have hMom (i : Fin r) : FiniteProbability.ApproximateSecondMomentPattern ν
      (rowIndicator G a v f.toEmbedding i) (α i) (γ i) ε := by
    rw [rowIndicator_eq_oneGraph]
    exact CloneComparison.approximateSecondMomentPattern_row
      hcanon C fallback v f hcard (L i) t₀ u₀ h₀
  have hbound (i : Fin r) : 0 ≤ γ i ∧ γ i ≤ α i ∧ α i ≤ 1 :=
    CloneComparison.reference_moment_bounds C fallback v f (L i) t₀ u₀
  have hdiag (s t : Fin M) :
      |ν.expect (fun x => outsideIndicator G a v f.toEmbedding x *
          ∏ i, rowIndicator G a v f.toEmbedding i s x) -
        ν.expect (fun x => outsideIndicator G a v f.toEmbedding x *
          ∏ i, rowIndicator G a v f.toEmbedding i t x)| ≤ ε := by
    rw [← prob_event_update G a ν v (fun _ => s),
      ← prob_event_update G a ν v (fun _ => t),
      event_constant_update_eq_oneGraph, event_constant_update_eq_oneGraph]
    exact CloneComparison.prob_row_close hcanon C fallback v f hcard
      (oneGraph G a v Finset.univ) s t
  have h := FiniteProbability.shared_choice_lower_of_distinct_choices ν
    (by omega : 0 < M) (rowIndicator G a v f.toEmbedding)
    (outsideIndicator G a v f.toEmbedding) hε hp1 hInd
    (rowIndicator_mem_Icc G a v f.toEmbedding)
    (fun x => (outsideIndicator_mem_Icc G a v f.toEmbedding x).1)
    (fun x => (outsideIndicator_mem_Icc G a v f.toEmbedding x).2) hMom
    (fun i => (hbound i).1) (fun i => (hbound i).2.1) (fun i => (hbound i).2.2)
    (fun z hz => by rw [← prob_event_update]; exact hlower z hz) hdiag t
  simpa only [Fintype.card_fin, ← prob_event_update] using h

end

end GeneralUniformTuran.ClonePlacementModel
