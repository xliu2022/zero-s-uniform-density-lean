/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.SelectorModel
public import GeneralUniformTuran.ColoredJointExtension

/-!
# Empty required edge sets

The full colored vertex structure is still retained. Since no edges are
required, its normalized copy succeeds with probability one under every law.
-/

@[expose] public section

namespace GeneralUniformTuran.Selector

open UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

universe u v

variable {Colors : ℕ → Type u} {V : Type v} [LinearOrder V] [Fintype V]
variable {r Q : ℕ} {C : FaceColoring Colors V} {G : UHypergraph r V}

theorem HasUniformCopyBound.of_edges_empty (hG : G.edges = ∅) (ρ : ℝ) :
    HasUniformCopyBound Q C G ρ := by
  refine ⟨ColoredRamsey.normalize C, 1, zero_lt_one, ?_⟩
  intro ν _
  refine ⟨ColoredRamsey.normalizeFrom Q C, ?_⟩
  have hp : ν.prob (copyEvent G (ColoredRamsey.normalizeFrom Q C).toEmbedding) = 1 := by
    have hevent : copyEvent G (ColoredRamsey.normalizeFrom Q C).toEmbedding =
        (fun _ => True) := by
      funext x
      simp [copyEvent, hG]
    rw [hevent]
    exact ν.prob_true
  exact hp.ge

theorem DistributionProperty.of_edges_empty (hG : G.edges = ∅) :
    DistributionProperty Q C G := by
  intro ρ _ _
  exact HasUniformCopyBound.of_edges_empty hG ρ

end

end GeneralUniformTuran.Selector
