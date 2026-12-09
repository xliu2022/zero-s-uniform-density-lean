/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.CloneInjectionFactor
public import GeneralUniformTuran.ClonePlacementModel
public import GeneralUniformTuran.CloneLawComparison

/-!
# The fully split bound in an actual large clone structure

The positive starting constant is chosen before the number of candidate clones
and before the canonization error. A common extension and actual law
canonization transfer the simultaneous split bound to every injective choice
in the large blocks. The selected restriction also retains the homogeneous
copy-law property needed for subsequent inverse splitting.
-/

@[expose] public section

namespace GeneralUniformTuran.ClonePlacementSelector

open UniformTuran UniformTuran.Probability Selector ColoredLaw
open ClonePlacementModel
open scoped Classical

noncomputable section

variable {r n M N : ℕ} {Colors : ℕ → Type*}

local instance : DecidableEq (Host n M) := LinearOrder.toDecidableEq

/-- The actual clone structure, increasingly enumerated by a finite ordinal. -/
def hostStructure (C : FaceColoring Colors (Fin n)) (fallback : ∀ q, Colors q) (M : ℕ) :
    FiniteColoredStructure Colors :=
  ColoredRamsey.normalize (CloneStructures.coloring C (fun _ => M) fallback)

def canonicalEmbedding (Q : ℕ) (C : FaceColoring Colors (Fin n))
    (fallback : ∀ q, Colors q) (M : ℕ) :
    ColoredEmbedding Q (CloneStructures.coloring C (fun _ => M) fallback)
      (hostStructure C fallback M).color :=
  ColoredRamsey.normalizeFrom Q _

@[simp] theorem hostStructure_size (C : FaceColoring Colors (Fin n))
    (fallback : ∀ q, Colors q) (M : ℕ) : (hostStructure C fallback M).size = n * M := by
  change Fintype.card (Host n M) = n * M
  simp

/-- Factoring the block injections transports each actual split edge to its
specified placement, and hence transports exactly the whole required graph. -/
theorem graph_eq_map_of_factor (G : UHypergraph r (Fin n))
    (s : Fin n → Fin r ↪ Fin M) (σ : Fin n → Equiv.Perm (Fin r))
    (f : Fin n → Fin r ↪o Fin M) (hf : ∀ v i, f v (σ v i) = s v i) :
    graph G (fun v i => s v i) =
      (CloneSplitting.graph G σ).map (CloneStructures.blockEmbedding f).toEmbedding := by
  have h := graph_map_blocks G (fun v i => σ v i) f
  rw [graph_permutation] at h
  have hfun : (fun v i => f v (σ v i)) = (fun v i => s v i) := by
    funext v i
    exact hf v i
  rw [hfun] at h
  exact h.symm

theorem prob_placement_eq_split (G : UHypergraph r (Fin n))
    (s : Fin n → Fin r ↪ Fin M) (σ : Fin n → Equiv.Perm (Fin r))
    (f : Fin n → Fin r ↪o Fin M) (hf : ∀ v i, f v (σ v i) = s v i)
    (ν : FinLaw (Configuration r N)) (g : Host n M ↪ Fin N) :
    ν.prob (copyEvent (graph G (fun v i => s v i)) g) =
      ν.prob (copyEvent (CloneSplitting.graph G σ)
        ((CloneStructures.blockEmbedding f).toEmbedding.trans g)) := by
  rw [graph_eq_map_of_factor G s σ f hf]
  exact ν.prob_congr (fun x => copyEvent_map _ _ _ x)

/-- A fixed positive constant works for all sufficiently large clone blocks
and every positive canonization error. Both the event bounds and the same-type
law comparisons hold in one actual selected restriction. -/
theorem exists_initial_bound (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (fallback : ∀ q, Colors q) (hpattern : PositionPartiteModel.CommonPattern G C base)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ M : ℕ, r ≤ M → ∀ ε : ℝ, 0 < ε →
        ∃ T : FiniteColoredStructure Colors,
          ∀ ν : FinLaw (Configuration r T.size), EdgeMarginals ν ρ →
            ∃ f : ColoredEmbedding (r - 1) (hostStructure C fallback M).color T.color,
              EdgeMarginals (ν.restrict f.toEmbedding) ρ ∧
              CopyHomogeneous (r - 1) r (hostStructure C fallback M).size
                (hostStructure C fallback M) (ν.restrict f.toEmbedding) ε ∧
              ∀ s : Fin n → Fin r ↪ Fin M,
                δ - ε ≤ (ν.restrict f.toEmbedding).prob
                  (copyEvent (graph G (fun v i => s v i))
                    (canonicalEmbedding (r - 1) C fallback M).toEmbedding) := by
  obtain ⟨B, δ₀, hδ₀, hB⟩ :=
    CloneSplitting.exists_simultaneous_split_copy_bound G C base fallback hpattern ρ hρ hρ₁
  let δ := min δ₀ 1
  refine ⟨δ, lt_min hδ₀ zero_lt_one, min_le_right _ _, ?_⟩
  intro M hM ε hε
  let J := hostStructure C fallback M
  let j := canonicalEmbedding (r - 1) C fallback M
  obtain ⟨A, ⟨b⟩, ⟨c⟩⟩ := ColoredJointExtension.exists_joint_extension (r - 1) B.color J.color
  obtain ⟨T, hT⟩ := exists_copyHomogeneous (r - 1) r J.size A hε
  refine ⟨T, ?_⟩
  intro ν hν
  obtain ⟨f, hf⟩ := hT ν
  let μ := ν.restrict f.toEmbedding
  have hμ : EdgeMarginals μ ρ := hν.restrict f.toEmbedding
  obtain ⟨g, hg⟩ := hB (μ.restrict b.toEmbedding) (hμ.restrict b.toEmbedding)
  refine ⟨c.trans f, hν.restrict _, ?_, ?_⟩
  · have h := hf.restrict c
    simpa only [FinLaw.restrict_restrict, ColoredEmbedding.trans_toEmbedding] using h
  · intro s
    obtain ⟨σ, k, hk⟩ := ClonePlacement.exists_block_factor s
    let e := CloneStructures.blockColoredEmbedding (r - 1) C fallback k
    have hcard : Fintype.card (CloneSplitting.SplitHost (Fin n) r) ≤ J.size := by
      change Fintype.card (CloneStructures.Host (Fin n) (fun _ => r)) ≤
        (hostStructure C fallback M).size
      rw [ClonePlacement.card_cloneHost, Fintype.card_fin, hostStructure_size]
      exact Nat.mul_le_mul_left n hM
    have hcompare := hf.compare hcard (CloneStructures.coloring C (fun _ => r) fallback)
      (g.trans b) ((e.trans j).trans c) (CloneSplitting.graph G σ)
    have hgood : δ ≤ μ.prob (copyEvent (CloneSplitting.graph G σ) (g.trans b).toEmbedding) := by
      have h := (min_le_left δ₀ 1).trans (hg σ)
      simpa only [prob_copyEvent_restrict, ColoredEmbedding.trans_toEmbedding] using h
    have hbound : δ - ε ≤ μ.prob
        (copyEvent (CloneSplitting.graph G σ) ((e.trans j).trans c).toEmbedding) := by
      have hdiff := (abs_le.mp hcompare).2
      linarith
    have heq : (ν.restrict (c.trans f).toEmbedding).prob
          (copyEvent (graph G (fun v i => s v i)) j.toEmbedding) =
        μ.prob (copyEvent (CloneSplitting.graph G σ) ((e.trans j).trans c).toEmbedding) := by
      rw [ColoredEmbedding.trans_toEmbedding, ← FinLaw.restrict_restrict]
      rw [prob_copyEvent_restrict]
      exact prob_placement_eq_split G s σ k hk μ (j.toEmbedding.trans c.toEmbedding)
    exact heq ▸ hbound

end

end GeneralUniformTuran.ClonePlacementSelector
