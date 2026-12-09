/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.SelectorModel
public import GeneralUniformTuran.ColoredJointExtension
public import GeneralUniformTuran.IntervalReplication
public import GeneralUniformTuran.IntervalOverlap

/-!
# Interval duplication preserves the distribution property

Ramsey homogenization makes every natural one-block copy good. The probability
overlap estimate then selects two blocks whose entire edge patterns occur
together. All choices of hosts and positive bounds precede the input law.
-/

@[expose] public section

namespace GeneralUniformTuran.Selector

open UniformTuran UniformTuran.Probability IntervalReplication ColoredRamsey
open scoped Classical

noncomputable section

universe u v w z

variable {Colors : ℕ → Type u} {Left : Type v} {Middle : Type w} {Right : Type z}
variable [LinearOrder Left] [LinearOrder Middle] [LinearOrder Right]
variable [DecidableEq (BlockHost Left Middle Right 1)]
variable [DecidableEq (BlockHost Left Middle Right 2)]
variable {r Q n N : ℕ}

/-- If each required edge lies in one of the two original copies, occurrence
of both patterns implies occurrence of the prescribed two-block pattern. -/
theorem copyEvent_two_blocks
    (L : UHypergraph r (BlockHost Left Middle Right 1))
    (M : UHypergraph r (BlockHost Left Middle Right 2))
    (hM : M.edges ⊆ (L.map (single 0).toEmbedding).edges ∪
      (L.map (single 1).toEmbedding).edges)
    (ι : Fin 2 ↪o Fin N) (f : BlockHost Left Middle Right N ↪ Fin n)
    (x : Configuration r n)
    (h : ∀ j : Fin 2, copyEvent L ((single (ι j)).toEmbedding.trans f) x) :
    copyEvent M ((blockEmbedding ι).toEmbedding.trans f) x := by
  intro e he
  rcases Finset.mem_union.mp (hM he) with he | he
  · obtain ⟨d, hd, rfl⟩ := UHypergraph.mem_map.mp he
    rw [← Finset.map_map, map_single_pair]
    simpa only [← Finset.map_map] using h 0 d hd
  · obtain ⟨d, hd, rfl⟩ := UHypergraph.mem_map.mp he
    rw [← Finset.map_map, map_single_pair]
    simpa only [← Finset.map_map] using h 1 d hd

variable [Fintype Left] [Fintype Middle] [Fintype Right]

/-- Duplicating a consecutive interval retains a positive uniform copy bound.
The two-block colors are arbitrary subject to agreement on both one-block copies. -/
theorem HasUniformCopyBound.interval_duplication
    {C₁ : FaceColoring Colors (BlockHost Left Middle Right 1)}
    {C₂ : FaceColoring Colors (BlockHost Left Middle Right 2)}
    {L : UHypergraph r (BlockHost Left Middle Right 1)}
    {M : UHypergraph r (BlockHost Left Middle Right 2)} {ρ : ℝ}
    (hL : HasUniformCopyBound Q C₁ L ρ)
    (hC : ∀ j : Fin 2, Preserves Q C₁ C₂ (single j).toEmbedding)
    (hM : M.edges ⊆ (L.map (single 0).toEmbedding).edges ∪
      (L.map (single 1).toEmbedding).edges) :
    HasUniformCopyBound Q C₂ M ρ := by
  obtain ⟨B, δ, hδ, hB⟩ := hL
  obtain ⟨N, hN, ε, hε, hoverlap⟩ :=
    IntervalOverlap.exists_uniform_overlap_bound.{0} hδ
  let fallback : ∀ q, Colors q := fun q => C₂ q ∅
  let D : FaceColoring Colors (BlockHost Left Middle Right N) :=
    replicatedColor C₂ N fallback
  let T := ColoredJointExtension.color B.color D
  let b : ColoredEmbedding Q B.color T := ColoredJointExtension.left Q B.color D
  let d : ColoredEmbedding Q D T := ColoredJointExtension.right Q B.color D
  obtain ⟨U, hU⟩ := exists_generic_embedding_colored_ramsey Q C₁ T Bool
  refine ⟨U, ε, hε, ?_⟩
  intro ν hν
  let χ : ColoredEmbedding Q C₁ U.color → Bool :=
    fun f => decide (δ ≤ ν.prob (copyEvent L f.toEmbedding))
  obtain ⟨f, c, hf⟩ := hU χ
  let bf := b.trans f
  let df := d.trans f
  obtain ⟨g, hg⟩ := hB (ν.restrict bf.toEmbedding) (hν.restrict bf.toEmbedding)
  have hgood : δ ≤ ν.prob (copyEvent L (g.trans bf).toEmbedding) := by
    simpa only [prob_copyEvent_restrict, ColoredEmbedding.trans_toEmbedding] using hg
  have hcomp : (g.trans b).trans f = g.trans bf := by ext v; rfl
  have hc : c = true := by
    rw [← hf (g.trans b), hcomp]
    exact decide_eq_true hgood
  let s : Fin N → ColoredEmbedding Q C₁ D :=
    singleColoredEmbedding C₁ C₂ hC hN fallback
  let E : Fin N → Configuration r U.size → Prop :=
    fun j => copyEvent L ((s j).trans df).toEmbedding
  have hE : ∀ j, δ ≤ ν.prob (E j) := by
    intro j
    have h := (hf ((s j).trans d)).trans hc
    have hcomp' : ((s j).trans d).trans f = (s j).trans df := by ext v; rfl
    rw [hcomp'] at h
    exact of_decide_eq_true h
  obtain ⟨i, j, hij, hp⟩ := hoverlap ν E hE
  let p := pairColoredEmbedding C₁ C₂ hC N fallback (pairIndex i j hij)
  refine ⟨p.trans df, hp.trans (ν.prob_mono ?_)⟩
  intro x hx
  apply copyEvent_two_blocks L M hM (pairIndex i j hij) df.toEmbedding x
  intro k
  fin_cases k
  · change copyEvent L ((single i).toEmbedding.trans df.toEmbedding) x
    exact hx.1
  · change copyEvent L ((single j).toEmbedding.trans df.toEmbedding) x
    exact hx.2

/-- The complete distribution property is closed under interval duplication. -/
theorem DistributionProperty.interval_duplication
    {C₁ : FaceColoring Colors (BlockHost Left Middle Right 1)}
    {C₂ : FaceColoring Colors (BlockHost Left Middle Right 2)}
    {L : UHypergraph r (BlockHost Left Middle Right 1)}
    {M : UHypergraph r (BlockHost Left Middle Right 2)}
    (hL : DistributionProperty Q C₁ L)
    (hC : ∀ j : Fin 2, Preserves Q C₁ C₂ (single j).toEmbedding)
    (hM : M.edges ⊆ (L.map (single 0).toEmbedding).edges ∪
      (L.map (single 1).toEmbedding).edges) :
    DistributionProperty Q C₂ M := by
  intro ρ hρ hρ₁
  exact (hL ρ hρ hρ₁).interval_duplication hC hM

end

end GeneralUniformTuran.Selector
