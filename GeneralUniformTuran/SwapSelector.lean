/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.IntervalSelector
public import GeneralUniformTuran.AdjacentSwapStructure

/-!
# Distribution properties under an allowed adjacent transposition

If no required edge contains both consecutive vertices, the transposed
colored hypergraph embeds in the union of two interval copies. The interval
duplication theorem and inheritance then give its distribution property.
-/

@[expose] public section

namespace GeneralUniformTuran.Selector

open UniformTuran IntervalReplication
open scoped Classical

noncomputable section

universe u v w

variable {Colors : ℕ → Type u} {Left : Type v} {Right : Type w}
variable [LinearOrder Left] [LinearOrder Right] [Fintype Left] [Fintype Right]
variable [DecidableEq (BlockHost Left (Fin 2) Right 1)]
variable {r Q : ℕ}

/-- Transposing consecutive vertices preserves a uniform bound whenever
no required edge contains both vertices. Colors are relabeled by the same swap. -/
theorem HasUniformCopyBound.adjacent_swap
    {C : FaceColoring Colors (BlockHost Left (Fin 2) Right 1)}
    {L : UHypergraph r (BlockHost Left (Fin 2) Right 1)} {ρ : ℝ}
    (hL : HasUniformCopyBound Q C L ρ)
    (hsep : ∀ e ∈ L.edges, ¬(AdjacentSwapStructure.middle 0 ∈ e ∧
      AdjacentSwapStructure.middle 1 ∈ e)) :
    HasUniformCopyBound Q
      (pullbackColoring C AdjacentSwapStructure.swapMiddle.toEmbedding)
      (L.map AdjacentSwapStructure.swapMiddle.toEmbedding) ρ := by
  let fallback : ∀ q, Colors q := fun q => C q ∅
  let D : FaceColoring Colors (BlockHost Left (Fin 2) Right 2) :=
    AdjacentSwapStructure.duplicatedColor C fallback
  let M : UHypergraph r (BlockHost Left (Fin 2) Right 2) := {
    edges := (L.map (single 0).toEmbedding).edges ∪ (L.map (single 1).toEmbedding).edges
    uniform := by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact (L.map (single 0).toEmbedding).uniform e he
      · exact (L.map (single 1).toEmbedding).uniform e he }
  have hC : ∀ j : Fin 2, Preserves Q C D (single j).toEmbedding :=
    AdjacentSwapStructure.preserves_single Q C fallback
  have hEdges : M.edges ⊆ (L.map (single 0).toEmbedding).edges ∪
      (L.map (single 1).toEmbedding).edges := by intro e he; exact he
  have hM : HasUniformCopyBound Q D M ρ := by
    apply HasUniformCopyBound.interval_duplication (Colors := Colors)
      (Left := Left) (Middle := Fin 2) (Right := Right)
      (Q := Q) (C₁ := C) (C₂ := D) (L := L) (M := M) (ρ := ρ)
    · exact hL
    · exact hC
    · exact hEdges
  apply HasUniformCopyBound.of_embedding
    (L := L.map AdjacentSwapStructure.swapMiddle.toEmbedding) (M := M) hM
    (AdjacentSwapStructure.swapColoredEmbedding Q C fallback)
  intro e he
  obtain ⟨a, ha, rfl⟩ := UHypergraph.mem_map.mp he
  obtain ⟨j, hmap⟩ := AdjacentSwapStructure.map_swapped_face a (hsep a ha)
  change (a.map AdjacentSwapStructure.swapMiddle.toEmbedding).map
    AdjacentSwapStructure.swapEmbedding.toEmbedding ∈ M.edges
  rw [hmap]
  change a.map (single j).toEmbedding ∈
    (L.map (single 0).toEmbedding).edges ∪ (L.map (single 1).toEmbedding).edges
  fin_cases j
  · exact Finset.mem_union_left _ (UHypergraph.mem_map.mpr ⟨a, ha, rfl⟩)
  · exact Finset.mem_union_right _ (UHypergraph.mem_map.mpr ⟨a, ha, rfl⟩)

/-- The distribution property is invariant under each allowed adjacent swap. -/
theorem DistributionProperty.adjacent_swap
    {C : FaceColoring Colors (BlockHost Left (Fin 2) Right 1)}
    {L : UHypergraph r (BlockHost Left (Fin 2) Right 1)}
    (hL : DistributionProperty Q C L)
    (hsep : ∀ e ∈ L.edges, ¬(AdjacentSwapStructure.middle 0 ∈ e ∧
      AdjacentSwapStructure.middle 1 ∈ e)) :
    DistributionProperty Q
      (pullbackColoring C AdjacentSwapStructure.swapMiddle.toEmbedding)
      (L.map AdjacentSwapStructure.swapMiddle.toEmbedding) := by
  intro ρ hρ hρ₁
  exact (hL ρ hρ hρ₁).adjacent_swap hsep

end

end GeneralUniformTuran.Selector
