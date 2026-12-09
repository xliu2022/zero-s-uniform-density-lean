/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.IntervalReplication
public import GeneralUniformTuran.ProjectedFaceColoring
public import Mathlib.Data.Fin.Rev

/-!
# Realizing a swap of two consecutive vertices inside two interval copies

The two middle vertices are duplicated in their original order. The swapped
structure embeds increasingly by taking the second vertex of the first copy
and the first vertex of the second copy. Projection to the original interval
determines all relevant face colors. If no edge contains both middle vertices,
every edge of this swapped copy belongs to one of the two original copies.
-/

@[expose] public section

namespace GeneralUniformTuran.AdjacentSwapStructure

open Finset IntervalReplication
open scoped Classical

noncomputable section

universe u v w

variable {L : Type u} {R : Type v}

/-- One of the two vertices in the single middle block. -/
def middle (i : Fin 2) : BlockHost L (Fin 2) R 1 :=
  toLex (Sum.inr (toLex (Sum.inl (toLex (0, i)))))

/-- Interchange the two middle positions and keep the outside vertices fixed. -/
def swapMap : BlockHost L (Fin 2) R 1 → BlockHost L (Fin 2) R 1 :=
  fun v => match ofLex v with
  | Sum.inl l => toLex (Sum.inl l)
  | Sum.inr v => match ofLex v with
    | Sum.inl p =>
      toLex (Sum.inr (toLex (Sum.inl (toLex ((ofLex p).1, Fin.rev (ofLex p).2)))))
    | Sum.inr r => toLex (Sum.inr (toLex (Sum.inr r)))

@[simp] theorem swapMap_swapMap (v : BlockHost L (Fin 2) R 1) :
    swapMap (swapMap v) = v := by
  rcases v with l | (⟨j, i⟩ | r)
  · rfl
  · change (toLex (Sum.inr (toLex (Sum.inl (toLex (j, Fin.rev (Fin.rev i)))))) :
      BlockHost L (Fin 2) R 1) = toLex (Sum.inr (toLex (Sum.inl (toLex (j, i)))))
    rw [Fin.rev_rev]
  · rfl

/-- The actual relabeling that swaps the consecutive pair. -/
def swapMiddle : Equiv.Perm (BlockHost L (Fin 2) R 1) where
  toFun := swapMap
  invFun := swapMap
  left_inv := swapMap_swapMap
  right_inv := swapMap_swapMap

@[simp] theorem swapMiddle_apply (v : BlockHost L (Fin 2) R 1) :
    swapMiddle v = swapMap v := rfl

@[simp] theorem swapMiddle_middle (i : Fin 2) :
    swapMiddle (middle (L := L) (R := R) i) = middle (Fin.rev i) := rfl

@[simp] theorem swapMiddle_involutive (v : BlockHost L (Fin 2) R 1) :
    swapMiddle (swapMiddle v) = v := swapMap_swapMap v

/-- Put target position `i` into block `i`, at its original position `rev i`. -/
def swapEmbeddingMap : BlockHost L (Fin 2) R 1 → BlockHost L (Fin 2) R 2 :=
  fun v => match ofLex v with
  | Sum.inl l => toLex (Sum.inl l)
  | Sum.inr v => match ofLex v with
    | Sum.inl p =>
      toLex (Sum.inr (toLex (Sum.inl (toLex ((ofLex p).2, Fin.rev (ofLex p).2)))))
    | Sum.inr r => toLex (Sum.inr (toLex (Sum.inr r)))

variable [LinearOrder L] [LinearOrder R]

/-- The swapped order occurs as a genuinely increasing subset of two copies. -/
def swapEmbedding : BlockHost L (Fin 2) R 1 ↪o BlockHost L (Fin 2) R 2 :=
  OrderEmbedding.ofStrictMono swapEmbeddingMap (by
    intro x y hxy
    change Sum.Lex (· < ·) (Sum.Lex (Prod.Lex (· < ·) (· < ·)) (· < ·)) x y at hxy
    change Sum.Lex (· < ·) (Sum.Lex (Prod.Lex (· < ·) (· < ·)) (· < ·))
      (swapEmbeddingMap x) (swapEmbeddingMap y)
    cases hxy with
    | inl h => exact Sum.Lex.inl h
    | sep _ b =>
      rcases b with p | r <;> exact Sum.Lex.sep _ _
    | inr h =>
      cases h with
      | inr h => exact Sum.Lex.inr (Sum.Lex.inr h)
      | sep _ _ => exact Sum.Lex.inr (Sum.Lex.sep _ _)
      | inl h =>
        cases h with
        | left _ _ hij => omega
        | right _ h => exact Sum.Lex.inr (Sum.Lex.inl (Prod.Lex.left _ _ h)))

@[simp] theorem swapEmbedding_apply (v : BlockHost L (Fin 2) R 1) :
    swapEmbedding v = swapEmbeddingMap v := rfl

@[simp] theorem collapse_single (j : Fin 2) (v : BlockHost L (Fin 2) R 1) :
    collapse (single j v) = v := by
  rcases v with l | (⟨k, i⟩ | r)
  · rfl
  · have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl
  · rfl

@[simp] theorem collapse_swapEmbedding (v : BlockHost L (Fin 2) R 1) :
    collapse (swapEmbedding v) = swapMiddle v := by
  rcases v with l | (⟨j, i⟩ | r)
  · rfl
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  · rfl

variable {Colors : ℕ → Type w}

/-- Colors on the two copies, obtained by forgetting the copy index. -/
def duplicatedColor (C : FaceColoring Colors (BlockHost L (Fin 2) R 1))
    (fallback : ∀ q, Colors q) : FaceColoring Colors (BlockHost L (Fin 2) R 2) :=
  ProjectedFaceColoring.coloring C collapse fallback

/-- Either original single-block copy has exactly its original face colors. -/
theorem preserves_single (Q : ℕ)
    (C : FaceColoring Colors (BlockHost L (Fin 2) R 1))
    (fallback : ∀ q, Colors q) (j : Fin 2) :
    Preserves Q C (duplicatedColor C fallback) (single j).toEmbedding :=
  ProjectedFaceColoring.preserves_section Q C collapse fallback (single j).toEmbedding
    (collapse_single j)

/-- The increasing swapped copy receives the correctly relabeled colors. -/
theorem preserves_swap (Q : ℕ)
    (C : FaceColoring Colors (BlockHost L (Fin 2) R 1))
    (fallback : ∀ q, Colors q) :
    Preserves Q (pullbackColoring C swapMiddle.toEmbedding)
      (duplicatedColor C fallback) swapEmbedding.toEmbedding :=
  ProjectedFaceColoring.preserves_pullback Q C collapse fallback swapEmbedding.toEmbedding
    swapMiddle.toEmbedding collapse_swapEmbedding

/-- Either original copy as a full ordered colored embedding. -/
def singleColoredEmbedding (Q : ℕ)
    (C : FaceColoring Colors (BlockHost L (Fin 2) R 1))
    (fallback : ∀ q, Colors q) (j : Fin 2) :
    ColoredEmbedding Q C (duplicatedColor C fallback) where
  toOrderEmbedding := single j
  map_color := preserves_single Q C fallback j

/-- The relabeled target as a full ordered colored embedding. -/
def swapColoredEmbedding (Q : ℕ)
    (C : FaceColoring Colors (BlockHost L (Fin 2) R 1))
    (fallback : ∀ q, Colors q) :
    ColoredEmbedding Q (pullbackColoring C swapMiddle.toEmbedding)
      (duplicatedColor C fallback) where
  toOrderEmbedding := swapEmbedding
  map_color := preserves_swap Q C fallback

/-- A face avoiding the consecutive pair together lies in one original copy. -/
theorem map_swapped_face (s : Finset (BlockHost L (Fin 2) R 1))
    (hs : ¬(middle 0 ∈ s ∧ middle 1 ∈ s)) :
    ∃ j : Fin 2, (s.map swapMiddle.toEmbedding).map swapEmbedding.toEmbedding =
      s.map (single j).toEmbedding := by
  by_cases hzero : middle 0 ∈ s
  · refine ⟨1, ?_⟩
    rw [Finset.map_map, Finset.map_eq_image, Finset.map_eq_image]
    apply Finset.image_congr
    intro v hv
    rcases v with l | (⟨j, i⟩ | r)
    · rfl
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      fin_cases i
      · rfl
      · exact (hs ⟨hzero, hv⟩).elim
    · rfl
  · refine ⟨0, ?_⟩
    rw [Finset.map_map, Finset.map_eq_image, Finset.map_eq_image]
    apply Finset.image_congr
    intro v hv
    rcases v with l | (⟨j, i⟩ | r)
    · rfl
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      fin_cases i
      · exact (hzero hv).elim
      · rfl
    · rfl

/-- Every swapped edge is an actual edge image of one original single-block copy. -/
theorem swapped_edges_in_single_images {r : ℕ}
    [DecidableEq (BlockHost L (Fin 2) R 1)]
    (G : UniformTuran.UHypergraph r (BlockHost L (Fin 2) R 1))
    (hsep : ∀ e ∈ G.edges, ¬(middle 0 ∈ e ∧ middle 1 ∈ e)) :
    ∀ e ∈ (G.map swapMiddle.toEmbedding).edges,
      ∃ j : Fin 2, ∃ a ∈ G.edges,
        e.map swapEmbedding.toEmbedding = a.map (single j).toEmbedding := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := UniformTuran.UHypergraph.mem_map.mp he
  obtain ⟨j, hj⟩ := map_swapped_face a (hsep a ha)
  exact ⟨j, a, ha, hj⟩

end

end GeneralUniformTuran.AdjacentSwapStructure
