/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.FaceColoringGlue
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Replicating an interval with arbitrary colors on two-block faces

Before and after the interval, all vertices are shared. Inside the interval,
there are `N` consecutive blocks. An increasing map on block indices induces
an actual increasing vertex embedding. Any prescribed two-block structure
whose one-block restrictions agree extends to all `N` blocks at once.
-/

@[expose] public section

namespace GeneralUniformTuran.IntervalReplication

open Finset
open scoped Classical

noncomputable section

universe u v w z

/-- A consecutive family of interval blocks, with a shared left and right context. -/
abbrev BlockHost (L : Type u) (I : Type v) (R : Type w) (N : ℕ) :=
  L ⊕ₗ ((Fin N ×ₗ I) ⊕ₗ R)

variable {L : Type u} {I : Type v} {R : Type w}
variable [LinearOrder L] [LinearOrder I] [LinearOrder R]
variable {m N : ℕ}

/-- Relabel block indices and keep the vertices outside the interval fixed. -/
def blockMap (ι : Fin m → Fin N) : BlockHost L I R m → BlockHost L I R N :=
  fun v => match ofLex v with
  | Sum.inl l => toLex (Sum.inl l)
  | Sum.inr v => match ofLex v with
    | Sum.inl p => toLex (Sum.inr (toLex (Sum.inl (toLex (ι (ofLex p).1, (ofLex p).2)))))
    | Sum.inr r => toLex (Sum.inr (toLex (Sum.inr r)))

/-- Increasing block maps preserve the whole vertex order. -/
def blockEmbedding (ι : Fin m ↪o Fin N) : BlockHost L I R m ↪o BlockHost L I R N :=
  OrderEmbedding.ofStrictMono (blockMap ι) (by
    intro x y hxy
    change Sum.Lex (· < ·) (Sum.Lex (Prod.Lex (· < ·) (· < ·)) (· < ·)) x y at hxy
    change Sum.Lex (· < ·) (Sum.Lex (Prod.Lex (· < ·) (· < ·)) (· < ·))
      (blockMap ι x) (blockMap ι y)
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
        | left _ _ hij => exact Sum.Lex.inr (Sum.Lex.inl
            (Prod.Lex.left _ _ (ι.strictMono hij)))
        | right _ h => exact Sum.Lex.inr (Sum.Lex.inl (Prod.Lex.right _ h)))

@[simp] theorem blockEmbedding_apply (ι : Fin m ↪o Fin N) (v : BlockHost L I R m) :
    blockEmbedding ι v = blockMap ι v := rfl

/-- The unique block can be placed at any chosen position. -/
def singleIndex (j : Fin N) : Fin 1 ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun _ => j) (by intro a b h; omega)

/-- The natural copy using one block and the common outside vertices. -/
def single (j : Fin N) : BlockHost L I R 1 ↪o BlockHost L I R N :=
  blockEmbedding (singleIndex j)

/-- Relabeling consecutive blocks composes on the actual vertex maps. -/
@[simp] theorem blockEmbedding_trans {n : ℕ} (ι : Fin m ↪o Fin N)
    (κ : Fin N ↪o Fin n) :
    (blockEmbedding (L := L) (I := I) (R := R) ι).trans (blockEmbedding κ) =
      blockEmbedding (ι.trans κ) := by
  apply RelEmbedding.ext
  intro v
  rcases v with l | (⟨j, v⟩ | r) <;> rfl

/-- The one-block copy at a selected index commutes with every block embedding. -/
@[simp] theorem single_trans (j : Fin m) (ι : Fin m ↪o Fin N) :
    (single (L := L) (I := I) (R := R) j).trans (blockEmbedding ι) = single (ι j) := by
  apply RelEmbedding.ext
  intro v
  rcases v with l | (⟨k, v⟩ | r) <;> rfl

/-- The identity also holds for every transported face. -/
@[simp] theorem map_single_pair (s : Finset (BlockHost L I R 1))
    (j : Fin m) (ι : Fin m ↪o Fin N) :
    (s.map (single j).toEmbedding).map (blockEmbedding ι).toEmbedding =
      s.map (single (ι j)).toEmbedding := by
  rw [Finset.map_map]
  congr 1
  exact congrArg (fun f : BlockHost L I R 1 ↪o BlockHost L I R N => f.toEmbedding)
    (single_trans j ι)

/-- The increasing map selecting a specified ordered pair of block positions. -/
def pairIndex (i j : Fin N) (hij : i < j) : Fin 2 ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun k => if k = 0 then i else j) (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all)

omit [LinearOrder L] [LinearOrder I] [LinearOrder R] in
@[simp] theorem pairIndex_zero (i j : Fin N) (hij : i < j) : pairIndex i j hij 0 = i := rfl

omit [LinearOrder L] [LinearOrder I] [LinearOrder R] in
@[simp] theorem pairIndex_one (i j : Fin N) (hij : i < j) : pairIndex i j hij 1 = j := rfl

/-- An outside vertex has no block index. -/
def blockIndex (v : BlockHost L I R N) : Option (Fin N) :=
  match ofLex v with
  | Sum.inl _ => none
  | Sum.inr v => match ofLex v with
    | Sum.inl p => some (ofLex p).1
    | Sum.inr _ => none

omit [LinearOrder L] [LinearOrder I] [LinearOrder R] in
@[simp] theorem blockIndex_map (ι : Fin m → Fin N) (v : BlockHost L I R m) :
    blockIndex (blockMap ι v) = (blockIndex v).map ι := by
  rcases v with l | (⟨j, v⟩ | r) <;> rfl

@[simp] theorem blockIndex_embedding (ι : Fin m ↪o Fin N) (v : BlockHost L I R m) :
    blockIndex (blockEmbedding ι v) = (blockIndex v).map ι := blockIndex_map ι v

/-- Forget the block index but retain every vertex's position inside the interval. -/
def collapse : BlockHost L I R N → BlockHost L I R 1 := blockMap (fun _ => 0)

@[simp] theorem collapse_embedding (ι : Fin m ↪o Fin N) (v : BlockHost L I R m) :
    collapse (blockEmbedding ι v) = collapse v := by
  rcases v with l | (⟨j, v⟩ | r) <;> rfl

/-- A vertex belonging to the chosen block is recovered after collapse. -/
theorem single_collapse (j : Fin N) (v : BlockHost L I R N)
    (hv : blockIndex v = none ∨ blockIndex v = some j) :
    single j (collapse v) = v := by
  rcases v with l | (⟨k, v⟩ | r)
  · rfl
  · have hk : k = j := by
      change some k = none ∨ some k = some j at hv
      simpa using hv
    subst k
    rfl
  · rfl

/-- Collapsing a face lying in one block gives its genuine one-block preimage. -/
theorem map_single_image_collapse (j : Fin N) (s : Finset (BlockHost L I R N))
    (hs : ∀ v ∈ s, blockIndex v = none ∨ blockIndex v = some j) :
    (s.image collapse).map (single j).toEmbedding = s := by
  rw [Finset.map_eq_image, Finset.image_image]
  calc
    _ = s.image id := Finset.image_congr (fun v hv => single_collapse j v (hs v hv))
    _ = s := Finset.image_id

/-- The collapsed face is unchanged by an embedding on block indices. -/
theorem image_collapse_map (ι : Fin m ↪o Fin N) (s : Finset (BlockHost L I R m)) :
    (s.map (blockEmbedding ι).toEmbedding).image collapse = s.image collapse := by
  rw [Finset.map_eq_image, Finset.image_image]
  exact Finset.image_congr (fun v _ => collapse_embedding ι v)


/-- The set of used block positions of an increasing index embedding. -/
def indexRange (ι : Fin m ↪o Fin N) : Finset (Fin N) :=
  Finset.univ.map ι.toEmbedding

omit [LinearOrder L] [LinearOrder I] [LinearOrder R] in
@[simp] theorem card_indexRange (ι : Fin m ↪o Fin N) : (indexRange ι).card = m := by
  simp [indexRange]

omit [LinearOrder L] [LinearOrder I] [LinearOrder R] in
/-- Two increasing maps onto the same finite set coincide. -/
theorem eq_of_indexRange_eq {ι κ : Fin m ↪o Fin N} (h : indexRange ι = indexRange κ) :
    ι = κ := by
  have hι : ι = (indexRange ι).orderEmbOfFin (card_indexRange ι) :=
    Finset.orderEmbOfFin_unique' _ (fun j => Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hκ : κ = (indexRange ι).orderEmbOfFin (card_indexRange ι) :=
    Finset.orderEmbOfFin_unique' _ (fun j => by
      rw [h]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  exact hι.trans hκ.symm

omit [LinearOrder L] [LinearOrder I] [LinearOrder R] in
/-- Distinct increasing pairs share at most one block position. -/
theorem indexRange_inter_card_le_one {ι κ : Fin 2 ↪o Fin N} (hne : ι ≠ κ) :
    ((indexRange ι) ∩ (indexRange κ)).card ≤ 1 := by
  by_contra h
  have htwo : 2 ≤ ((indexRange ι) ∩ (indexRange κ)).card := by omega
  have hι : (indexRange ι) ∩ (indexRange κ) = indexRange ι :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by simpa using htwo)
  have hκ : (indexRange ι) ∩ (indexRange κ) = indexRange κ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by simpa using htwo)
  exact hne (eq_of_indexRange_eq (hι.symm.trans hκ))

/-- Every block index seen in an image face belongs to the embedding's range. -/
theorem index_mem_range_of_mem_map (ι : Fin m ↪o Fin N)
    (s : Finset (BlockHost L I R m)) {v : BlockHost L I R N} {j : Fin N}
    (hv : v ∈ s.map (blockEmbedding ι).toEmbedding) (hj : blockIndex v = some j) :
    j ∈ indexRange ι := by
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
  have hj' : (blockIndex w).map ι = some j :=
    (blockIndex_embedding ι w).symm.trans hj
  obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp hj'
  exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, hk⟩

/-- In an intersection of two distinct two-block copies, each source face
uses at most one of its two blocks. The shared outside is unrestricted. -/
theorem one_block_of_equal_pair_images {ι κ : Fin 2 ↪o Fin N} (hne : ι ≠ κ)
    (s t : Finset (BlockHost L I R 2))
    (h : s.map (blockEmbedding ι).toEmbedding = t.map (blockEmbedding κ).toEmbedding) :
    ∃ j : Fin 2, ∀ v ∈ s, blockIndex v = none ∨ blockIndex v = some j := by
  have hblock (v : BlockHost L I R 2) (hv : v ∈ s) (j : Fin 2)
      (hj : blockIndex v = some j) :
      ι j ∈ (indexRange ι) ∩ (indexRange κ) := by
    have hm : blockEmbedding ι v ∈ s.map (blockEmbedding ι).toEmbedding :=
      Finset.mem_map_of_mem _ hv
    have hi : blockIndex (blockEmbedding ι v) = some (ι j) := by simp [hj]
    exact Finset.mem_inter.mpr
      ⟨index_mem_range_of_mem_map ι s hm hi,
        index_mem_range_of_mem_map κ t (h ▸ hm) hi⟩
  by_cases hex : ∃ v ∈ s, ∃ j : Fin 2, blockIndex v = some j
  · obtain ⟨v₀, hv₀, j₀, hj₀⟩ := hex
    refine ⟨j₀, ?_⟩
    intro v hv
    cases hj : blockIndex v with
    | none => exact Or.inl rfl
    | some j =>
      have heq : j = j₀ := ι.injective
        ((Finset.card_le_one.mp (indexRange_inter_card_le_one hne))
          (ι j) (hblock v hv j hj) (ι j₀) (hblock v₀ hv₀ j₀ hj₀))
      exact Or.inr (congrArg some heq)
  · refine ⟨0, ?_⟩
    intro v hv
    left
    cases hj : blockIndex v with
    | none => rfl
    | some j => exact (hex ⟨v, hv, j, hj⟩).elim

omit [LinearOrder L] [LinearOrder I] [LinearOrder R] in
/-- When at least two blocks are available, every block lies in an increasing pair. -/
theorem exists_pair_through (hN : 2 ≤ N) (j : Fin N) :
    ∃ ι : Fin 2 ↪o Fin N, ∃ k : Fin 2, ι k = j := by
  let : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using
    (lt_of_lt_of_le (by omega : 1 < 2) hN))
  obtain ⟨k, hk⟩ := exists_ne j
  let s : Finset (Fin N) := {j, k}
  have hs : s.card = 2 := by simp [s, Ne.symm hk]
  let ι : Fin 2 ↪o Fin N := s.orderEmbOfFin hs
  have hj : j ∈ Set.range ι := by
    change j ∈ Set.range (s.orderEmbOfFin hs)
    rw [Finset.range_orderEmbOfFin]
    simp [s]
  exact ⟨ι, hj⟩

variable {Colors : ℕ → Type z} {Q : ℕ}
variable (C₁ : FaceColoring Colors (BlockHost L I R 1))
variable (C₂ : FaceColoring Colors (BlockHost L I R 2))

/-- Both one-block restrictions give the same inherited color to a face. -/
theorem color_eq_collapse
    (hC : ∀ j : Fin 2, Preserves Q C₁ C₂ (single j).toEmbedding)
    (q : ℕ) (hq : 0 < q) (hQ : q ≤ Q) (s : Finset (BlockHost L I R 2))
    (hs : s.card = q) (j : Fin 2)
    (hj : ∀ v ∈ s, blockIndex v = none ∨ blockIndex v = some j) :
    C₂ q s = C₁ q (s.image collapse) := by
  have hmap := map_single_image_collapse j s hj
  have hcard : (s.image collapse).card = q := by
    have hc := congrArg Finset.card hmap
    simpa only [Finset.card_map, hs] using hc
  have hcolor := hC j q hq hQ (s.image collapse) hcard
  rwa [hmap] at hcolor

/-- The colors prescribed on any two increasing two-block copies agree on
every common face, including faces that also meet the shared outside. -/
theorem pair_colors_compatible
    (hC : ∀ j : Fin 2, Preserves Q C₁ C₂ (single j).toEmbedding)
    (ι κ : Fin 2 ↪o Fin N) (q : ℕ) (hq : 0 < q) (hQ : q ≤ Q)
    (s t : Finset (BlockHost L I R 2)) (hs : s.card = q) (ht : t.card = q)
    (h : s.map (blockEmbedding ι).toEmbedding = t.map (blockEmbedding κ).toEmbedding) :
    C₂ q s = C₂ q t := by
  by_cases heq : ι = κ
  · subst κ
    exact congrArg (C₂ q) (Finset.map_injective _ h)
  · obtain ⟨j, hj⟩ := one_block_of_equal_pair_images heq s t h
    obtain ⟨k, hk⟩ := one_block_of_equal_pair_images (Ne.symm heq) t s h.symm
    have hcollapse : s.image collapse = t.image collapse := by
      calc
        _ = (s.map (blockEmbedding ι).toEmbedding).image collapse :=
          (image_collapse_map ι s).symm
        _ = (t.map (blockEmbedding κ).toEmbedding).image collapse := congrArg _ h
        _ = _ := image_collapse_map κ t
    exact (color_eq_collapse C₁ C₂ hC q hq hQ s hs j hj).trans
      ((congrArg (C₁ q) hcollapse).trans
        (color_eq_collapse C₁ C₂ hC q hq hQ t ht k hk).symm)

/-- Prescribe the given two-block colors on every increasing block pair.
Faces involving three or more blocks receive the default color. -/
def replicatedColor (N : ℕ) (fallback : ∀ q, Colors q) :
    FaceColoring Colors (BlockHost L I R N) :=
  FaceColoringGlue.coloring C₂
    (fun ι : Fin 2 ↪o Fin N => (blockEmbedding ι).toEmbedding) fallback

/-- Every increasing pair of blocks is an actual color-preserving copy of
the entire prescribed two-block structure. -/
theorem preserves_pair
    (hC : ∀ j : Fin 2, Preserves Q C₁ C₂ (single j).toEmbedding)
    (N : ℕ) (fallback : ∀ q, Colors q) (ι : Fin 2 ↪o Fin N) :
    Preserves Q C₂ (replicatedColor C₂ N fallback) (blockEmbedding ι).toEmbedding := by
  exact FaceColoringGlue.preserves C₂ _ fallback
    (pair_colors_compatible C₁ C₂ hC) ι

/-- The simultaneous two-block copies as bundled increasing colored embeddings. -/
def pairColoredEmbedding
    (hC : ∀ j : Fin 2, Preserves Q C₁ C₂ (single j).toEmbedding)
    (N : ℕ) (fallback : ∀ q, Colors q) (ι : Fin 2 ↪o Fin N) :
    ColoredEmbedding Q C₂ (replicatedColor C₂ N fallback) where
  toOrderEmbedding := blockEmbedding ι
  map_color := preserves_pair C₁ C₂ hC N fallback ι


/-- Every natural one-block copy also preserves the original structure's colors. -/
theorem preserves_single
    (hC : ∀ j : Fin 2, Preserves Q C₁ C₂ (single j).toEmbedding)
    (hN : 2 ≤ N) (fallback : ∀ q, Colors q) (j : Fin N) :
    Preserves Q C₁ (replicatedColor C₂ N fallback) (single j).toEmbedding := by
  obtain ⟨ι, k, hk⟩ := exists_pair_through hN j
  have hcomp : (single (L := L) (I := I) (R := R) k).toEmbedding.trans
      (blockEmbedding ι).toEmbedding = (single j).toEmbedding := by
    exact congrArg (fun f : BlockHost L I R 1 ↪o BlockHost L I R N => f.toEmbedding)
      ((single_trans k ι).trans (congrArg single hk))
  rw [← hcomp]
  exact (hC k).trans (preserves_pair C₁ C₂ hC N fallback ι)

/-- The source interval embeds in every natural block of the replicated host. -/
def singleColoredEmbedding
    (hC : ∀ j : Fin 2, Preserves Q C₁ C₂ (single j).toEmbedding)
    (hN : 2 ≤ N) (fallback : ∀ q, Colors q) (j : Fin N) :
    ColoredEmbedding Q C₁ (replicatedColor C₂ N fallback) where
  toOrderEmbedding := single j
  map_color := preserves_single C₁ C₂ hC hN fallback j

/-- The coloring is selected before any external copy coloring or probability law. -/
theorem exists_replication
    (hC : ∀ j : Fin 2, Preserves Q C₁ C₂ (single j).toEmbedding) (N : ℕ) :
    ∃ D : FaceColoring Colors (BlockHost L I R N),
      (∀ ι : Fin 2 ↪o Fin N, Preserves Q C₂ D (blockEmbedding ι).toEmbedding) ∧
      (2 ≤ N → ∀ j : Fin N, Preserves Q C₁ D (single j).toEmbedding) := by
  let fallback : ∀ q, Colors q := fun q => C₂ q ∅
  exact ⟨replicatedColor C₂ N fallback,
    preserves_pair C₁ C₂ hC N fallback,
    fun hN => preserves_single C₁ C₂ hC hN fallback⟩

end

end GeneralUniformTuran.IntervalReplication
