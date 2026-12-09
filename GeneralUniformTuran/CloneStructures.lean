/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ProjectedFaceColoring
public import Mathlib.Order.Sigma

/-!
# Ordered blocks of cloned vertices

Every original vertex is replaced by a consecutive block. Increasing choices
inside each block give actual order embeddings. The projected coloring is
preserved on all faces, including faces that use two clones of one vertex:
those faces have the same prescribed fallback color before and after the map.
-/

@[expose] public section

namespace GeneralUniformTuran.ProjectedFaceColoring

open scoped Classical

noncomputable section

universe u v w z

variable {Colors : ℕ → Type u} {V : Type v} {U : Type w} {W : Type z}

/-- Two projected colorings agree along every injective map commuting with
projection, even when projection itself identifies vertices of a face. -/
theorem preserves_between (Q : ℕ) (C : FaceColoring Colors V)
    (p : U → V) (p' : W → V) (fallback : ∀ q, Colors q)
    (f : U ↪ W) (h : ∀ v, p' (f v) = p v) :
    Preserves Q (coloring C p fallback) (coloring C p' fallback) f := by
  intro q _ _ s _
  have hproj : (s.map f).image p' = s.image p := by
    simp only [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr (fun v _ => h v)
  simp only [coloring, hproj, Finset.card_map]

end

end GeneralUniformTuran.ProjectedFaceColoring

namespace GeneralUniformTuran.CloneStructures

open scoped Classical

noncomputable section

universe u v

variable {Colors : ℕ → Type u} {V : Type v}

/-- Clones are consecutive at each original vertex. -/
abbrev Host (V : Type v) (k : V → ℕ) := _root_.Lex (Σ v, Fin (k v))

def projection {k : V → ℕ} (x : Host V k) : V := x.1

variable [LinearOrder V]

/-- An arbitrary increasing embedding in each block gives an increasing map
on the whole clone structure. -/
def blockEmbedding {k l : V → ℕ} (f : ∀ v, Fin (k v) ↪o Fin (l v)) :
    Host V k ↪o Host V l :=
  OrderEmbedding.ofStrictMono (fun x => ⟨x.1, f x.1 x.2⟩) (by
    intro x y hxy
    change Sigma.Lex (· < ·) (fun _ => (· < ·)) x y at hxy
    change Sigma.Lex (· < ·) (fun _ => (· < ·))
      (⟨x.1, f x.1 x.2⟩ : Σ v, Fin (l v)) ⟨y.1, f y.1 y.2⟩
    cases hxy with
    | left x y h => exact Sigma.Lex.left _ _ h
    | right x y h => exact Sigma.Lex.right _ _ ((f _).strictMono h))

@[simp] theorem projection_blockEmbedding {k l : V → ℕ}
    (f : ∀ v, Fin (k v) ↪o Fin (l v)) (x : Host V k) :
    projection (blockEmbedding f x) = projection x := rfl

/-- The full coloring of the clone structure. -/
def coloring (C : FaceColoring Colors V) (k : V → ℕ) (fallback : ∀ q, Colors q) :
    FaceColoring Colors (Host V k) :=
  ProjectedFaceColoring.coloring C projection fallback

/-- Block embeddings preserve also the colors of faces with repeated projection. -/
def blockColoredEmbedding (Q : ℕ) (C : FaceColoring Colors V)
    {k l : V → ℕ} (fallback : ∀ q, Colors q) (f : ∀ v, Fin (k v) ↪o Fin (l v)) :
    ColoredEmbedding Q (coloring C k fallback) (coloring C l fallback) where
  toOrderEmbedding := blockEmbedding f
  map_color := ProjectedFaceColoring.preserves_between Q C projection projection fallback
    (blockEmbedding f).toEmbedding (projection_blockEmbedding f)

/-- Pick one clone of each original vertex. -/
def placement {k : V → ℕ} (s : ∀ v, Fin (k v)) : V ↪o Host V k :=
  OrderEmbedding.ofStrictMono (fun v => ⟨v, s v⟩) (by
    intro x y hxy
    exact Sigma.Lex.left _ _ hxy)

@[simp] theorem projection_placement {k : V → ℕ} (s : ∀ v, Fin (k v)) (v : V) :
    projection (placement s v) = v := rfl

/-- Every placement is a full colored copy of the original structure. -/
def placementColoredEmbedding (Q : ℕ) (C : FaceColoring Colors V)
    {k : V → ℕ} (fallback : ∀ q, Colors q) (s : ∀ v, Fin (k v)) :
    ColoredEmbedding Q C (coloring C k fallback) where
  toOrderEmbedding := placement s
  map_color := ProjectedFaceColoring.preserves_section Q C projection fallback
    (placement s).toEmbedding (projection_placement s)

end

end GeneralUniformTuran.CloneStructures
