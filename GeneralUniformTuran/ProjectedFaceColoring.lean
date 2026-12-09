/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ColoredStructures

/-!
# Lifting face colors along a projection

A face whose vertices have distinct projections receives the color of its
projected face. Faces with a repeated projection receive a fixed default color.
Whenever an embedding followed by projection is injective, all its face colors
are consequently determined by the original coloring.
-/

@[expose] public section

namespace GeneralUniformTuran.ProjectedFaceColoring

open Finset
open scoped Classical

noncomputable section

universe u v w z

variable {Colors : ℕ → Type u} {U : Type v} {V : Type w} {W : Type z}

/-- The original color is used exactly when projection does not collapse a face. -/
def coloring (C : FaceColoring Colors V) (p : W → V) (fallback : ∀ q, Colors q) :
    FaceColoring Colors W :=
  fun q s => if (s.image p).card = s.card then C q (s.image p) else fallback q

/-- On an embedded face, a commuting injective projection gives its actual image. -/
theorem image_map (p : W → V) (f : U ↪ W) (g : U ↪ V)
    (h : ∀ x, p (f x) = g x) (s : Finset U) :
    (s.map f).image p = s.map g := by
  rw [Finset.map_eq_image, Finset.image_image, Finset.map_eq_image]
  exact Finset.image_congr (fun x _ => h x)

/-- Every face of a commuting injective lift receives precisely its old color. -/
theorem coloring_map (C : FaceColoring Colors V) (p : W → V)
    (fallback : ∀ q, Colors q) (f : U ↪ W) (g : U ↪ V)
    (h : ∀ x, p (f x) = g x) (q : ℕ) (s : Finset U) :
    coloring C p fallback q (s.map f) = C q (s.map g) := by
  simp [coloring, image_map p f g h s]

/-- An injective lift preserves the pullback of the original face coloring. -/
theorem preserves_pullback (Q : ℕ) (C : FaceColoring Colors V) (p : W → V)
    (fallback : ∀ q, Colors q) (f : U ↪ W) (g : U ↪ V)
    (h : ∀ x, p (f x) = g x) :
    Preserves Q (pullbackColoring C g) (coloring C p fallback) f := by
  intro q _ _ s _
  exact coloring_map C p fallback f g h q s

/-- In particular, every injective section preserves the original colors. -/
theorem preserves_section (Q : ℕ) (C : FaceColoring Colors V) (p : W → V)
    (fallback : ∀ q, Colors q) (f : V ↪ W) (h : ∀ x, p (f x) = x) :
    Preserves Q C (coloring C p fallback) f := by
  intro q _ _ s _
  simpa using coloring_map C p fallback f (Function.Embedding.refl V) h q s

end

end GeneralUniformTuran.ProjectedFaceColoring
