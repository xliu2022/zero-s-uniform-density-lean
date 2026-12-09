/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ColoredStructures

/-!
# Extending compatible colors from a family of copies

All prescribed copies use the same source structure. If they assign equal
colors to equal image faces, one total coloring on the host preserves every
copy. Faces outside all prescribed copies receive a fixed default color.
-/

@[expose] public section

namespace GeneralUniformTuran.FaceColoringGlue

open Finset
open scoped Classical

noncomputable section

variable {Colors : ℕ → Type*} {A V W : Type*} {Q : ℕ}

/-- A compatible family of copies determines colors on its union of faces. -/
def coloring (C : FaceColoring Colors V) (f : A → V ↪ W)
    (fallback : ∀ q, Colors q) : FaceColoring Colors W :=
  fun q s => if h : ∃ a : A, ∃ u : Finset V, u.map (f a) = s then
    C q h.choose_spec.choose else fallback q

/-- Actual image-face compatibility is the only hypothesis of the extension. -/
theorem preserves (C : FaceColoring Colors V) (f : A → V ↪ W)
    (fallback : ∀ q, Colors q)
    (hcompat : ∀ a b q, 0 < q → q ≤ Q → ∀ s t : Finset V,
      s.card = q → t.card = q → s.map (f a) = t.map (f b) → C q s = C q t)
    (a : A) : Preserves Q C (coloring C f fallback) (f a) := by
  intro q hq hQ s hs
  have hex : ∃ b : A, ∃ t : Finset V, t.map (f b) = s.map (f a) := ⟨a, s, rfl⟩
  rw [coloring, dite_eq_left hex]
  have hmap := hex.choose_spec.choose_spec
  have hcard : hex.choose_spec.choose.card = q := by
    have := congrArg Finset.card hmap
    simpa only [Finset.card_map, hs] using this
  exact hcompat hex.choose a q hq hQ hex.choose_spec.choose s hcard hs hmap

end

end GeneralUniformTuran.FaceColoringGlue
