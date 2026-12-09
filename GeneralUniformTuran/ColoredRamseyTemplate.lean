/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ColoredCopies
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The initial partite template

For every increasing list of `|B|` parts, place a private copy of `B` over
that list. A vertex is a pair consisting of a part and a copy tag. Nonempty
faces belonging to distinct planted copies are disjoint, so each planted
copy retains all its colors. All remaining faces receive the specified
default colors. Empty part lists and empty target structures are included.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredRamsey

open Finset
open scoped Classical

noncomputable section

universe u

local instance (b N : ℕ) : Fintype (Fin b ↪o Fin N) := Fintype.ofFinite _

/-- Each possible part list has a private tag. Extra vertices cause no harm. -/
abbrev TemplateCarrier (b N : ℕ) :=
  Fin N ×ₗ Fin (Fintype.card (Fin b ↪o Fin N))

def templatePart {b N : ℕ} (v : TemplateCarrier b N) : Fin N := (ofLex v).1

theorem templatePart_monotone (b N : ℕ) :
    Monotone (templatePart (b := b) (N := N)) :=
  Prod.Lex.monotone_fst

/-- The `j`-th target vertex is placed in the `j`-th part of its list. -/
def templateEmbedding {b N : ℕ} (ι : Fin b ↪o Fin N) : Fin b ↪o TemplateCarrier b N :=
  OrderEmbedding.ofStrictMono
    (fun j => toLex (ι j, Fintype.equivFin (Fin b ↪o Fin N) ι))
    (by intro i j hij; exact Prod.Lex.left _ _ (ι.strictMono hij))

@[simp] theorem templateEmbedding_part {b N : ℕ} (ι : Fin b ↪o Fin N) (j : Fin b) :
    templatePart (templateEmbedding ι j) = ι j := rfl

/-- The same nonempty face cannot belong to two different planted copies. -/
theorem template_face_unique {b N : ℕ} {ι κ : Fin b ↪o Fin N}
    {s t : Finset (Fin b)} (hs : s.Nonempty)
    (h : s.map (templateEmbedding ι).toEmbedding =
      t.map (templateEmbedding κ).toEmbedding) : ι = κ ∧ s = t := by
  obtain ⟨j, hj⟩ := hs
  have hj' : templateEmbedding ι j ∈ t.map (templateEmbedding κ).toEmbedding := by
    rw [← h]
    exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hj'
  have htag : κ = ι := (Fintype.equivFin (Fin b ↪o Fin N)).injective
    (congrArg (fun v : TemplateCarrier b N => (ofLex v).2) hk)
  subst κ
  exact ⟨rfl, Finset.map_injective (templateEmbedding ι).toEmbedding h⟩

variable {Colors : ℕ → Type u}

/-- Every nonempty planted face retains its target color. -/
def templateColor (B : FiniteColoredStructure Colors) (N : ℕ)
    (fallback : ∀ q, Colors q) : FaceColoring Colors (TemplateCarrier B.size N) :=
  fun q F =>
    if h : ∃ p : (Fin B.size ↪o Fin N) × Finset (Fin B.size),
        p.2.Nonempty ∧ p.2.map (templateEmbedding p.1).toEmbedding = F then
      B.color q h.choose.2
    else fallback q

theorem templateColor_map (B : FiniteColoredStructure Colors) (N : ℕ)
    (fallback : ∀ q, Colors q) (ι : Fin B.size ↪o Fin N)
    (q : ℕ) (s : Finset (Fin B.size)) (hs : s.Nonempty) :
    templateColor B N fallback q (s.map (templateEmbedding ι).toEmbedding) =
      B.color q s := by
  unfold templateColor
  split
  next h =>
    exact congrArg (B.color q)
      (template_face_unique h.choose_spec.1 h.choose_spec.2).2
  next h => exact False.elim (h ⟨(ι, s), hs, rfl⟩)

/-- Each planted copy is an increasing embedding preserving every arity. -/
def templateColoredEmbedding (Q : ℕ) (B : FiniteColoredStructure Colors) (N : ℕ)
    (fallback : ∀ q, Colors q) (ι : Fin B.size ↪o Fin N) :
    ColoredEmbedding Q B.color (templateColor B N fallback) where
  toOrderEmbedding := templateEmbedding ι
  map_color := by
    intro q hq _ s hs
    exact templateColor_map B N fallback ι q s (Finset.card_pos.mp (hs ▸ hq))

/-- The finite template on its canonical increasing carrier. -/
def initialTemplate (B : FiniteColoredStructure Colors) (N : ℕ)
    (fallback : ∀ q, Colors q) : FinitePartiteStructure Colors N :=
  normalizePartite (templateColor B N fallback) templatePart
    (templatePart_monotone B.size N)

/-- The planted embeddings after the carrier is enumerated in order. -/
def initialTemplateEmbedding (Q : ℕ) (B : FiniteColoredStructure Colors) (N : ℕ)
    (fallback : ∀ q, Colors q) (ι : Fin B.size ↪o Fin N) :
    ColoredEmbedding Q B.color (initialTemplate B N fallback).color :=
  (templateColoredEmbedding Q B N fallback ι).trans
    (denormalizationEmbedding Q (templateColor B N fallback) templatePart
      (templatePart_monotone B.size N))

theorem initialTemplate_copyOver (Q : ℕ) (B : FiniteColoredStructure Colors) (N : ℕ)
    (fallback : ∀ q, Colors q) (ι : Fin B.size ↪o Fin N) :
    CopyOver (initialTemplate B N fallback).part ι
      (initialTemplateEmbedding Q B N fallback ι) := by
  intro j
  exact denormalization_part Q (templateColor B N fallback) templatePart
    (templatePart_monotone B.size N) (templateEmbedding ι j)

theorem initialTemplate_hasCopyOver (Q : ℕ) (B : FiniteColoredStructure Colors) (N : ℕ)
    (fallback : ∀ q, Colors q) :
    ∀ ι : Fin B.size ↪o Fin N,
      ∃ f : ColoredEmbedding Q B.color (initialTemplate B N fallback).color,
        CopyOver (initialTemplate B N fallback).part ι f := by
  intro ι
  exact ⟨initialTemplateEmbedding Q B N fallback ι,
    initialTemplate_copyOver Q B N fallback ι⟩

end

end GeneralUniformTuran.ColoredRamsey
