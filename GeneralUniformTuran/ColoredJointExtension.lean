/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.OrderedColoredRamsey
public import Mathlib.Order.Sum.Order

/-!
# Common extensions and Ramsey hosts on arbitrary finite ordered carriers

The common extension is an ordered disjoint union. Colors are copied on
each summand, and crossing faces are assigned a fixed existing color.
Increasing enumeration then supplies a canonical finite carrier.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredRamsey

open scoped Classical

noncomputable section

universe u v w

variable {Colors : ℕ → Type u} {V : Type v} {W : Type w}
variable [LinearOrder V] [LinearOrder W]

/-- Canonical increasing relabeling of a finite colored structure. -/
def normalize [Fintype V] (C : FaceColoring Colors V) : FiniteColoredStructure Colors :=
  (normalizePartite C (fun _ => (0 : Fin 1)) monotone_const).toFiniteColoredStructure

def normalizeTo [Fintype V] (Q : ℕ) (C : FaceColoring Colors V) :
    ColoredEmbedding Q (normalize C).color C :=
  normalizationEmbedding Q C (fun _ => (0 : Fin 1)) monotone_const

def normalizeFrom [Fintype V] (Q : ℕ) (C : FaceColoring Colors V) :
    ColoredEmbedding Q C (normalize C).color :=
  denormalizationEmbedding Q C (fun _ => (0 : Fin 1)) monotone_const

@[simp] theorem normalizeTo_normalizeFrom [Fintype V] (Q : ℕ)
    (C : FaceColoring Colors V) (v : V) :
    normalizeTo Q C (normalizeFrom Q C v) = v :=
  OrderIso.apply_symm_apply _ v

@[simp] theorem normalizeFrom_normalizeTo [Fintype V] (Q : ℕ)
    (C : FaceColoring Colors V) (v : Fin (normalize C).size) :
    normalizeFrom Q C (normalizeTo Q C v) = v :=
  OrderIso.symm_apply_apply _ v

/-- The finite colored Ramsey theorem is unchanged by increasing relabeling
of its source and its prescribed target. -/
theorem exists_generic_embedding_colored_ramsey [Fintype V] [Fintype W]
    (Q : ℕ) (C : FaceColoring Colors V) (D : FaceColoring Colors W)
    (K : Type*) [Fintype K] [Nonempty K] :
    ∃ B : FiniteColoredStructure Colors,
      ∀ χ : ColoredEmbedding Q C B.color → K,
        ∃ f : ColoredEmbedding Q D B.color, ∃ c : K,
          ∀ g : ColoredEmbedding Q C D, χ (g.trans f) = c := by
  obtain ⟨B, hB⟩ := exists_embedding_colored_ramsey Q (normalize C) (normalize D) K
  refine ⟨B, ?_⟩
  intro χ
  obtain ⟨f, c, hf⟩ := hB (fun g => χ ((normalizeFrom Q C).trans g))
  refine ⟨(normalizeFrom Q D).trans f, c, ?_⟩
  intro g
  have h := hf (((normalizeTo Q C).trans g).trans (normalizeFrom Q D))
  have heq : (normalizeFrom Q C).trans
      ((((normalizeTo Q C).trans g).trans (normalizeFrom Q D)).trans f) =
      g.trans ((normalizeFrom Q D).trans f) := by
    ext v
    simp only [ColoredEmbedding.trans_apply, normalizeTo_normalizeFrom]
  simpa only [heq] using h

end

end GeneralUniformTuran.ColoredRamsey

namespace GeneralUniformTuran.ColoredJointExtension

open scoped Classical

noncomputable section

universe u v w

variable {Colors : ℕ → Type u} {V : Type v} {W : Type w}
variable [LinearOrder V] [LinearOrder W]

def leftOrder : V ↪o V ⊕ₗ W :=
  OrderEmbedding.ofStrictMono (fun v => toLex (Sum.inl v)) (by
    intro a b hab
    exact Sum.Lex.inl hab)

def rightOrder : W ↪o V ⊕ₗ W :=
  OrderEmbedding.ofStrictMono (fun w => toLex (Sum.inr w)) (by
    intro a b hab
    exact Sum.Lex.inr hab)

/-- The colors on both summands are retained; crossing faces use an existing color. -/
def color (C : FaceColoring Colors V) (D : FaceColoring Colors W) :
    FaceColoring Colors (V ⊕ₗ W) := fun q s =>
  if h : ∃ t : Finset V, t.map leftOrder.toEmbedding = s then C q h.choose
  else if h : ∃ t : Finset W, t.map rightOrder.toEmbedding = s then D q h.choose
  else C q ∅

theorem color_left (C : FaceColoring Colors V) (D : FaceColoring Colors W)
    (q : ℕ) (s : Finset V) :
    color C D q (s.map leftOrder.toEmbedding) = C q s := by
  unfold color
  rw [dite_eq_left ⟨s, rfl⟩]
  congr 1
  exact Finset.map_injective _ (Classical.choose_spec (show
    ∃ t : Finset V, t.map leftOrder.toEmbedding = s.map leftOrder.toEmbedding from ⟨s, rfl⟩))

theorem color_right (C : FaceColoring Colors V) (D : FaceColoring Colors W)
    (q : ℕ) (s : Finset W) (hs : s.Nonempty) :
    color C D q (s.map rightOrder.toEmbedding) = D q s := by
  have hn : ¬ ∃ t : Finset V,
      t.map leftOrder.toEmbedding = s.map rightOrder.toEmbedding := by
    rintro ⟨t, ht⟩
    obtain ⟨w, hw⟩ := hs
    have hm : rightOrder w ∈ t.map leftOrder.toEmbedding := by
      rw [ht]
      exact Finset.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hm
    cases hv
  unfold color
  rw [dite_eq_right hn, dite_eq_left ⟨s, rfl⟩]
  congr 1
  exact Finset.map_injective _ (Classical.choose_spec (show
    ∃ t : Finset W, t.map rightOrder.toEmbedding = s.map rightOrder.toEmbedding from ⟨s, rfl⟩))

def left (Q : ℕ) (C : FaceColoring Colors V) (D : FaceColoring Colors W) :
    ColoredEmbedding Q C (color C D) where
  toOrderEmbedding := leftOrder
  map_color := by intro q _ _ s _; exact color_left C D q s

def right (Q : ℕ) (C : FaceColoring Colors V) (D : FaceColoring Colors W) :
    ColoredEmbedding Q D (color C D) where
  toOrderEmbedding := rightOrder
  map_color := by
    intro q hq _ s hs
    exact color_right C D q s (Finset.card_pos.mp (by omega))

/-- Any two finite ordered colored structures embed in a genuine common extension. -/
theorem exists_joint_extension [Fintype V] [Fintype W]
    (Q : ℕ) (C : FaceColoring Colors V) (D : FaceColoring Colors W) :
    ∃ B : FiniteColoredStructure Colors,
      Nonempty (ColoredEmbedding Q C B.color) ∧
        Nonempty (ColoredEmbedding Q D B.color) := by
  let B := ColoredRamsey.normalize (color C D)
  let f := ColoredRamsey.normalizeFrom Q (color C D)
  exact ⟨B, ⟨(left Q C D).trans f⟩, ⟨(right Q C D).trans f⟩⟩

end

end GeneralUniformTuran.ColoredJointExtension
