/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ColoredStructures

/-!
# Copies and part projections in finite colored structures

The color of a copy is the color of its actual vertex set. A copy over an
increasing list of parts sends its `j`-th vertex to the `j`-th listed part.
Canonicality at this list means that any two such copies have equal colors;
this condition also makes sense when there are no copies over the list.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredRamsey

open Finset

universe u v w z

variable {Colors : ℕ → Type u} {V : Type v} {W : Type w} {Z : Type z}
variable [LinearOrder V] [LinearOrder W] [LinearOrder Z]
variable {Q N : ℕ} {A : FiniteColoredStructure Colors}
variable {C : FaceColoring Colors V} {D : FaceColoring Colors W}
variable {E : FaceColoring Colors Z}

/-- The actual vertex set of a copy of the canonically ordered source. -/
def copyImage (f : ColoredEmbedding Q A.color C) : Finset V :=
  Finset.univ.map f.toEmbedding

@[simp] theorem copyImage_card (f : ColoredEmbedding Q A.color C) :
    (copyImage f).card = A.size := by
  simp [copyImage]

@[simp] theorem copyImage_trans (f : ColoredEmbedding Q A.color C)
    (g : ColoredEmbedding Q C D) :
    copyImage (f.trans g) = (copyImage f).map g.toEmbedding := by
  simp [copyImage, Finset.map_map]

/-- A finite ordered copy has only one increasing parametrization. -/
theorem copyImage_injective : Function.Injective
    (copyImage (Q := Q) (A := A) (C := C)) := by
  intro f g h
  have hf : f.toOrderEmbedding = (copyImage g).orderEmbOfFin (copyImage_card g) := by
    apply Finset.orderEmbOfFin_unique'
    intro j
    rw [← h]
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hg : g.toOrderEmbedding = (copyImage g).orderEmbOfFin (copyImage_card g) := by
    apply Finset.orderEmbOfFin_unique'
    intro j
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  exact ColoredEmbedding.ext (fun j =>
    congrArg (fun e : Fin A.size ↪o V => e j) (hf.trans hg.symm))

/-- A copy meeting the prescribed parts, once each, in their given order. -/
def CopyOver (part : V → Fin N) (ι : Fin A.size ↪o Fin N)
    (f : ColoredEmbedding Q A.color C) : Prop :=
  ∀ j, part (f j) = ι j

/-- Equality of copy colors within one part projection. -/
def CanonicalAt {K : Type*} (part : V → Fin N) (ι : Fin A.size ↪o Fin N)
    (χ : Finset V → K) : Prop :=
  ∀ f g : ColoredEmbedding Q A.color C,
    CopyOver part ι f → CopyOver part ι g → χ (copyImage f) = χ (copyImage g)

theorem copyOver_trans {partV : V → Fin N} {partW : W → Fin N}
    {ι : Fin A.size ↪o Fin N} {f : ColoredEmbedding Q A.color C}
    (g : ColoredEmbedding Q C D) (hg : ∀ v, partW (g v) = partV v)
    (hf : CopyOver partV ι f) : CopyOver partW ι (f.trans g) := by
  intro j
  exact (hg (f j)).trans (hf j)

/-- Restricting along a part-preserving embedding retains canonicality. -/
theorem canonicalAt_pullback {K : Type*} {partV : V → Fin N}
    {partW : W → Fin N} {ι : Fin A.size ↪o Fin N}
    (g : ColoredEmbedding Q C D) (hg : ∀ v, partW (g v) = partV v)
    {χ : Finset W → K} (hχ : CanonicalAt (Q := Q) (C := D) partW ι χ) :
    CanonicalAt (Q := Q) (C := C) partV ι (fun s => χ (s.map g.toEmbedding)) := by
  intro f₁ f₂ hf₁ hf₂
  simpa using hχ (f₁.trans g) (f₂.trans g)
    (copyOver_trans g hg hf₁) (copyOver_trans g hg hf₂)

/-- A finite ordered structure with consecutive, possibly empty, parts. -/
structure FinitePartiteStructure (Colors : ℕ → Type u) (N : ℕ)
    extends FiniteColoredStructure Colors where
  part : Fin size → Fin N
  part_monotone : Monotone part

/-- Enumerating a finite linearly ordered carrier in increasing order gives
the canonical carrier used in the outer iteration. -/
noncomputable def normalizePartite [Fintype V] (C : FaceColoring Colors V)
    (part : V → Fin N) (hpart : Monotone part) : FinitePartiteStructure Colors N where
  size := Fintype.card V
  color := pullbackColoring C (Fintype.orderIsoFinOfCardEq V rfl).toEmbedding
  part := part ∘ Fintype.orderIsoFinOfCardEq V rfl
  part_monotone := hpart.comp (Fintype.orderIsoFinOfCardEq V rfl).monotone

/-- The increasing enumeration preserves precisely the transported colors. -/
noncomputable def normalizationEmbedding [Fintype V] (Q : ℕ)
    (C : FaceColoring Colors V) (part : V → Fin N) (hpart : Monotone part) :
    ColoredEmbedding Q (normalizePartite C part hpart).color C where
  toOrderEmbedding := (Fintype.orderIsoFinOfCardEq V rfl).toOrderEmbedding
  map_color := preserves_pullback Q C _

theorem normalization_part [Fintype V] (Q : ℕ)
    (C : FaceColoring Colors V) (part : V → Fin N) (hpart : Monotone part)
    (v : Fin (normalizePartite C part hpart).size) :
    part (normalizationEmbedding Q C part hpart v) =
      (normalizePartite C part hpart).part v := rfl

/-- The inverse enumeration is also a colored embedding. -/
noncomputable def denormalizationEmbedding [Fintype V] (Q : ℕ)
    (C : FaceColoring Colors V) (part : V → Fin N) (hpart : Monotone part) :
    ColoredEmbedding Q C (normalizePartite C part hpart).color where
  toOrderEmbedding := (Fintype.orderIsoFinOfCardEq V rfl).symm.toOrderEmbedding
  map_color := by
    intro q _ _ s _
    change C q ((s.map (Fintype.orderIsoFinOfCardEq V rfl).symm.toEmbedding).map
      (Fintype.orderIsoFinOfCardEq V rfl).toEmbedding) = C q s
    have hinv : (Fintype.orderIsoFinOfCardEq V rfl).symm.toEmbedding.trans
        (Fintype.orderIsoFinOfCardEq V rfl).toEmbedding = Function.Embedding.refl V := by
      ext v
      exact OrderIso.apply_symm_apply _ v
    rw [Finset.map_map, hinv, Finset.map_refl]

theorem denormalization_part [Fintype V] (Q : ℕ)
    (C : FaceColoring Colors V) (part : V → Fin N) (hpart : Monotone part) (v : V) :
    (normalizePartite C part hpart).part (denormalizationEmbedding Q C part hpart v) =
      part v := by
  change part ((Fintype.orderIsoFinOfCardEq V rfl)
    ((Fintype.orderIsoFinOfCardEq V rfl).symm v)) = part v
  rw [OrderIso.apply_symm_apply]

/-- An actual colored embedding that also preserves the named parts. -/
structure PartiteEmbedding (Q : ℕ)
    (B C : FinitePartiteStructure Colors N)
    extends ColoredEmbedding Q B.color C.color where
  map_part : ∀ v, C.part (toOrderEmbedding v) = B.part v

namespace PartiteEmbedding

variable {B₀ B₁ B₂ : FinitePartiteStructure Colors N}

instance : CoeFun (PartiteEmbedding Q B₀ B₁) (fun _ => Fin B₀.size → Fin B₁.size) :=
  ⟨fun f => f.toOrderEmbedding⟩

abbrev toEmbedding (f : PartiteEmbedding Q B₀ B₁) : Fin B₀.size ↪ Fin B₁.size :=
  f.toOrderEmbedding.toEmbedding

def refl (Q : ℕ) (B : FinitePartiteStructure Colors N) : PartiteEmbedding Q B B where
  toColoredEmbedding := ColoredEmbedding.refl Q B.color
  map_part := fun _ => rfl

def trans (f : PartiteEmbedding Q B₀ B₁) (g : PartiteEmbedding Q B₁ B₂) :
    PartiteEmbedding Q B₀ B₂ where
  toColoredEmbedding := f.toColoredEmbedding.trans g.toColoredEmbedding
  map_part := fun v => (g.map_part (f v)).trans (f.map_part v)

@[simp] theorem trans_toEmbedding (f : PartiteEmbedding Q B₀ B₁)
    (g : PartiteEmbedding Q B₁ B₂) :
    (f.trans g).toEmbedding = f.toEmbedding.trans g.toEmbedding := rfl

@[simp] theorem trans_apply (f : PartiteEmbedding Q B₀ B₁)
    (g : PartiteEmbedding Q B₁ B₂) (v : Fin B₀.size) :
    f.trans g v = g (f v) := rfl

end PartiteEmbedding

end GeneralUniformTuran.ColoredRamsey
