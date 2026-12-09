/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.PartiteColoredRamsey

/-!
# Finite ordered face-colored structures

Colors are total maps on finite sets. Only sets of cardinality `q`, for
`1 ≤ q ≤ Q`, enter the preservation condition. An embedding preserves the
actual linear order and all these colors; its underlying map is the same map
used to transport finite vertex sets.
-/

@[expose] public section

namespace GeneralUniformTuran

open Finset

universe u v w z

/-- A separate color map for each face arity. -/
abbrev FaceColoring (Colors : ℕ → Type u) (V : Type v) :=
  ∀ q : ℕ, Finset V → Colors q

/-- Preservation of every relevant face color by an injective vertex map. -/
def Preserves {Colors : ℕ → Type u} {V : Type v} {W : Type w}
    (Q : ℕ) (C : FaceColoring Colors V) (D : FaceColoring Colors W)
    (f : V ↪ W) : Prop :=
  ∀ q, 0 < q → q ≤ Q → ∀ s : Finset V, s.card = q → D q (s.map f) = C q s

namespace Preserves

variable {Colors : ℕ → Type u} {V : Type v} {W : Type w} {Z : Type z}
variable {Q : ℕ} {C : FaceColoring Colors V} {D : FaceColoring Colors W}
variable {E : FaceColoring Colors Z}

protected theorem refl (Q : ℕ) (C : FaceColoring Colors V) :
    Preserves Q C C (Function.Embedding.refl V) := by
  intro q _ _ s _
  simp

protected theorem trans {f : V ↪ W} {g : W ↪ Z}
    (hf : Preserves Q C D f) (hg : Preserves Q D E g) :
    Preserves Q C E (f.trans g) := by
  intro q hq hQ s hs
  rw [← Finset.map_map]
  exact (hg q hq hQ (s.map f) (by simpa using hs)).trans (hf q hq hQ s hs)

theorem mono {R : ℕ} (h : Preserves Q C D (f := f)) (hRQ : R ≤ Q) :
    Preserves R C D f := by
  intro q hq hR
  exact h q hq (hR.trans hRQ)

end Preserves

/-- Restriction, or relabeling, of colors along an actual injection. -/
def pullbackColoring {Colors : ℕ → Type u} {V : Type v} {W : Type w}
    (D : FaceColoring Colors W) (f : V ↪ W) : FaceColoring Colors V :=
  fun q s => D q (s.map f)

@[simp] theorem pullbackColoring_apply {Colors : ℕ → Type u} {V : Type v} {W : Type w}
    (D : FaceColoring Colors W) (f : V ↪ W) (q : ℕ) (s : Finset V) :
    pullbackColoring D f q s = D q (s.map f) := rfl

theorem preserves_pullback {Colors : ℕ → Type u} {V : Type v} {W : Type w}
    (Q : ℕ) (D : FaceColoring Colors W) (f : V ↪ W) :
    Preserves Q (pullbackColoring D f) D f := by
  intro q hq hQ s hs
  rfl

/-- An increasing, face-color-preserving vertex embedding. -/
structure ColoredEmbedding {Colors : ℕ → Type u} {V : Type v} {W : Type w}
    [LinearOrder V] [LinearOrder W] (Q : ℕ)
    (C : FaceColoring Colors V) (D : FaceColoring Colors W) where
  toOrderEmbedding : V ↪o W
  map_color : Preserves Q C D toOrderEmbedding.toEmbedding

namespace ColoredEmbedding

variable {Colors : ℕ → Type u} {V : Type v} {W : Type w} {Z : Type z}
variable [LinearOrder V] [LinearOrder W] [LinearOrder Z]
variable {Q : ℕ} {C : FaceColoring Colors V} {D : FaceColoring Colors W}
variable {E : FaceColoring Colors Z}

instance : CoeFun (ColoredEmbedding Q C D) (fun _ => V → W) :=
  ⟨fun f => f.toOrderEmbedding⟩

/-- The underlying injective map. -/
abbrev toEmbedding (f : ColoredEmbedding Q C D) : V ↪ W :=
  f.toOrderEmbedding.toEmbedding

@[simp] theorem toEmbedding_apply (f : ColoredEmbedding Q C D) (v : V) :
    f.toEmbedding v = f v := rfl

@[ext] theorem ext {f g : ColoredEmbedding Q C D} (h : ∀ v, f v = g v) : f = g := by
  have ho : f.toOrderEmbedding = g.toOrderEmbedding := RelEmbedding.ext h
  cases f
  cases g
  cases ho
  rfl

/-- There are only finitely many actual embeddings between finite carriers. -/
instance [Finite V] [Finite W] : Finite (ColoredEmbedding Q C D) :=
  Finite.of_injective (fun f : ColoredEmbedding Q C D => (fun v => f v))
    (fun _ _ h => ext (congrFun h))

/-- The identity embedding. -/
def refl (Q : ℕ) (C : FaceColoring Colors V) : ColoredEmbedding Q C C where
  toOrderEmbedding := (OrderIso.refl V).toOrderEmbedding
  map_color := Preserves.refl Q C

/-- Composition keeps the same transported finite sets. -/
def trans (f : ColoredEmbedding Q C D) (g : ColoredEmbedding Q D E) :
    ColoredEmbedding Q C E where
  toOrderEmbedding := f.toOrderEmbedding.trans g.toOrderEmbedding
  map_color := f.map_color.trans g.map_color

@[simp] theorem trans_apply (f : ColoredEmbedding Q C D)
    (g : ColoredEmbedding Q D E) (v : V) : f.trans g v = g (f v) := rfl

@[simp] theorem trans_toEmbedding (f : ColoredEmbedding Q C D)
    (g : ColoredEmbedding Q D E) :
    (f.trans g).toEmbedding = f.toEmbedding.trans g.toEmbedding := rfl

end ColoredEmbedding

/-- Canonical finite carriers are convenient at the outer finite iteration. -/
structure FiniteColoredStructure (Colors : ℕ → Type u) where
  size : ℕ
  color : FaceColoring Colors (Fin size)

end GeneralUniformTuran
