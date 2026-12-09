/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.PartiteAmalgamation
public import GeneralUniformTuran.ColoredCopies

/-!
# A selected collection of parts as a genuine partite structure

The vertices over a prescribed increasing list of parts can be read either
as a subtype of the original ordered carrier or as a sigma of its fibers.
The two descriptions are order isomorphic. Copies of the given colored
structure form exactly the transversal edge alphabet used by the partite
Ramsey lemma.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredRamsey.ProjectedCore

open Finset ConsecutiveSelector PartiteAmalgamation
open scoped Classical

noncomputable section

universe u v

variable {Colors : ℕ → Type u} {V : Type v} [LinearOrder V]
variable {Q N a : ℕ}

/-- The old vertices in one of the prescribed parts. -/
abbrev Fiber (part : V → Fin N) (ι : Fin a ↪o Fin N) (j : Fin a) :=
  {v : V // part v = ι j}

/-- Flattening the fiber description gives precisely the selected core. -/
def flatten (part : V → Fin N) (hpart : Monotone part) (ι : Fin a ↪o Fin N) :
    OrderedSource (Fiber part ι) ↪o Core part (Set.range ι) :=
  OrderEmbedding.ofStrictMono
    (fun v => ⟨v.2.val, ⟨v.1, v.2.property.symm⟩⟩) (by
      intro x y hxy
      change Sigma.Lex (· < ·) (fun _ => (· < ·)) x y at hxy
      cases hxy with
      | left x y hxy =>
        change x.val < y.val
        by_contra h
        have hle := hpart (le_of_not_gt h)
        rw [x.property, y.property] at hle
        exact (not_lt_of_ge hle) (ι.strictMono hxy)
      | right x y hxy => exact hxy)

@[simp] theorem flatten_val (part : V → Fin N) (hpart : Monotone part)
    (ι : Fin a ↪o Fin N) (v : OrderedSource (Fiber part ι)) :
    (flatten part hpart ι v).val = v.2.val := rfl

theorem flatten_surjective (part : V → Fin N) (hpart : Monotone part)
    (ι : Fin a ↪o Fin N) : Function.Surjective (flatten part hpart ι) := by
  intro v
  obtain ⟨j, hj⟩ := v.property
  exact ⟨⟨j, ⟨v, hj.symm⟩⟩, rfl⟩

/-- Reindexing the selected core by the increasing list of its parts. -/
def expand (part : V → Fin N) (hpart : Monotone part) (ι : Fin a ↪o Fin N) :
    Core part (Set.range ι) ≃o OrderedSource (Fiber part ι) :=
  (OrderIso.ofSurjective (flatten part hpart ι) (flatten_surjective part hpart ι)).symm

@[simp] theorem flatten_expand (part : V → Fin N) (hpart : Monotone part)
    (ι : Fin a ↪o Fin N) (v : Core part (Set.range ι)) :
    flatten part hpart ι (expand part hpart ι v) = v :=
  (OrderIso.ofSurjective (flatten part hpart ι)
    (flatten_surjective part hpart ι)).apply_symm_apply v

@[simp] theorem expand_flatten (part : V → Fin N) (hpart : Monotone part)
    (ι : Fin a ↪o Fin N) (v : OrderedSource (Fiber part ι)) :
    expand part hpart ι (flatten part hpart ι v) = v :=
  (OrderIso.ofSurjective (flatten part hpart ι)
    (flatten_surjective part hpart ι)).symm_apply_apply v

/-- The sigma carrier embeds into the original source by forgetting its part index. -/
def inclusion (part : V → Fin N) (hpart : Monotone part) (ι : Fin a ↪o Fin N) :
    (Σ j, Fiber part ι j) ↪ V where
  toFun v := v.2.val
  inj' := by
    intro x y h
    have hcore : flatten part hpart ι x = flatten part hpart ι y := Subtype.ext h
    exact (flatten part hpart ι).injective hcore

@[simp] theorem inclusion_apply (part : V → Fin N) (hpart : Monotone part)
    (ι : Fin a ↪o Fin N) (v : OrderedSource (Fiber part ι)) :
    inclusion part hpart ι v = v.2.val := rfl

@[simp] theorem inclusion_expand (part : V → Fin N) (hpart : Monotone part)
    (ι : Fin a ↪o Fin N) (v : Core part (Set.range ι)) :
    inclusion part hpart ι (expand part hpart ι v) = v.val :=
  congrArg Subtype.val (flatten_expand part hpart ι v)

theorem expand_part (part : V → Fin N) (hpart : Monotone part)
    (ι : Fin a ↪o Fin N) (v : Core part (Set.range ι)) :
    ι (expand part hpart ι v).1 = part v := by
  calc
    ι (expand part hpart ι v).1 = part (expand part hpart ι v).2.val :=
      (expand part hpart ι v).2.property.symm
    _ = part v := congrArg part (inclusion_expand part hpart ι v)

variable {A : FiniteColoredStructure Colors} {C : FaceColoring Colors V}

/-- The full finite alphabet of source copies over the selected parts. -/
abbrev Alphabet (part : V → Fin N) (ι : Fin A.size ↪o Fin N) :=
  {f : ColoredEmbedding Q A.color C // CopyOver part ι f}

/-- Each letter is one vertex in every selected part. -/
def vertices (part : V → Fin N) (ι : Fin A.size ↪o Fin N)
    (f : Alphabet (Q := Q) (C := C) part ι) (j : Fin A.size) : Fiber part ι j :=
  ⟨f.val j, f.property j⟩

/-- Every coordinate face of a letter has exactly the source pattern. -/
theorem face_color (part : V → Fin N) (hpart : Monotone part)
    (ι : Fin A.size ↪o Fin N) (q : ℕ) (hq : 0 < q) (hQ : q ≤ Q)
    (f : Alphabet (Q := Q) (C := C) part ι) (J : Finset (Fin A.size)) (hJ : J.card = q) :
    pullbackColoring C (inclusion part hpart ι) q
      (edgeFace (vertices (Q := Q) (C := C) part ι) f J) = A.color q J := by
  change C q ((edgeFace (vertices part ι) f J).map (inclusion part hpart ι)) = _
  have hmap : (edgeFace (vertices part ι) f J).map (inclusion part hpart ι) =
      J.map f.val.toEmbedding := by
    rw [edgeFace, Finset.map_map]
    rfl
  rw [hmap]
  exact f.val.map_color q hq hQ J hJ

/-- Expanding the core preserves exactly its inherited face colors. -/
theorem expand_preserves (part : V → Fin N) (hpart : Monotone part)
    (ι : Fin a ↪o Fin N) :
    Preserves Q (pullbackColoring C (coreInclusion part (Set.range ι)))
      (pullbackColoring C (inclusion part hpart ι))
      (expand part hpart ι).toEmbedding := by
  intro q _ _ s _
  let e : Core part (Set.range ι) ↪ (Σ j, Fiber part ι j) :=
    ⟨fun v => expand part hpart ι v, (expand part hpart ι).injective⟩
  change C q ((s.map e).map (inclusion part hpart ι)) =
    C q (s.map (coreInclusion part (Set.range ι)))
  rw [Finset.map_map]
  congr 2
  apply Function.Embedding.ext
  intro v
  exact inclusion_expand part hpart ι v


/-- The enlarged word carrier still has consecutive original parts. -/
theorem word_part_monotone (part : V → Fin N) (ι : Fin a ↪o Fin N) (m : ℕ) :
    Monotone (fun w : OrderedHost (Fiber part ι) m => ι w.1) := by
  intro x y hxy
  change Sigma.Lex (· < ·) (fun _ => (· ≤ ·)) x y at hxy
  cases hxy with
  | left _ _ hij => exact (ι.strictMono hij).le
  | right _ _ _ => exact le_rfl

/-- A source copy becomes precisely the corresponding selected-core edge
inside the attached source. This identifies the finite sets colored in the
Ramsey lemma with the finite sets colored in the final host. -/
theorem map_copy_attach {W T : Type*}
    (part : V → Fin N) (hpart : Monotone part) (ι : Fin A.size ↪o Fin N)
    (corePart : W → Fin N) (g : T → Core part (Set.range ι) ↪ W)
    (t : T) (φ : (Σ j, Fiber part ι j) ↪ W)
    (ht : ∀ v, g t v = φ (expand part hpart ι v))
    (f : Alphabet (Q := Q) (C := C) part ι) :
    (copyImage f.val).map (attach part (Set.range ι) corePart g t) =
      ((partiteEdge (vertices part ι f)).map φ).map
        (coreEmbedding (T := T) part (Set.range ι) corePart) := by
  unfold copyImage partiteEdge
  rw [Finset.map_map, Finset.map_map, Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro j
  let v : OrderedSource (Fiber part ι) := ⟨j, vertices part ι f j⟩
  change attach part (Set.range ι) corePart g t (flatten part hpart ι v).val =
    coreEmbedding part (Set.range ι) corePart (φ v)
  rw [attach_core, ht, expand_flatten]

end

end GeneralUniformTuran.ColoredRamsey.ProjectedCore
