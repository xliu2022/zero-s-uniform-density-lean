/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Foundations.Density
public import Mathlib.Data.Finset.Sort

/-!
# Finite palettes and their actual colorable hypergraphs

Coordinates are an arbitrary finite type, and colors form a nonempty finite
type. Tuples are ordered and may repeat colors. For an `r`-graph, coordinates
are the actual `q`-subsets of its positions. A vertex order is represented by
an injection into the natural numbers; colorability quantifies over this
order and a coloring of the actual unordered `q`-faces.

The canonical forbidden family consists of all labelled finite noncolorable
graphs. This may repeat isomorphism classes, which does not change freeness.
No palette realization or capacity theorem is assumed in this file.
-/

@[expose] public section

namespace GeneralUniformTuran

open UniformTuran

/-- A finite palette with named coordinates and a nonempty finite color set. -/
structure FinitePalette (ι C : Type*) [Fintype ι] [Fintype C] [Nonempty C] where
  tuples : Finset (ι → C)

namespace FinitePalette

variable {ι C D E : Type*} [Fintype ι]
variable [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]
variable [Fintype E] [Nonempty E]

/-- A color map preserving each admissible tuple coordinatewise. -/
structure Hom (P : FinitePalette ι C) (Q : FinitePalette ι D) where
  toFun : C → D
  map_tuple : ∀ t ∈ P.tuples, (fun a => toFun (t a)) ∈ Q.tuples

instance {P : FinitePalette ι C} {Q : FinitePalette ι D} :
    CoeFun (Hom P Q) (fun _ => C → D) := ⟨Hom.toFun⟩

def Hom.refl (P : FinitePalette ι C) : Hom P P :=
  ⟨id, fun _ ht => ht⟩

def Hom.comp {P : FinitePalette ι C} {Q : FinitePalette ι D}
    {R : FinitePalette ι E} (g : Hom Q R) (f : Hom P Q) : Hom P R where
  toFun := g ∘ f
  map_tuple := fun t ht => g.map_tuple _ (f.map_tuple t ht)

@[simp] theorem Hom.refl_apply (P : FinitePalette ι C) (c : C) :
    Hom.refl P c = c := rfl

@[simp] theorem Hom.comp_apply {P : FinitePalette ι C} {Q : FinitePalette ι D}
    {R : FinitePalette ι E} (g : Hom Q R) (f : Hom P Q) (c : C) :
    g.comp f c = g (f c) := rfl

/-- Deleting tuples on the same color set gives an inclusion homomorphism. -/
def homOfSubset {P Q : FinitePalette ι C} (h : P.tuples ⊆ Q.tuples) : Hom P Q :=
  ⟨id, fun _ ht => h ht⟩

/-- The palette with no admissible tuples, on the same nonempty color set. -/
def empty (ι C : Type*) [Fintype ι] [Fintype C] [Nonempty C] :
    FinitePalette ι C := ⟨∅⟩

/-- The underlying `q`-set, retaining its cardinality proof. -/
abbrev Face (q : ℕ) (V : Type*) := {A : Finset V // A.card = q}

namespace Face

variable {q : ℕ} {V W Z : Type*}

/-- An injective vertex map sends an unordered face to its image. -/
def map (f : V ↪ W) (A : Face q V) : Face q W :=
  ⟨A.val.map f, by simpa using A.property⟩

@[simp] theorem map_val (f : V ↪ W) (A : Face q V) :
    (map f A).val = A.val.map f := rfl

@[simp] theorem map_refl (A : Face q V) : map (Function.Embedding.refl V) A = A := by
  apply Subtype.ext
  simp [map]

@[simp] theorem map_map (f : V ↪ W) (g : W ↪ Z) (A : Face q V) :
    map g (map f A) = map (f.trans g) A := by
  apply Subtype.ext
  exact Finset.map_map _ _ _

end Face

section Colorability

variable {r q : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The coordinate names are the actual `q`-faces of the ordered edge. -/
abbrev FacePalette (r q : ℕ) (C : Type*) [Fintype C] [Nonempty C] :=
  FinitePalette (Face q (Fin r)) C

omit [DecidableEq V] in
/-- Every edge really has an increasing enumeration in the chosen vertex
order. This prevents the universal coloring condition from being vacuous. -/
theorem exists_increasing_enumeration (order : V ↪ ℕ) (e : Finset V)
    (he : e.card = r) :
    ∃ x : Fin r ↪ V, StrictMono (fun i => order (x i)) ∧ tupleImage x = e := by
  classical
  let s := e.map order
  have hs : s.card = r := by simpa [s] using he
  let y := s.orderEmbOfFin hs
  have hy : ∀ i : Fin r, ∃ v ∈ e, order v = y i := by
    intro i
    exact Finset.mem_map.mp (s.orderEmbOfFin_mem hs i)
  choose x hxe hxo using hy
  let x' : Fin r ↪ V := ⟨x, fun i j hij => y.injective (by
    rw [← hxo i, ← hxo j, hij])⟩
  refine ⟨x', ?_, ?_⟩
  · change StrictMono (fun i => order (x i))
    simpa only [hxo] using y.strictMono
  · apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, rfl⟩ := mem_tupleImage.mp hv
      exact hxe i
    · simp [he]

/-- A palette coloring together with some order of the vertices. The order
is witnessed by an injection into `ℕ`; on finite types this represents every
possible linear ordering. Only increasing edge enumerations are tested. -/
def Colorable (P : FacePalette r q C) (H : UHypergraph r V) : Prop :=
  ∃ order : V ↪ ℕ, ∃ color : Face q V → C,
    ∀ x : Fin r ↪ V, StrictMono (fun i => order (x i)) →
      tupleImage x ∈ H.edges →
        (fun A : Face q (Fin r) => color (Face.map x A)) ∈ P.tuples

/-- Postcomposing face colors with a palette homomorphism preserves the
chosen vertex order and every admissible edge. -/
theorem Colorable.of_hom {P : FacePalette r q C} {Q : FacePalette r q D}
    (f : Hom P Q) {H : UHypergraph r V} (hH : Colorable P H) : Colorable Q H := by
  rcases hH with ⟨order, color, hcolor⟩
  refine ⟨order, (fun A => f (color A)), ?_⟩
  intro x hx he
  exact f.map_tuple _ (hcolor x hx he)

/-- Colorability is inherited by ordinary injective copies, including
embeddings that are not order preserving in a preassigned vertex order. -/
theorem Colorable.of_containsCopy {P : FacePalette r q C}
    {F : UHypergraph r V} {H : UHypergraph r W}
    (hH : Colorable P H) (hFH : UHypergraph.ContainsCopy F H) : Colorable P F := by
  rcases hH with ⟨order, color, hcolor⟩
  rcases hFH with ⟨f, hf⟩
  refine ⟨f.trans order, (fun A => color (Face.map f A)), ?_⟩
  intro x hx he
  have he' : tupleImage (x.trans f) ∈ H.edges := by
    simpa only [tupleImage, Finset.map_map] using hf (tupleImage x) he
  have h := hcolor (x.trans f) hx he'
  simpa only [Face.map_map] using h

theorem Colorable.of_isSubgraph {P : FacePalette r q C}
    {F H : UHypergraph r V} (hH : Colorable P H)
    (hFH : UHypergraph.IsSubgraph F H) : Colorable P F :=
  hH.of_containsCopy (UHypergraph.containsCopy_of_isSubgraph hFH)

/-- Every edgeless finite hypergraph has a palette coloring. -/
theorem colorable_of_edges_empty [Fintype V] (P : FacePalette r q C)
    (H : UHypergraph r V) (hH : H.edges = ∅) : Colorable P H := by
  classical
  let order : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans
    ⟨(fun x : Fin (Fintype.card V) => x.val), Fin.val_injective⟩
  refine ⟨order, (fun _ => Classical.choice (inferInstance : Nonempty C)), ?_⟩
  intro x _ he
  simp only [hH, Finset.notMem_empty] at he

theorem colorable_empty [Fintype V] (P : FacePalette r q C) :
    Colorable P (UHypergraph.empty r V) :=
  colorable_of_edges_empty P _ rfl

theorem Colorable.tuples_nonempty_of_edges {P : FacePalette r q C}
    {H : UHypergraph r V} (hH : Colorable P H) (he : H.edges.Nonempty) :
    P.tuples.Nonempty := by
  obtain ⟨order, color, hcolor⟩ := hH
  obtain ⟨e, he⟩ := he
  obtain ⟨x, hx, hxe⟩ := exists_increasing_enumeration order e (H.uniform e he)
  exact ⟨_, hcolor x hx (hxe.symm ▸ he)⟩

theorem colorable_emptyPalette_iff [Fintype V] (H : UHypergraph r V) :
    Colorable (empty (Face q (Fin r)) C) H ↔ H.edges = ∅ := by
  constructor
  · intro hH
    by_contra h
    have hnonempty := hH.tuples_nonempty_of_edges (Finset.nonempty_iff_ne_empty.mpr h)
    exact Finset.not_nonempty_empty hnonempty
  · exact colorable_of_edges_empty _ H

/-- All labelled finite graphs outside the palette-colorable class. -/
def canonicalFamily (P : FacePalette r q C) : ForbiddenFamily r :=
  {F | ¬ Colorable P F.2}

@[simp] theorem mem_canonicalFamily (P : FacePalette r q C) (F : FiniteRGraph r) :
    F ∈ canonicalFamily P ↔ ¬ Colorable P F.2 := Iff.rfl

theorem canonicalFamily_hasEdges (P : FacePalette r q C) :
    HasEdges (canonicalFamily P) := by
  intro F hF
  by_contra h
  exact hF (colorable_of_edges_empty P F.2 (Finset.not_nonempty_iff_eq_empty.mp h))

/-- The canonical family characterizes actual colorability, with no
finiteness restriction on that forbidden family. -/
theorem familyFree_canonicalFamily_iff {n : ℕ} (P : FacePalette r q C)
    (H : UHypergraph r (Fin n)) :
    FamilyFree (canonicalFamily P) H ↔ Colorable P H := by
  constructor
  · intro h
    by_contra hH
    exact h ⟨n, H⟩ hH (UHypergraph.containsCopy_refl H)
  · intro hH F hF hcopy
    exact hF (hH.of_containsCopy hcopy)

/-- A homomorphism enlarges the colorable class and reverses inclusion of
the canonical forbidden families. -/
theorem canonicalFamily_antitone_of_hom
    {P : FacePalette r q C} {Q : FacePalette r q D} (f : Hom P Q) :
    canonicalFamily Q ⊆ canonicalFamily P := by
  intro F hF hP
  exact hF (Colorable.of_hom f hP)

end Colorability

end FinitePalette
end GeneralUniformTuran
