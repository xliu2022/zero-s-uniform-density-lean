module

public import GeneralUniformTuran.FaceLayered

/-!
# Pulling an actual face-palette coloring through a copy

An increasing embedding preserves every coordinate position of an ordered
edge, so a coloring of actual host faces pulls back to a palette coloring
of the copied hypergraph. An arbitrary injective copy factors through the
increasing enumeration of its range after a permutation of the copied
vertices. Thus failure of palette admission in every vertex order implies
actual forbidden-subgraph freeness of every host admitted by the palette.

No density, completion, or copy-transfer hypothesis is used in the proof.
-/

@[expose] public section

namespace GeneralUniformTuran
namespace PaletteCopyTransfer

open UniformTuran UniformTuran.UHypergraph

noncomputable section

variable {r n m : ℕ}

/-- Map an actual proper face using the same injective vertex map as the copy. -/
def actualFaceMap (f : Fin n ↪ Fin m) (A : ActualFace r n) : ActualFace r m :=
  ⟨A.val.map f, by simpa using A.property.1, by simpa using A.property.2⟩

@[simp] theorem actualFaceMap_arity (f : Fin n ↪ Fin m) (A : ActualFace r n) :
    actualFaceArity (actualFaceMap f A) = actualFaceArity A := by
  apply Fin.ext
  simp [actualFaceMap, actualFaceArity]

/-- Increasing maps commute with the increasing enumeration of each edge. -/
theorem orderedEnumeration_map (g : Fin n ↪o Fin m) (e : Finset (Fin n))
    (he : e.card = r) (hge : (e.map g.toEmbedding).card = r) :
    (e.orderEmbOfFin he).toEmbedding.trans g.toEmbedding =
      ((e.map g.toEmbedding).orderEmbOfFin hge).toEmbedding := by
  have horder : (e.orderEmbOfFin he).trans g =
      (e.map g.toEmbedding).orderEmbOfFin hge := by
    apply Finset.orderEmbOfFin_unique' hge
    intro i
    exact Finset.mem_map.mpr
      ⟨e.orderEmbOfFin he i, e.orderEmbOfFin_mem he i, rfl⟩
  exact congrArg (fun q : Fin r ↪o Fin m => q.toEmbedding) horder

/-- An increasing copy sends the face at positions `A` to the host face
at the same positions `A`, not to a relabeled coordinate set. -/
theorem map_orderedFace (F : UHypergraph r (Fin n)) (H : UHypergraph r (Fin m))
    (g : Fin n ↪o Fin m)
    (hg : ∀ e ∈ F.edges, e.map g.toEmbedding ∈ H.edges)
    (e : {e // e ∈ F.edges}) (A : ProperCoordinate r) :
    actualFaceMap g.toEmbedding (orderedFace F e A) =
      orderedFace H ⟨e.val.map g.toEmbedding, hg e.val e.property⟩ A := by
  apply Subtype.ext
  change (A.val.map (e.val.orderEmbOfFin (F.uniform e.val e.property)).toEmbedding).map
      g.toEmbedding =
    A.val.map ((e.val.map g.toEmbedding).orderEmbOfFin
      (H.uniform _ (hg e.val e.property))).toEmbedding
  rw [Finset.map_map, orderedEnumeration_map]

/-- Pull back one color for each actual face along an increasing copy. -/
theorem admits_of_increasing_copy {K : Type*} {colorType : K → Fin r}
    {F : UHypergraph r (Fin n)} {H : UHypergraph r (Fin m)}
    (P : TypedPalette (@coordinateArity r) colorType) (g : Fin n ↪o Fin m)
    (hg : ∀ e ∈ F.edges, e.map g.toEmbedding ∈ H.edges)
    (hH : (faceArray H).Admits P) : (faceArray F).Admits P := by
  obtain ⟨χ, hχ, hrows⟩ := hH
  refine ⟨fun A => χ (actualFaceMap g.toEmbedding A), ?_, ?_⟩
  · intro A
    exact (hχ (actualFaceMap g.toEmbedding A)).trans (actualFaceMap_arity g.toEmbedding A)
  · intro e
    have hpattern :
        (fun A : ProperCoordinate r => χ (actualFaceMap g.toEmbedding (orderedFace F e A))) =
        (fun A => χ (orderedFace H ⟨e.val.map g.toEmbedding, hg e.val e.property⟩ A)) := by
      funext A
      rw [map_orderedFace F H g hg]
    change (fun A => χ (actualFaceMap g.toEmbedding (orderedFace F e A))) ∈ P.allowed
    rw [hpattern]
    exact hrows ⟨e.val.map g.toEmbedding, hg e.val e.property⟩

/-- Sort the image of an arbitrary injection. The resulting rank map on
the original vertices is a permutation, including isolated vertices. -/
theorem exists_sorted_factorization (f : Fin n ↪ Fin m) :
    ∃ σ : Equiv.Perm (Fin n), ∃ g : Fin n ↪o Fin m,
      σ.toEmbedding.trans g.toEmbedding = f := by
  let R : Finset (Fin m) := Finset.univ.map f
  have hR : R.card = n := by simp [R]
  let g : Fin n ↪o Fin m := R.orderEmbOfFin hR
  let rank : Fin n → Fin n := fun v =>
    (R.orderIsoOfFin hR).symm
      ⟨f v, Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  have hgrank : ∀ v, g (rank v) = f v := by
    intro v
    exact congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply
      ⟨f v, Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩)
  have hrank : Function.Injective rank := by
    intro u v h
    apply f.injective
    rw [← hgrank u, ← hgrank v, h]
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective rank ⟨hrank, Finite.surjective_of_injective hrank⟩
  refine ⟨σ, g, ?_⟩
  apply Function.Embedding.ext
  exact hgrank

/-- Every ordinary copy in a palette-admitted host admits that same
palette after some permutation of its own vertices. -/
theorem exists_reordered_admission_of_containsCopy {K : Type*}
    {colorType : K → Fin r} {F : UHypergraph r (Fin n)} {H : UHypergraph r (Fin m)}
    (P : TypedPalette (@coordinateArity r) colorType)
    (hH : (faceArray H).Admits P) (hcopy : ContainsCopy F H) :
    ∃ σ : Equiv.Perm (Fin n), (faceArray (F.map σ.toEmbedding)).Admits P := by
  obtain ⟨f, hf⟩ := hcopy
  obtain ⟨σ, g, hfactor⟩ := exists_sorted_factorization f
  refine ⟨σ, admits_of_increasing_copy P g ?_ hH⟩
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_map.mp he
  rw [Finset.map_map, hfactor]
  exact hf e' he'

/-- An obstruction valid in all vertex orders forbids genuine copies,
not merely increasing copies, in every host admitted by the palette. -/
theorem isFree_of_forbids_all_orders {K : Type*} {colorType : K → Fin r}
    {F : UHypergraph r (Fin n)} {H : UHypergraph r (Fin m)}
    (P : TypedPalette (@coordinateArity r) colorType)
    (hF : ∀ σ : Equiv.Perm (Fin n), ¬ (faceArray (F.map σ.toEmbedding)).Admits P)
    (hH : (faceArray H).Admits P) : IsFree F H := by
  intro hcopy
  obtain ⟨σ, hσ⟩ := exists_reordered_admission_of_containsCopy P hH hcopy
  exact hF σ hσ

end

end PaletteCopyTransfer
end GeneralUniformTuran
