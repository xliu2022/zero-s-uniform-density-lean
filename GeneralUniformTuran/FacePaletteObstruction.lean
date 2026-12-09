module

public import GeneralUniformTuran.FaceMasks
public import GeneralUniformTuran.EmptyInputs
public import GeneralUniformTuran.TreeExtraction

/-!
# One palette for all vertex orders

The obstruction must be chosen before the vertex order. The statements in
this module keep the palette fixed while quantifying over every permutation
of the actual vertex set.
-/

@[expose] public section

namespace GeneralUniformTuran

open UniformTuran
open scoped Classical
noncomputable section

variable {r n : ℕ}

theorem permutedInputMasks_eq_emptyMask (S : TestFamily r)
    (hinput : faceInputMask S = ∅) : permutedInputMasks S = {∅} := by
  have hempty (σ : Equiv.Perm (Fin r)) : faceInputMask (permuteTests σ S) = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [faceInputMask_permute_card, hinput, Finset.card_empty]
  ext I
  simp only [permutedInputMasks, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact hσ.trans (hempty σ)
  · intro hI
    exact ⟨Equiv.refl _, hI.trans (hempty _).symm⟩

/-- The explicit no-input palette detects layering in a fixed vertex order. -/
theorem layeredInOrder_iff_admits_emptyInputPalette (S : TestFamily r)
    (hinput : faceInputMask S = ∅) (F : UHypergraph r (Fin n)) :
    LayeredInOrder S F ↔ (faceArray F).Admits (emptyInputPalette (@coordinateArity r)) := by
  rw [LayeredInOrder, permutedInputMasks_eq_emptyMask S hinput]
  exact (faceArray F).layering_emptyInput_iff_admits

/-- A single fixed palette excludes every vertex order of a non-layered
hypergraph in the no-input case. No order-dependent palette is selected. -/
theorem emptyInputPalette_excludes_all_orders (S : TestFamily r)
    (hinput : faceInputMask S = ∅) (F : UHypergraph r (Fin n))
    (hF : ¬ FaceLayered S F) :
    ∀ σ : Equiv.Perm (Fin n),
      ¬ (faceArray (F.map σ.toEmbedding)).Admits (emptyInputPalette (@coordinateArity r)) := by
  intro σ hσ
  apply hF
  exact ⟨σ, (layeredInOrder_iff_admits_emptyInputPalette S hinput _).mpr hσ⟩

/-- The color alphabet and its finite, nonempty fibers are part of the
finite palette data; no layeredness or host realization is a field. -/
structure FiniteFacePalette (r : ℕ) where
  Color : Type
  colorFinite : Fintype Color
  colorType : Color → Fin r
  colors_surjective : Function.Surjective colorType
  palette : TypedPalette (@coordinateArity r) colorType

attribute [instance] FiniteFacePalette.colorFinite

/-- The palette depends on `S` and the number of actual vertices. In
particular, it does not depend on the chosen vertex permutation. -/
def obstructionTreePalette (S : TestFamily r) (hheads : (headCoordinates S).Nonempty)
    (n : ℕ) :=
  (faceMaskSystem S hheads).palette (@coordinateArity r)
    (OrderedTree.nodeCount ↥(faceInputMask S) (Fintype.card (ActualFace r n) + 1))
    (Fintype.card (ActualFace r n))

theorem treePalette_excludes_all_orders (S : TestFamily r)
    (hheads : (headCoordinates S).Nonempty) (F : UHypergraph r (Fin n))
    (hF : ¬ FaceLayered S F) :
    ∀ σ : Equiv.Perm (Fin n),
      ¬ (faceArray (F.map σ.toEmbedding)).Admits (obstructionTreePalette S hheads n) := by
  intro σ hσ
  have w := (faceMaskSystem S hheads).admits_bounded_palette_layering
    (faceArray (F.map σ.toEmbedding)) (Nat.le_succ _) hσ
  apply hF
  refine ⟨σ, ?_⟩
  simpa only [LayeredInOrder, faceMaskSystem_masks] using w

/-- Every non-layered finite hypergraph has one finite positive-completion
palette excluding all vertex orders simultaneously. -/
theorem exists_finite_palette_obstruction (S : TestFamily r)
    (F : UHypergraph r (Fin n)) (hF : ¬ FaceLayered S F) :
    ∃ P : FiniteFacePalette r,
      P.palette.HasPositiveCompletion (permutedInputMasks S) ∧
      ∀ σ : Equiv.Perm (Fin n), ¬ (faceArray (F.map σ.toEmbedding)).Admits P.palette := by
  have hheads : (headCoordinates S).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    apply hF
    apply faceLayered_of_no_heads
    intro A
    exact (headCoordinates_eq_empty_iff S).mp hempty A.val A.property
  by_cases hinput : (faceInputMask S).Nonempty
  · let P : FiniteFacePalette r :=
      { Color := Fin r × (faceMaskSystem S hheads).Colors
          (OrderedTree.nodeCount ↥(faceInputMask S) (Fintype.card (ActualFace r n) + 1))
          (Fintype.card (ActualFace r n) + 1)
        colorFinite := inferInstance
        colorType := Prod.fst
        colors_surjective := faceTreePalette_colors_surjective S hheads hinput _
        palette := obstructionTreePalette S hheads n }
    exact ⟨P, faceTreePalette_positive S hheads _, treePalette_excludes_all_orders S hheads F hF⟩
  · have hempty : faceInputMask S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hinput
    let P : FiniteFacePalette r :=
      { Color := EmptyInputColor (ProperCoordinate r) (Fin r)
        colorFinite := inferInstance
        colorType := Prod.fst
        colors_surjective := emptyInputPalette_colors_surjective (C := ProperCoordinate r)
        palette := emptyInputPalette (@coordinateArity r) }
    refine ⟨P, ?_, emptyInputPalette_excludes_all_orders S hempty F hF⟩
    rw [permutedInputMasks_eq_emptyMask S hempty]
    exact emptyInputPalette_positive _

/-- The complete finite-palette characterization of the face-layer condition.
The host-density equivalence is a further theorem, not part of this result. -/
theorem faceLayered_iff_admits_every_finite_palette (S : TestFamily r)
    (F : UHypergraph r (Fin n)) :
    FaceLayered S F ↔
      ∀ P : FiniteFacePalette r, P.palette.HasPositiveCompletion (permutedInputMasks S) →
        ∃ σ : Equiv.Perm (Fin n), (faceArray (F.map σ.toEmbedding)).Admits P.palette := by
  constructor
  · rintro ⟨σ, hσ⟩ P hP
    exact ⟨σ, hσ.admits P.palette hP P.colors_surjective⟩
  · intro h
    by_contra hF
    obtain ⟨P, hP, hexcludes⟩ := exists_finite_palette_obstruction S F hF
    obtain ⟨σ, hσ⟩ := h P hP
    exact hexcludes σ hσ

end
end GeneralUniformTuran
