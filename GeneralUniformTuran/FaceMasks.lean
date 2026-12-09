module

public import GeneralUniformTuran.FaceLayered
public import GeneralUniformTuran.TreePalette

/-!
# The exact face masks as an ordered-tree mask system

The branch type is the original finite set of input faces. A permutation of
edge positions transports this set bijectively to the input faces at that
stage. Thus the universal typed-array machinery uses exactly the masks in
the definition of `FaceLayered`, with the original coordinate positions.
-/

@[expose] public section

namespace GeneralUniformTuran

noncomputable section
open scoped Classical

variable {r : ℕ}

def properCoordinatePermutation (σ : Equiv.Perm (Fin r)) :
    Equiv.Perm (ProperCoordinate r) where
  toFun A := ⟨permuteCoordinate σ A.val, (isProperFace_permute_iff σ A.val).mpr A.property⟩
  invFun A := ⟨permuteCoordinate σ.symm A.val,
    (isProperFace_permute_iff σ.symm A.val).mpr A.property⟩
  left_inv A := by apply Subtype.ext; simp
  right_inv A := by apply Subtype.ext; simp

@[simp] theorem properCoordinatePermutation_arity (σ : Equiv.Perm (Fin r))
    (A : ProperCoordinate r) :
    coordinateArity (properCoordinatePermutation σ A) = coordinateArity A := by
  apply Fin.ext
  simp [coordinateArity, properCoordinatePermutation]

@[simp] theorem properCoordinatePermutation_mem_mask (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) (A : ProperCoordinate r) :
    properCoordinatePermutation σ A ∈ faceInputMask (permuteTests σ S) ↔
      A ∈ faceInputMask S := by
  simp [properCoordinatePermutation]

def inputCoordinatePermutation (σ : Equiv.Perm (Fin r)) (S : TestFamily r) :
    ↥(faceInputMask S) ≃ ↥(faceInputMask (permuteTests σ S)) :=
  (properCoordinatePermutation σ).subtypeEquiv
    (fun A => (properCoordinatePermutation_mem_mask σ S A).symm)

theorem faceInputMask_permute_card (σ : Equiv.Perm (Fin r)) (S : TestFamily r) :
    (faceInputMask (permuteTests σ S)).card = (faceInputMask S).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (inputCoordinatePermutation σ S)).symm

/-- The permutation masks have a common branch type and retain a head. -/
def faceMaskSystem (S : TestFamily r) (hheads : (headCoordinates S).Nonempty) :
    TreePalette.MaskSystem (ProperCoordinate r) ↥(faceInputMask S) (Equiv.Perm (Fin r)) where
  input σ := faceInputMask (permuteTests σ S)
  tail σ A := (inputCoordinatePermutation σ S A).val
  tail_mem σ A := (inputCoordinatePermutation σ S A).property
  tail_injective σ := Subtype.val_injective.comp (inputCoordinatePermutation σ S).injective
  tail_cover σ A hA := by
    obtain ⟨B, hB⟩ := (inputCoordinatePermutation σ S).surjective ⟨A, hA⟩
    exact ⟨B, congrArg Subtype.val hB⟩
  has_head σ := by
    obtain ⟨A, hA⟩ := hheads
    have hhead : IsHead S A := (mem_headCoordinates S A).mp hA
    let P : ProperCoordinate r := ⟨A, hhead.1⟩
    refine ⟨properCoordinatePermutation σ P, ?_⟩
    rw [properCoordinatePermutation_mem_mask, mem_faceInputMask]
    exact hhead.2

theorem faceMaskSystem_masks (S : TestFamily r) (hheads : (headCoordinates S).Nonempty) :
    (faceMaskSystem S hheads).masks = permutedInputMasks S := by
  ext I
  simp only [TreePalette.MaskSystem.masks, Set.mem_range, permutedInputMasks,
    Set.mem_ofPred_eq, faceMaskSystem]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ.symm⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ.symm⟩

/-- The tree construction has positive completion for the actual `S` masks. -/
theorem faceTreePalette_positive (S : TestFamily r) (hheads : (headCoordinates S).Nonempty)
    (depth : ℕ) :
    ((faceMaskSystem S hheads).palette (@coordinateArity r)
      (OrderedTree.nodeCount ↥(faceInputMask S) (depth + 1)) depth).HasPositiveCompletion
        (permutedInputMasks S) := by
  rw [← faceMaskSystem_masks S hheads]
  exact (faceMaskSystem S hheads).palette_positive_completion_nodeCount _ depth

/-- Every face type has a color in the nonempty-input tree construction. -/
theorem faceTreePalette_colors_surjective (S : TestFamily r)
    (hheads : (headCoordinates S).Nonempty) (hinputs : (faceInputMask S).Nonempty)
    (depth : ℕ) :
    Function.Surjective (Prod.fst : Fin r × (faceMaskSystem S hheads).Colors
      (OrderedTree.nodeCount ↥(faceInputMask S) (depth + 1)) (depth + 1) → Fin r) := by
  let : Nonempty ↥(faceInputMask S) :=
    ⟨⟨hinputs.choose, hinputs.choose_spec⟩⟩
  exact (faceMaskSystem S hheads).palette_colorType_surjective depth

end
end GeneralUniformTuran
