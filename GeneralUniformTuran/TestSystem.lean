module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max

/-!
# Coordinate tests, input downsets, and head coordinates

The coordinate sets are subsets of `Fin r`.  Input and head coordinates
are restricted to the nonempty proper faces.  This agrees with the
paper's definition whenever every test is proper, and also gives a
convenient interpretation for a test family containing the full set.
-/

public section

namespace GeneralUniformTuran

abbrev Coordinate (r : ℕ) := Finset (Fin r)

abbrev TestFamily (r : ℕ) := Finset (Coordinate r)

variable {r : ℕ}

@[expose] def IsProperFace (A : Coordinate r) : Prop :=
  A.Nonempty ∧ A ≠ Finset.univ

@[expose] def ProperTests (S : TestFamily r) : Prop :=
  ∀ A ∈ S, A ≠ Finset.univ

@[expose] def Downset (S : TestFamily r) (A : Coordinate r) : Prop :=
  A = ∅ ∨ ∃ T ∈ S, A ⊆ T

@[expose] def IsInput (S : TestFamily r) (A : Coordinate r) : Prop :=
  IsProperFace A ∧ Downset S A

@[expose] def IsHead (S : TestFamily r) (A : Coordinate r) : Prop :=
  IsProperFace A ∧ ¬ Downset S A

instance isProperFaceDecidable (A : Coordinate r) : Decidable (IsProperFace A) :=
  inferInstanceAs (Decidable (A.Nonempty ∧ A ≠ Finset.univ))

instance properTestsDecidable (S : TestFamily r) : Decidable (ProperTests S) :=
  inferInstanceAs (Decidable (∀ A ∈ S, A ≠ Finset.univ))

instance downsetDecidable (S : TestFamily r) (A : Coordinate r) : Decidable (Downset S A) :=
  inferInstanceAs (Decidable (A = ∅ ∨ ∃ T ∈ S, A ⊆ T))

instance isInputDecidable (S : TestFamily r) (A : Coordinate r) : Decidable (IsInput S A) :=
  inferInstanceAs (Decidable (IsProperFace A ∧ Downset S A))

instance isHeadDecidable (S : TestFamily r) (A : Coordinate r) : Decidable (IsHead S A) :=
  inferInstanceAs (Decidable (IsProperFace A ∧ ¬ Downset S A))

@[expose] def properFaces (r : ℕ) : Finset (Coordinate r) :=
  Finset.univ.filter IsProperFace

@[expose] def inputCoordinates (S : TestFamily r) : Finset (Coordinate r) :=
  (properFaces r).filter (Downset S)

@[expose] def headCoordinates (S : TestFamily r) : Finset (Coordinate r) :=
  (properFaces r).filter (fun A => ¬ Downset S A)

theorem isProperFace_iff_nonempty_card_lt (A : Coordinate r) :
    IsProperFace A ↔ A.Nonempty ∧ A.card < r := by
  have hcard : A.card < r ↔ A ≠ Finset.univ := by
    simpa using A.card_lt_iff_ne_univ
  exact and_congr_right (fun _ => hcard.symm)

theorem properTests_iff_univ_notMem (S : TestFamily r) :
    ProperTests S ↔ Finset.univ ∉ S := by
  constructor
  · intro hS hfull
    exact hS Finset.univ hfull rfl
  · intro hS A hA hfull
    apply hS
    simpa [hfull] using hA

@[simp] theorem mem_properFaces (A : Coordinate r) :
    A ∈ properFaces r ↔ IsProperFace A := by
  simp [properFaces]

@[simp] theorem mem_inputCoordinates (S : TestFamily r) (A : Coordinate r) :
    A ∈ inputCoordinates S ↔ IsInput S A := by
  simp [inputCoordinates, IsInput]

@[simp] theorem mem_headCoordinates (S : TestFamily r) (A : Coordinate r) :
    A ∈ headCoordinates S ↔ IsHead S A := by
  simp [headCoordinates, IsHead]

@[simp] theorem downset_empty (S : TestFamily r) : Downset S ∅ :=
  Or.inl rfl

theorem downset_of_mem {S : TestFamily r} {A : Coordinate r} (hA : A ∈ S) :
    Downset S A :=
  Or.inr ⟨A, hA, Finset.Subset.refl A⟩

theorem downset_mono {S : TestFamily r} {A B : Coordinate r}
    (hAB : A ⊆ B) (hB : Downset S B) : Downset S A := by
  rcases hB with hB | ⟨T, hT, hBT⟩
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have : x ∈ B := hAB hx
    simp [hB] at this
  · exact Or.inr ⟨T, hT, hAB.trans hBT⟩

theorem downset_mono_tests {S T : TestFamily r} (hST : S ⊆ T)
    {A : Coordinate r} (hA : Downset S A) : Downset T A := by
  rcases hA with hA | ⟨B, hB, hAB⟩
  · exact Or.inl hA
  · exact Or.inr ⟨B, hST hB, hAB⟩

theorem proper_of_nonempty_downset {S : TestFamily r} (hS : ProperTests S)
    {A : Coordinate r} (hA : A.Nonempty) (hD : Downset S A) : IsProperFace A := by
  refine ⟨hA, ?_⟩
  intro hfull
  rcases hD with hempty | ⟨T, hT, hAT⟩
  · exact hA.ne_empty hempty
  · apply hS T hT
    apply Finset.Subset.antisymm (Finset.subset_univ T)
    simpa [hfull] using hAT

theorem isInput_iff_nonempty_downset {S : TestFamily r} (hS : ProperTests S)
    (A : Coordinate r) : IsInput S A ↔ A.Nonempty ∧ Downset S A := by
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · exact fun h => ⟨proper_of_nonempty_downset hS h.1 h.2, h.2⟩

theorem input_downward {S : TestFamily r} {A B : Coordinate r}
    (hA : IsProperFace A) (hAB : A ⊆ B) (hB : IsInput S B) : IsInput S A :=
  ⟨hA, downset_mono hAB hB.2⟩

theorem head_upward {S : TestFamily r} {A B : Coordinate r}
    (hA : IsHead S A) (hAB : A ⊆ B) (hB : IsProperFace B) : IsHead S B :=
  ⟨hB, fun hD => hA.2 (downset_mono hAB hD)⟩

theorem input_or_head {S : TestFamily r} {A : Coordinate r}
    (hA : IsProperFace A) : IsInput S A ∨ IsHead S A := by
  by_cases hD : Downset S A
  · exact Or.inl ⟨hA, hD⟩
  · exact Or.inr ⟨hA, hD⟩

theorem not_input_and_head (S : TestFamily r) (A : Coordinate r) :
    ¬ (IsInput S A ∧ IsHead S A) :=
  fun h => h.2.2 h.1.2

theorem inputCoordinates_disjoint_headCoordinates (S : TestFamily r) :
    Disjoint (inputCoordinates S) (headCoordinates S) := by
  apply Finset.disjoint_left.mpr
  intro A hA hB
  exact not_input_and_head S A
    ⟨(mem_inputCoordinates S A).mp hA, (mem_headCoordinates S A).mp hB⟩

theorem inputCoordinates_union_headCoordinates (S : TestFamily r) :
    inputCoordinates S ∪ headCoordinates S = properFaces r := by
  ext A
  simp only [Finset.mem_union, mem_inputCoordinates, mem_headCoordinates, mem_properFaces]
  constructor
  · exact fun h => h.elim And.left And.left
  · exact input_or_head

@[simp] theorem downset_no_tests (A : Coordinate r) :
    Downset (∅ : TestFamily r) A ↔ A = ∅ := by
  simp [Downset]

@[simp] theorem downset_empty_test (A : Coordinate r) :
    Downset ({∅} : TestFamily r) A ↔ A = ∅ := by
  simp [Downset]

@[simp] theorem inputCoordinates_no_tests :
    inputCoordinates (∅ : TestFamily r) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  have h := (mem_inputCoordinates (∅ : TestFamily r) A).mp hA
  exact h.1.1.ne_empty ((downset_no_tests A).mp h.2)

@[simp] theorem headCoordinates_no_tests :
    headCoordinates (∅ : TestFamily r) = properFaces r := by
  simpa using inputCoordinates_union_headCoordinates (∅ : TestFamily r)

theorem downset_of_full_test {S : TestFamily r} (hS : Finset.univ ∈ S)
    (A : Coordinate r) : Downset S A :=
  Or.inr ⟨Finset.univ, hS, Finset.subset_univ A⟩

theorem headCoordinates_empty_of_full_test {S : TestFamily r}
    (hS : Finset.univ ∈ S) : headCoordinates S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  exact ((mem_headCoordinates S A).mp hA).2 (downset_of_full_test hS A)

theorem headCoordinates_eq_empty_iff (S : TestFamily r) :
    headCoordinates S = ∅ ↔ ∀ A, IsProperFace A → Downset S A := by
  constructor
  · intro h A hA
    by_contra hD
    have hmem : A ∈ headCoordinates S := (mem_headCoordinates S A).mpr ⟨hA, hD⟩
    simp [h] at hmem
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    have hhead := (mem_headCoordinates S A).mp hA
    exact hhead.2 (h A hhead.1)

@[expose] def permuteCoordinate (σ : Equiv.Perm (Fin r)) (A : Coordinate r) : Coordinate r :=
  A.map σ.toEmbedding

@[expose] def permuteTests (σ : Equiv.Perm (Fin r)) (S : TestFamily r) : TestFamily r :=
  S.image (permuteCoordinate σ)

@[simp] theorem mem_permuteCoordinate (σ : Equiv.Perm (Fin r))
    (A : Coordinate r) (i : Fin r) :
    i ∈ permuteCoordinate σ A ↔ σ.symm i ∈ A := by
  simp only [permuteCoordinate, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro hi
    exact ⟨σ.symm i, hi, σ.apply_symm_apply i⟩

@[simp] theorem permuteCoordinate_empty (σ : Equiv.Perm (Fin r)) :
    permuteCoordinate σ ∅ = ∅ := by
  simp [permuteCoordinate]

@[simp] theorem permuteCoordinate_refl (A : Coordinate r) :
    permuteCoordinate (Equiv.refl (Fin r)) A = A := by
  ext i
  simp

@[simp] theorem permuteCoordinate_univ (σ : Equiv.Perm (Fin r)) :
    permuteCoordinate σ Finset.univ = Finset.univ := by
  ext i
  simp

@[simp] theorem permuteCoordinate_symm_apply (σ : Equiv.Perm (Fin r))
    (A : Coordinate r) : permuteCoordinate σ.symm (permuteCoordinate σ A) = A := by
  ext i
  simp

@[simp] theorem permuteCoordinate_apply_symm (σ : Equiv.Perm (Fin r))
    (A : Coordinate r) : permuteCoordinate σ (permuteCoordinate σ.symm A) = A := by
  ext i
  simp

@[simp] theorem permuteTests_refl (S : TestFamily r) :
    permuteTests (Equiv.refl (Fin r)) S = S := by
  have h : permuteCoordinate (Equiv.refl (Fin r)) = id :=
    funext permuteCoordinate_refl
  simp only [permuteTests, h, Finset.image_id]

@[simp] theorem permuteTests_symm_apply (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) : permuteTests σ.symm (permuteTests σ S) = S := by
  have h : permuteCoordinate σ.symm ∘ permuteCoordinate σ = id :=
    funext (permuteCoordinate_symm_apply σ)
  simp only [permuteTests, Finset.image_image, h, Finset.image_id]

@[simp] theorem permuteTests_apply_symm (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) : permuteTests σ (permuteTests σ.symm S) = S := by
  have h : permuteCoordinate σ ∘ permuteCoordinate σ.symm = id :=
    funext (permuteCoordinate_apply_symm σ)
  simp only [permuteTests, Finset.image_image, h, Finset.image_id]

theorem permuteCoordinate_injective (σ : Equiv.Perm (Fin r)) :
    Function.Injective (permuteCoordinate σ) := by
  intro A B h
  have := congrArg (permuteCoordinate σ.symm) h
  simpa using this

@[simp] theorem permuteCoordinate_eq_empty_iff (σ : Equiv.Perm (Fin r))
    (A : Coordinate r) : permuteCoordinate σ A = ∅ ↔ A = ∅ := by
  constructor
  · intro h
    have := congrArg (permuteCoordinate σ.symm) h
    simpa using this
  · intro h
    simp [h]

@[simp] theorem permuteCoordinate_eq_univ_iff (σ : Equiv.Perm (Fin r))
    (A : Coordinate r) : permuteCoordinate σ A = Finset.univ ↔ A = Finset.univ := by
  constructor
  · intro h
    have := congrArg (permuteCoordinate σ.symm) h
    simpa using this
  · intro h
    simp [h]

@[simp] theorem permuteCoordinate_card (σ : Equiv.Perm (Fin r))
    (A : Coordinate r) : (permuteCoordinate σ A).card = A.card := by
  simp [permuteCoordinate]

@[simp] theorem permuteCoordinate_subset_iff (σ : Equiv.Perm (Fin r))
    (A B : Coordinate r) : permuteCoordinate σ A ⊆ permuteCoordinate σ B ↔ A ⊆ B := by
  constructor
  · intro h i hi
    have hAi : σ i ∈ permuteCoordinate σ A := by simpa using hi
    have hBi := h hAi
    simpa using hBi
  · intro h i hi
    exact (mem_permuteCoordinate σ B i).mpr
      (h ((mem_permuteCoordinate σ A i).mp hi))

@[simp] theorem isProperFace_permute_iff (σ : Equiv.Perm (Fin r))
    (A : Coordinate r) : IsProperFace (permuteCoordinate σ A) ↔ IsProperFace A := by
  simp [IsProperFace, Finset.nonempty_iff_ne_empty]

@[simp] theorem downset_permute_iff (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) (A : Coordinate r) :
    Downset (permuteTests σ S) (permuteCoordinate σ A) ↔ Downset S A := by
  constructor
  · rintro (h | ⟨T, hT, hAT⟩)
    · exact Or.inl ((permuteCoordinate_eq_empty_iff σ A).mp h)
    · rcases Finset.mem_image.mp hT with ⟨U, hU, rfl⟩
      exact Or.inr ⟨U, hU, (permuteCoordinate_subset_iff σ A U).mp hAT⟩
  · rintro (h | ⟨T, hT, hAT⟩)
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨permuteCoordinate σ T, Finset.mem_image_of_mem _ hT,
        (permuteCoordinate_subset_iff σ A T).mpr hAT⟩

@[simp] theorem isInput_permute_iff (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) (A : Coordinate r) :
    IsInput (permuteTests σ S) (permuteCoordinate σ A) ↔ IsInput S A := by
  simp [IsInput]

@[simp] theorem isHead_permute_iff (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) (A : Coordinate r) :
    IsHead (permuteTests σ S) (permuteCoordinate σ A) ↔ IsHead S A := by
  simp [IsHead]

theorem properTests_permute {S : TestFamily r} (hS : ProperTests S)
    (σ : Equiv.Perm (Fin r)) : ProperTests (permuteTests σ S) := by
  intro A hA hfull
  rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
  exact hS B hB ((permuteCoordinate_eq_univ_iff σ B).mp hfull)

@[simp] theorem properTests_permute_iff (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) : ProperTests (permuteTests σ S) ↔ ProperTests S := by
  constructor
  · intro h
    simpa using properTests_permute h σ.symm
  · exact fun h => properTests_permute h σ

theorem inputCoordinates_permute (σ : Equiv.Perm (Fin r)) (S : TestFamily r) :
    inputCoordinates (permuteTests σ S) = (inputCoordinates S).image (permuteCoordinate σ) := by
  ext A
  constructor
  · intro hA
    refine Finset.mem_image.mpr ⟨permuteCoordinate σ.symm A, ?_, by simp⟩
    apply (mem_inputCoordinates S _).mpr
    apply (isInput_permute_iff σ S _).mp
    simpa using (mem_inputCoordinates (permuteTests σ S) A).mp hA
  · intro hA
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    apply (mem_inputCoordinates _ _).mpr
    exact (isInput_permute_iff σ S B).mpr ((mem_inputCoordinates S B).mp hB)

theorem headCoordinates_permute (σ : Equiv.Perm (Fin r)) (S : TestFamily r) :
    headCoordinates (permuteTests σ S) = (headCoordinates S).image (permuteCoordinate σ) := by
  ext A
  constructor
  · intro hA
    refine Finset.mem_image.mpr ⟨permuteCoordinate σ.symm A, ?_, by simp⟩
    apply (mem_headCoordinates S _).mpr
    apply (isHead_permute_iff σ S _).mp
    simpa using (mem_headCoordinates (permuteTests σ S) A).mp hA
  · intro hA
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    apply (mem_headCoordinates _ _).mpr
    exact (isHead_permute_iff σ S B).mpr ((mem_headCoordinates S B).mp hB)

@[simp] theorem inputCoordinates_permute_card (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) : (inputCoordinates (permuteTests σ S)).card = (inputCoordinates S).card := by
  rw [inputCoordinates_permute]
  exact Finset.card_image_of_injective _ (permuteCoordinate_injective σ)

@[simp] theorem headCoordinates_permute_card (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) : (headCoordinates (permuteTests σ S)).card = (headCoordinates S).card := by
  rw [headCoordinates_permute]
  exact Finset.card_image_of_injective _ (permuteCoordinate_injective σ)

/-- The finite family of input masks allowed by coordinate permutations. -/
@[expose] def inputMasks (S : TestFamily r) : Finset (Finset (Coordinate r)) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin r) => inputCoordinates (permuteTests σ S))

@[simp] theorem mem_inputMasks (S : TestFamily r) (I : Finset (Coordinate r)) :
    I ∈ inputMasks S ↔ ∃ σ : Equiv.Perm (Fin r), inputCoordinates (permuteTests σ S) = I := by
  simp [inputMasks]

theorem inputCoordinates_mem_inputMasks (S : TestFamily r) :
    inputCoordinates S ∈ inputMasks S := by
  apply (mem_inputMasks S _).mpr
  exact ⟨Equiv.refl _, by simp⟩

theorem inputMasks_nonempty (S : TestFamily r) : (inputMasks S).Nonempty :=
  ⟨inputCoordinates S, inputCoordinates_mem_inputMasks S⟩

theorem inputMasks_cardinality {S : TestFamily r} {I : Finset (Coordinate r)}
    (hI : I ∈ inputMasks S) : I.card = (inputCoordinates S).card := by
  rcases (mem_inputMasks S I).mp hI with ⟨σ, rfl⟩
  exact inputCoordinates_permute_card σ S

theorem inputMask_subset_properFaces {S : TestFamily r} {I : Finset (Coordinate r)}
    (hI : I ∈ inputMasks S) : I ⊆ properFaces r := by
  rcases (mem_inputMasks S I).mp hI with ⟨σ, rfl⟩
  exact Finset.filter_subset _ _

@[expose] def maximalTests (S : TestFamily r) : TestFamily r :=
  S.filter (fun T => ∀ U ∈ S, T ⊆ U → U = T)

theorem maximalTests_subset (S : TestFamily r) : maximalTests S ⊆ S :=
  Finset.filter_subset _ _

theorem exists_mem_maximalTests_superset {S : TestFamily r} {T : Coordinate r}
    (hT : T ∈ S) : ∃ U ∈ maximalTests S, T ⊆ U := by
  let supersets := S.filter (fun U => T ⊆ U)
  have hnonempty : supersets.Nonempty :=
    ⟨T, Finset.mem_filter.mpr ⟨hT, Finset.Subset.refl T⟩⟩
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image supersets Finset.card hnonempty
  have hUS : U ∈ S := (Finset.mem_filter.mp hU).1
  have hTU : T ⊆ U := (Finset.mem_filter.mp hU).2
  refine ⟨U, Finset.mem_filter.mpr ⟨hUS, ?_⟩, hTU⟩
  intro W hW hUW
  have hWsup : W ∈ supersets := Finset.mem_filter.mpr ⟨hW, hTU.trans hUW⟩
  exact (Finset.eq_of_subset_of_card_le hUW (hmax W hWsup)).symm

@[simp] theorem downset_maximalTests_iff (S : TestFamily r) (A : Coordinate r) :
    Downset (maximalTests S) A ↔ Downset S A := by
  constructor
  · exact downset_mono_tests (maximalTests_subset S)
  · rintro (hA | ⟨T, hT, hAT⟩)
    · exact Or.inl hA
    · obtain ⟨U, hU, hTU⟩ := exists_mem_maximalTests_superset hT
      exact Or.inr ⟨U, hU, hAT.trans hTU⟩

@[simp] theorem inputCoordinates_maximalTests (S : TestFamily r) :
    inputCoordinates (maximalTests S) = inputCoordinates S := by
  ext A
  simp [IsInput]

@[simp] theorem headCoordinates_maximalTests (S : TestFamily r) :
    headCoordinates (maximalTests S) = headCoordinates S := by
  ext A
  simp [IsHead]

end GeneralUniformTuran
