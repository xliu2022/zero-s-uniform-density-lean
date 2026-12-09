module

public import GeneralUniformTuran.Density

/-!
# Invariance of coordinate-test density

Several smaller coordinate tests can be absorbed, by conjunction, into a
test on a containing coordinate set.  Consequently the density condition
depends only on the generated downset when the error is nonnegative.
Passing to maximal tests preserves the condition for every real error.
Permuting coordinate positions also preserves the density condition,
by an explicit bijection on injective ordered tuples.
-/

public section

open scoped Classical

namespace GeneralUniformTuran

open UniformTuran UniformTuran.UHypergraph

noncomputable section

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Restrict a function on a larger coordinate set to a smaller set. -/
@[expose] def coordinateRestriction {I J : Coordinate r} (hIJ : I ⊆ J)
    (y : J → V) : I → V :=
  fun i => y ⟨i.val, hIJ i.property⟩

omit [Fintype V] [DecidableEq V] in
@[simp] theorem coordinateRestriction_tuple {I J : Coordinate r} (hIJ : I ⊆ J)
    (x : Fin r ↪ V) :
    coordinateRestriction hIJ (fun i : J => x i.val) = (fun i : I => x i.val) := rfl

/-- Each large test records every prescribed smaller test it contains. -/
@[expose] def absorbedTestRelations (T : TestFamily r) (G : TestRelations r V) :
    TestRelations r V :=
  fun J => Finset.univ.filter (fun y =>
    ∀ I ∈ T, ∀ hIJ : I ⊆ J, coordinateRestriction hIJ y ∈ G I)

theorem testTupleSet_absorbed {S T : TestFamily r}
    (hcover : ∀ I ∈ T, ∃ J ∈ S, I ⊆ J) (G : TestRelations r V) :
    testTupleSet S (absorbedTestRelations T G) = testTupleSet T G := by
  ext x
  simp only [mem_testTupleSet]
  constructor
  · intro hx I hI
    obtain ⟨J, hJ, hIJ⟩ := hcover I hI
    have h := (Finset.mem_filter.mp (hx J hJ)).2 I hI hIJ
    simpa only [coordinateRestriction_tuple] using h
  · intro hx J _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro I hI hIJ
    simpa only [coordinateRestriction_tuple] using hx I hI

/-- Every smaller test may be absorbed into one of the available larger tests. -/
theorem sDense_of_test_cover {S T : TestFamily r} {d eta : ℝ}
    {H : UHypergraph r V} (hcover : ∀ I ∈ T, ∃ J ∈ S, I ⊆ J)
    (h : SDense S d eta H) : SDense T d eta H := by
  intro G
  have ht := testTupleSet_absorbed hcover G
  have he : testEdgeTupleSet S H (absorbedTestRelations T G) =
      testEdgeTupleSet T H G := by
    simp only [testEdgeTupleSet, ht]
  simpa only [ht, he] using h (absorbedTestRelations T G)

/-- Maximal-test reduction is exact, including for negative error parameters. -/
@[simp] theorem sDense_maximalTests_iff {S : TestFamily r} {d eta : ℝ}
    {H : UHypergraph r V} : SDense (maximalTests S) d eta H ↔ SDense S d eta H := by
  constructor
  · exact sDense_of_test_cover (fun _ hI => exists_mem_maximalTests_superset hI)
  · exact sDense_of_tests_subset (maximalTests_subset S)

/-- An empty-coordinate test either accepts every tuple or rejects every tuple. -/
theorem sDense_singleton_empty_iff {d eta : ℝ} {H : UHypergraph r V}
    (heta : 0 ≤ eta) : SDense ({∅} : TestFamily r) d eta H ↔ SDense ∅ d eta H := by
  constructor
  · exact sDense_of_tests_subset (Finset.empty_subset _)
  · intro h G
    by_cases hG : (G ∅).Nonempty
    · have ht : testTupleSet ({∅} : TestFamily r) G = testTupleSet ∅ G := by
        ext x
        simp only [mem_testTupleSet]
        constructor
        · intro _ I hI
          simp at hI
        · intro _ I hI
          have hIeq : I = ∅ := Finset.mem_singleton.mp hI
          subst I
          obtain ⟨y, hy⟩ := hG
          have hfun : (fun i : (∅ : Coordinate r) => x i.val) = y := by
            funext i
            exact False.elim ((Finset.notMem_empty i.val) i.property)
          simpa only [hfun] using hy
      have he : testEdgeTupleSet ({∅} : TestFamily r) H G = testEdgeTupleSet ∅ H G := by
        simp only [testEdgeTupleSet, ht]
      simpa only [ht, he] using h G
    · have hGe : G ∅ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
      have ht : testTupleSet ({∅} : TestFamily r) G = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hmem := (mem_testTupleSet.mp hx) ∅ (Finset.mem_singleton_self _)
        simp [hGe] at hmem
      have hnonneg : 0 ≤ eta * (Fintype.card V : ℝ) ^ r :=
        mul_nonneg heta (by positivity)
      simpa [testEdgeTupleSet, ht] using neg_nonpos.mpr hnonneg

/-- Inclusion of generated downsets gives the corresponding density implication. -/
theorem sDense_of_downset_le {S T : TestFamily r} {d eta : ℝ}
    {H : UHypergraph r V} (heta : 0 ≤ eta)
    (hD : ∀ I, Downset T I → Downset S I) (h : SDense S d eta H) :
    SDense T d eta H := by
  by_cases hS : S.Nonempty
  · apply sDense_of_test_cover (S := S) _ h
    intro I hI
    rcases hD I (downset_of_mem hI) with hIempty | ⟨J, hJ, hIJ⟩
    · obtain ⟨J, hJ⟩ := hS
      exact ⟨J, hJ, by simp [hIempty]⟩
    · exact ⟨J, hJ, hIJ⟩
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    have hT : T ⊆ ({∅} : TestFamily r) := by
      intro I hI
      apply Finset.mem_singleton.mpr
      exact (downset_no_tests I).mp (hD I (downset_of_mem hI))
    exact sDense_of_tests_subset hT ((sDense_singleton_empty_iff heta).mpr h)

theorem sDense_iff_of_downset_eq {S T : TestFamily r} {d eta : ℝ}
    {H : UHypergraph r V} (heta : 0 ≤ eta)
    (hD : ∀ I, Downset S I ↔ Downset T I) :
    SDense S d eta H ↔ SDense T d eta H :=
  ⟨sDense_of_downset_le heta (fun I => (hD I).mpr),
    sDense_of_downset_le heta (fun I => (hD I).mp)⟩

theorem sAdmissible_of_downset_le {S T : TestFamily r}
    {family : ForbiddenFamily r} {d : ℝ}
    (hD : ∀ I, Downset T I → Downset S I)
    (h : SAdmissible S family d) : SAdmissible T family d := by
  refine ⟨h.1, ?_⟩
  intro eta heta n0
  obtain ⟨n, hn, H, hfree, hdense⟩ := h.2 eta heta n0
  exact ⟨n, hn, H, hfree, sDense_of_downset_le heta.le hD hdense⟩

theorem sAdmissible_iff_of_downset_eq {S T : TestFamily r}
    {family : ForbiddenFamily r} {d : ℝ}
    (hD : ∀ I, Downset S I ↔ Downset T I) :
    SAdmissible S family d ↔ SAdmissible T family d :=
  ⟨sAdmissible_of_downset_le (fun I => (hD I).mpr),
    sAdmissible_of_downset_le (fun I => (hD I).mp)⟩

theorem sTuranDensity_eq_of_downset_eq {S T : TestFamily r}
    (hD : ∀ I, Downset S I ↔ Downset T I) (family : ForbiddenFamily r) :
    sTuranDensity S family = sTuranDensity T family := by
  apply congrArg sSup
  ext d
  exact sAdmissible_iff_of_downset_eq hD

@[simp] theorem sAdmissible_maximalTests_iff (S : TestFamily r)
    (family : ForbiddenFamily r) (d : ℝ) :
    SAdmissible (maximalTests S) family d ↔ SAdmissible S family d :=
  sAdmissible_iff_of_downset_eq (downset_maximalTests_iff S)

@[simp] theorem sTuranDensity_maximalTests (S : TestFamily r) (family : ForbiddenFamily r) :
    sTuranDensity (maximalTests S) family = sTuranDensity S family :=
  sTuranDensity_eq_of_downset_eq (downset_maximalTests_iff S) family

@[simp] theorem singleSTuranDensity_maximalTests {n : ℕ} (S : TestFamily r)
    (F : UHypergraph r (Fin n)) :
    singleSTuranDensity (maximalTests S) F = singleSTuranDensity S F := by
  simpa only [singleSTuranDensity] using
    sTuranDensity_maximalTests S ({⟨n, F⟩} : ForbiddenFamily r)

@[simp] theorem sTuranDensity_empty_test (family : ForbiddenFamily r) :
    sTuranDensity ({∅} : TestFamily r) family = sTuranDensity ∅ family := by
  apply sTuranDensity_eq_of_downset_eq _ family
  intro I
  simp

/-- Reindex an injective tuple along a permutation of its coordinate positions. -/
@[expose] def permuteTuple (σ : Equiv.Perm (Fin r)) (x : Fin r ↪ V) : Fin r ↪ V :=
  σ.symm.toEmbedding.trans x

omit [Fintype V] [DecidableEq V] in
@[simp] theorem permuteTuple_symm_apply (σ : Equiv.Perm (Fin r)) (x : Fin r ↪ V) :
    permuteTuple σ.symm (permuteTuple σ x) = x := by
  ext i
  simp [permuteTuple]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem permuteTuple_apply_symm (σ : Equiv.Perm (Fin r)) (x : Fin r ↪ V) :
    permuteTuple σ (permuteTuple σ.symm x) = x := by
  ext i
  simp [permuteTuple]

/-- The bijection on ordered tuples induced by a coordinate permutation. -/
@[expose] def tuplePermutation (σ : Equiv.Perm (Fin r)) :
    (Fin r ↪ V) ≃ (Fin r ↪ V) where
  toFun := permuteTuple σ
  invFun := permuteTuple σ.symm
  left_inv := permuteTuple_symm_apply σ
  right_inv := permuteTuple_apply_symm σ

omit [Fintype V] in
@[simp] theorem orderedTupleImage_permuteTuple (σ : Equiv.Perm (Fin r))
    (x : Fin r ↪ V) : orderedTupleImage (permuteTuple σ x) = orderedTupleImage x := by
  simp only [orderedTupleImage, permuteTuple, ← Finset.map_map, Finset.map_univ_equiv]

/-- Pull a relation on the permuted coordinate set back to the original set. -/
@[expose] def pullbackTestRelations (σ : Equiv.Perm (Fin r)) (G : TestRelations r V) :
    TestRelations r V :=
  fun I => Finset.univ.filter (fun y =>
    (fun j : permuteCoordinate σ I =>
      y ⟨σ.symm j.val, (mem_permuteCoordinate σ I j.val).mp j.property⟩) ∈
        G (permuteCoordinate σ I))

theorem mem_testTupleSet_pullback (σ : Equiv.Perm (Fin r)) (S : TestFamily r)
    (G : TestRelations r V) (x : Fin r ↪ V) :
    x ∈ testTupleSet S (pullbackTestRelations σ G) ↔
      permuteTuple σ x ∈ testTupleSet (permuteTests σ S) G := by
  simp only [mem_testTupleSet]
  constructor
  · intro hx J hJ
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
    exact (Finset.mem_filter.mp (hx I hI)).2
  · intro hx I hI
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hx _ (Finset.mem_image_of_mem _ hI)⟩

theorem testTupleSet_pullback_card (σ : Equiv.Perm (Fin r)) (S : TestFamily r)
    (G : TestRelations r V) :
    (testTupleSet S (pullbackTestRelations σ G)).card =
      (testTupleSet (permuteTests σ S) G).card :=
  Finset.card_equiv (tuplePermutation σ) (mem_testTupleSet_pullback σ S G)

theorem testEdgeTupleSet_pullback_card (σ : Equiv.Perm (Fin r)) (S : TestFamily r)
    (H : UHypergraph r V) (G : TestRelations r V) :
    (testEdgeTupleSet S H (pullbackTestRelations σ G)).card =
      (testEdgeTupleSet (permuteTests σ S) H G).card := by
  apply Finset.card_equiv (tuplePermutation σ)
  intro x
  change x ∈ testEdgeTupleSet S H (pullbackTestRelations σ G) ↔
    permuteTuple σ x ∈ testEdgeTupleSet (permuteTests σ S) H G
  simp only [mem_testEdgeTupleSet, mem_testTupleSet_pullback, orderedTupleImage_permuteTuple]

/-- Renaming coordinate positions leaves the density inequality unchanged. -/
theorem sDense_permute {S : TestFamily r} {d eta : ℝ} {H : UHypergraph r V}
    (σ : Equiv.Perm (Fin r)) (h : SDense S d eta H) :
    SDense (permuteTests σ S) d eta H := by
  intro G
  simpa only [testTupleSet_pullback_card, testEdgeTupleSet_pullback_card] using
    h (pullbackTestRelations σ G)

@[simp] theorem sDense_permute_iff (σ : Equiv.Perm (Fin r))
    {S : TestFamily r} {d eta : ℝ} {H : UHypergraph r V} :
    SDense (permuteTests σ S) d eta H ↔ SDense S d eta H := by
  constructor
  · intro h
    simpa only [permuteTests_symm_apply] using sDense_permute σ.symm h
  · exact sDense_permute σ

@[simp] theorem sAdmissible_permute_iff (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) (family : ForbiddenFamily r) (d : ℝ) :
    SAdmissible (permuteTests σ S) family d ↔ SAdmissible S family d := by
  simp only [SAdmissible, sDense_permute_iff]

@[simp] theorem sTuranDensity_permute (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) (family : ForbiddenFamily r) :
    sTuranDensity (permuteTests σ S) family = sTuranDensity S family := by
  unfold sTuranDensity
  simp only [sAdmissible_permute_iff]

@[simp] theorem singleSTuranDensity_permute {n : ℕ} (σ : Equiv.Perm (Fin r))
    (S : TestFamily r) (F : UHypergraph r (Fin n)) :
    singleSTuranDensity (permuteTests σ S) F = singleSTuranDensity S F := by
  simpa only [singleSTuranDensity] using
    sTuranDensity_permute σ S ({⟨n, F⟩} : ForbiddenFamily r)

end

end GeneralUniformTuran
