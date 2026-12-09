/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.OrderedTuples
public import GeneralUniformTuran.Palettes.ObservedFaces
public import GeneralUniformTuran.Palettes.ConditionalCapacity

/-!
# Actual test relations in a relative-order class

A permutation sends original positions to their increasing ranks. An original
test on `U` therefore becomes a bounded indicator on `σ(U)`. Its product is
exactly the original test-domain indicator. The observable coordinates are
exactly the corresponding member of the manuscript's face orbit.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette.PermutedTests

open UniformTuran
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable {r q n : ℕ} {S : TestSystem r}

/-- Original test positions expressed in increasing-order coordinates. -/
def permutedScope (σ : Equiv.Perm (Fin r)) (U : Finset (Fin r)) : Finset (Fin r) :=
  U.map σ.toEmbedding

@[simp] theorem mem_permutedScope (σ : Equiv.Perm (Fin r))
    {U : Finset (Fin r)} {i : Fin r} :
    i ∈ permutedScope σ U ↔ σ.symm i ∈ U :=
  Finset.mem_map_equiv

@[simp] theorem permutedScope_symm (σ : Equiv.Perm (Fin r)) (U : Finset (Fin r)) :
    permutedScope σ (permutedScope σ.symm U) = U := by
  ext i
  simp

theorem subset_permutedScope_iff (σ : Equiv.Perm (Fin r)) (A U : Finset (Fin r)) :
    A ⊆ permutedScope σ U ↔ permutedScope σ.symm A ⊆ U := by
  constructor
  · intro h i hi
    have hi' : σ i ∈ A := by simpa using hi
    have hmem := h hi'
    simpa using hmem
  · intro h i hi
    apply (mem_permutedScope σ).mpr
    apply h
    simpa using hi

/-- Observable coordinates in one order class are the actual face-orbit image. -/
theorem mem_permuted_observedFaces (σ : Equiv.Perm (Fin r))
    (S : TestSystem r) (A : Face q (Fin r)) :
    A ∈ permuteFaces σ (observedFaces q S) ↔
      ∃ U ∈ S, A.val ⊆ permutedScope σ U := by
  simp only [permuteFaces, Finset.mem_image]
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨U, hU, hBU⟩ := mem_observedFaces.mp hB
    exact ⟨U, hU, Finset.map_subset_map.mpr hBU⟩
  · rintro ⟨U, hU, hAU⟩
    let B : Face q (Fin r) := Face.map σ.symm.toEmbedding A
    refine ⟨B, mem_observedFaces.mpr ⟨U, hU, ?_⟩, ?_⟩
    · exact (subset_permutedScope_iff σ A.val U).mp hAU
    · apply Subtype.ext
      exact permutedScope_symm σ A.val

theorem permuted_observedFaces_mem_orbit (σ : Equiv.Perm (Fin r))
    (S : TestSystem r) :
    permuteFaces σ (observedFaces q S) ∈ faceOrbit (observedFaces q S) :=
  Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩

/-- Every original test omits a position of an unobserved color coordinate. -/
theorem not_subset_permutedScope_of_not_mem (σ : Equiv.Perm (Fin r))
    (S : TestSystem r) {A : Face q (Fin r)}
    (hA : A ∉ permuteFaces σ (observedFaces q S)) (U : S) :
    ¬ A.val ⊆ permutedScope σ U.val :=
  fun h => hA ((mem_permuted_observedFaces σ S A).mpr ⟨U.val, U.property, h⟩)

/-- An actual original test, pulled back from the permuted local assignment. -/
def testFactor (σ : Equiv.Perm (Fin r)) (Q : TestSystem.Relations S (Fin n))
    (U : S) (y : permutedScope σ U.val → Fin n) : ℝ :=
  if (fun i : U.val => y ⟨σ i.val, Finset.mem_map_of_mem σ.toEmbedding i.property⟩) ∈ Q U
    then 1 else 0

theorem testFactor_mem_Icc (σ : Equiv.Perm (Fin r))
    (Q : TestSystem.Relations S (Fin n)) (U : S)
    (y : permutedScope σ U.val → Fin n) : testFactor σ Q U y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold testFactor
  split_ifs <;> norm_num

/-- The same factor on a full tuple; only the permuted scope is inspected. -/
def testFactorOnTuple (σ : Equiv.Perm (Fin r)) (Q : TestSystem.Relations S (Fin n))
    (U : S) (x : Fin r → Fin n) : ℝ :=
  testFactor σ Q U (fun i => x i.val)

@[simp] theorem testFactorOnTuple_apply (σ : Equiv.Perm (Fin r))
    (Q : TestSystem.Relations S (Fin n)) (U : S) (x : Fin r → Fin n) :
    testFactorOnTuple σ Q U x =
      if (fun i : U.val => x (σ i.val)) ∈ Q U then (1 : ℝ) else 0 := rfl

theorem testFactorOnTuple_mem_Icc (σ : Equiv.Perm (Fin r))
    (Q : TestSystem.Relations S (Fin n)) (U : S) (x : Fin r → Fin n) :
    testFactorOnTuple σ Q U x ∈ Set.Icc (0 : ℝ) 1 :=
  testFactor_mem_Icc σ Q U _

theorem testFactorOnTuple_congr (σ : Equiv.Perm (Fin r))
    (Q : TestSystem.Relations S (Fin n)) (U : S) {x y : Fin r → Fin n}
    (h : ∀ i ∈ permutedScope σ U.val, x i = y i) :
    testFactorOnTuple σ Q U x = testFactorOnTuple σ Q U y := by
  apply congrArg (testFactor σ Q U)
  funext i
  exact h i.val i.property

/-- The finite product of the actual relation indicators. -/
theorem prod_testFactorOnTuple_eq (σ : Equiv.Perm (Fin r))
    (Q : TestSystem.Relations S (Fin n)) (x : Fin r → Fin n) :
    (∏ U : S, testFactorOnTuple σ Q U x) =
      if ∀ U : S, (fun i : U.val => x (σ i.val)) ∈ Q U then (1 : ℝ) else 0 := by
  by_cases h : ∀ U : S, (fun i : U.val => x (σ i.val)) ∈ Q U
  · simp [h]
  · obtain ⟨U, hU⟩ := not_forall.mp h
    rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ U)
    simp only [testFactorOnTuple_apply, hU, ↓reduceIte]

/-- On the increasing enumeration, the product is the original domain indicator. -/
theorem prod_testFactor_eq (σ : Equiv.Perm (Fin r))
    (Q : TestSystem.Relations S (Fin n)) (e : RSubset r n) :
    (∏ U : S, testFactorOnTuple σ Q U (e.val.orderEmbOfFin e.property)) =
      if OrderedTuples.toTuple e σ ∈ TestSystem.domain S Q then (1 : ℝ) else 0 := by
  simpa only [TestSystem.mem_domain, OrderedTuples.toTuple_apply]
    using prod_testFactorOnTuple_eq σ Q (e.val.orderEmbOfFin e.property)

theorem prod_local_testFactor_eq (σ : Equiv.Perm (Fin r))
    (Q : TestSystem.Relations S (Fin n)) (e : RSubset r n) :
    (∏ U : S, testFactor σ Q U (fun i => e.val.orderEmbOfFin e.property i.val)) =
      if OrderedTuples.toTuple e σ ∈ TestSystem.domain S Q then (1 : ℝ) else 0 :=
  prod_testFactor_eq σ Q e

/-- The image of a restricted injective tuple is the mapped position set. -/
theorem restricted_image_eq_map {V : Type*} [DecidableEq V]
    (U : Finset (Fin r)) (x : Fin r ↪ V) :
    Finset.univ.image (fun i : U => x i.val) = U.map x := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.property, hi⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨⟨i, hi⟩, hx⟩

/-- The real test count as a sum of products of the permitted local factors. -/
theorem domain_card_eq_sum_prod (S : TestSystem r) (Q : TestSystem.Relations S (Fin n)) :
    ((TestSystem.domain S Q).card : ℝ) =
      ∑ σ : Equiv.Perm (Fin r), ∑ e : RSubset r n,
        ∏ U : S, testFactorOnTuple σ Q U (e.val.orderEmbOfFin e.property) := by
  simpa only [prod_testFactor_eq] using
    OrderedTuples.cast_card_eq_sum (TestSystem.domain S Q)

/-- The edge count has the same factor product, times the unordered edge indicator. -/
theorem edgeDomain_card_eq_sum_prod (H : UHypergraph r (Fin n))
    (S : TestSystem r) (Q : TestSystem.Relations S (Fin n)) :
    ((TestSystem.edgeDomain H S Q).card : ℝ) =
      ∑ σ : Equiv.Perm (Fin r), ∑ e : RSubset r n,
        (∏ U : S, testFactorOnTuple σ Q U (e.val.orderEmbOfFin e.property)) *
          if e.val ∈ H.edges then (1 : ℝ) else 0 := by
  rw [OrderedTuples.edgeDomain_card_eq_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro e _
  rw [prod_testFactor_eq]
  simp only [TestSystem.mem_domain]
  split_ifs <;> simp_all

end
end GeneralUniformTuran.FinitePalette.PermutedTests
