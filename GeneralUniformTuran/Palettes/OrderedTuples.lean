/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Foundations.TestSystem
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm

/-!
# Exact relative-order decomposition of injective tuples

Every injective tuple is uniquely the increasing enumeration of its image
composed with one permutation of the positions. The resulting equivalence
decomposes actual finite sums and test counts, including at rank zero and
when the ambient set is too small to contain a tuple.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette.OrderedTuples

open UniformTuran
open scoped BigOperators

noncomputable section

variable {r n : ℕ}

/-- Enumerate an unordered set in the relative order specified by `σ`.
The permutation sends original positions to positions in increasing order. -/
def toTuple (e : RSubset r n) (σ : Equiv.Perm (Fin r)) : Fin r ↪ Fin n :=
  σ.toEmbedding.trans (e.val.orderEmbOfFin e.property).toEmbedding

@[simp] theorem toTuple_apply (e : RSubset r n) (σ : Equiv.Perm (Fin r))
    (i : Fin r) : toTuple e σ i = e.val.orderEmbOfFin e.property (σ i) := rfl

@[simp] theorem tupleImage_toTuple (e : RSubset r n) (σ : Equiv.Perm (Fin r)) :
    tupleImage (toTuple e σ) = e.val := by
  simp only [tupleImage, toTuple, ← Finset.map_map, Finset.map_univ_equiv,
    Finset.map_orderEmbOfFin_univ]

/-- The unordered image, with its exact cardinality retained in the type. -/
def tupleSet (x : Fin r ↪ Fin n) : RSubset r n :=
  ⟨tupleImage x, tupleImage_card x⟩

@[simp] theorem tupleSet_val (x : Fin r ↪ Fin n) : (tupleSet x).val = tupleImage x := rfl

@[simp] theorem tupleSet_toTuple (e : RSubset r n) (σ : Equiv.Perm (Fin r)) :
    tupleSet (toTuple e σ) = e := Subtype.ext (tupleImage_toTuple e σ)

/-- An injective tuple is a bijection onto its actual image. -/
def imageEquiv (x : Fin r ↪ Fin n) : Fin r ≃ ↥(tupleImage x) :=
  Equiv.ofBijective
    (fun i => ⟨x i, mem_tupleImage.mpr ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => x.injective (congrArg Subtype.val h), by
      intro v
      obtain ⟨i, hi⟩ := mem_tupleImage.mp v.property
      exact ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem imageEquiv_apply (x : Fin r ↪ Fin n) (i : Fin r) :
    (imageEquiv x i).val = x i := rfl

/-- The rank in increasing order of every original tuple position. -/
def orderPermutation (x : Fin r ↪ Fin n) : Equiv.Perm (Fin r) :=
  (imageEquiv x).trans ((tupleImage x).orderIsoOfFin (tupleImage_card x)).symm.toEquiv

@[simp] theorem toTuple_tupleSet_orderPermutation (x : Fin r ↪ Fin n) :
    toTuple (tupleSet x) (orderPermutation x) = x := by
  apply Function.Embedding.ext
  intro i
  exact congrArg Subtype.val
    (((tupleImage x).orderIsoOfFin (tupleImage_card x)).apply_symm_apply (imageEquiv x i))

/-- Both the unordered image and the relative order are uniquely determined. -/
theorem toTuple_injective :
    Function.Injective (fun p : RSubset r n × Equiv.Perm (Fin r) => toTuple p.1 p.2) := by
  rintro ⟨e, σ⟩ ⟨f, τ⟩ h
  have hef : e = f := Subtype.ext (by simpa using congrArg tupleImage h)
  subst f
  have hστ : σ = τ := by
    apply Equiv.ext
    intro i
    apply (e.val.orderEmbOfFin e.property).injective
    exact congrArg (fun x : Fin r ↪ Fin n => x i) h
  exact Prod.ext rfl hστ

theorem toTuple_surjective :
    Function.Surjective (fun p : RSubset r n × Equiv.Perm (Fin r) => toTuple p.1 p.2) :=
  fun x => ⟨(tupleSet x, orderPermutation x), toTuple_tupleSet_orderPermutation x⟩

/-- Injective tuples are exactly unordered sets together with relative orders. -/
def tupleEquiv : (Fin r ↪ Fin n) ≃ (RSubset r n × Equiv.Perm (Fin r)) where
  toFun x := (tupleSet x, orderPermutation x)
  invFun p := toTuple p.1 p.2
  left_inv := toTuple_tupleSet_orderPermutation
  right_inv p := toTuple_injective (toTuple_tupleSet_orderPermutation (toTuple p.1 p.2))

@[simp] theorem tupleEquiv_apply (x : Fin r ↪ Fin n) :
    tupleEquiv x = (tupleSet x, orderPermutation x) := rfl

@[simp] theorem tupleEquiv_symm_apply (e : RSubset r n) (σ : Equiv.Perm (Fin r)) :
    tupleEquiv.symm (e, σ) = toTuple e σ := rfl

@[simp] theorem orderPermutation_toTuple (e : RSubset r n) (σ : Equiv.Perm (Fin r)) :
    orderPermutation (toTuple e σ) = σ :=
  congrArg Prod.snd (tupleEquiv.apply_symm_apply (e, σ))

theorem existsUnique_decomposition (x : Fin r ↪ Fin n) :
    ∃! p : RSubset r n × Equiv.Perm (Fin r), toTuple p.1 p.2 = x := by
  refine ⟨(tupleSet x, orderPermutation x), toTuple_tupleSet_orderPermutation x, ?_⟩
  intro p hp
  exact toTuple_injective (hp.trans (toTuple_tupleSet_orderPermutation x).symm)

/-- Exact sum decomposition, with the unordered set summed first. -/
theorem sum_embeddings_set_first {M : Type*} [AddCommMonoid M]
    (f : (Fin r ↪ Fin n) → M) :
    ∑ x, f x = ∑ e : RSubset r n, ∑ σ : Equiv.Perm (Fin r), f (toTuple e σ) := by
  calc
    _ = ∑ p : RSubset r n × Equiv.Perm (Fin r), f (toTuple p.1 p.2) :=
      Fintype.sum_equiv tupleEquiv _ _ (by intro x; simp)
    _ = _ := Fintype.sum_prod_type _

/-- Exact sum decomposition into relative-order classes. -/
theorem sum_embeddings {M : Type*} [AddCommMonoid M]
    (f : (Fin r ↪ Fin n) → M) :
    ∑ x, f x = ∑ σ : Equiv.Perm (Fin r), ∑ e : RSubset r n, f (toTuple e σ) := by
  rw [sum_embeddings_set_first, Finset.sum_comm]

/-- The same decomposition with a finite restriction on the original tuples. -/
theorem sum_mem_embeddings {M : Type*} [AddCommMonoid M]
    (s : Finset (Fin r ↪ Fin n)) (f : (Fin r ↪ Fin n) → M) :
    ∑ x ∈ s, f x = ∑ σ : Equiv.Perm (Fin r), ∑ e : RSubset r n,
      if toTuple e σ ∈ s then f (toTuple e σ) else 0 := by
  classical
  simpa using sum_embeddings (fun x => if x ∈ s then f x else 0)

theorem card_eq_sum (s : Finset (Fin r ↪ Fin n)) :
    s.card = ∑ σ : Equiv.Perm (Fin r), ∑ e : RSubset r n,
      if toTuple e σ ∈ s then (1 : ℕ) else 0 := by
  classical
  simpa using sum_embeddings (fun x => if x ∈ s then (1 : ℕ) else 0)

theorem cast_card_eq_sum (s : Finset (Fin r ↪ Fin n)) :
    (s.card : ℝ) = ∑ σ : Equiv.Perm (Fin r), ∑ e : RSubset r n,
      if toTuple e σ ∈ s then (1 : ℝ) else 0 := by
  classical
  simpa using sum_embeddings (fun x => if x ∈ s then (1 : ℝ) else 0)

/-- Actual test counts, split into exact relative-order classes. -/
theorem domain_card_eq_sum (S : TestSystem r) (Q : TestSystem.Relations S (Fin n)) :
    ((TestSystem.domain S Q).card : ℝ) =
      ∑ σ : Equiv.Perm (Fin r), ∑ e : RSubset r n,
        if ∀ U : S, (fun i : U.val => toTuple e σ i.val) ∈ Q U then (1 : ℝ) else 0 := by
  simpa only [TestSystem.mem_domain] using cast_card_eq_sum (TestSystem.domain S Q)

/-- Edge membership depends only on the unordered set in this decomposition. -/
theorem edgeDomain_card_eq_sum (H : UHypergraph r (Fin n))
    (S : TestSystem r) (Q : TestSystem.Relations S (Fin n)) :
    ((TestSystem.edgeDomain H S Q).card : ℝ) =
      ∑ σ : Equiv.Perm (Fin r), ∑ e : RSubset r n,
        if (∀ U : S, (fun i : U.val => toTuple e σ i.val) ∈ Q U) ∧ e.val ∈ H.edges
          then (1 : ℝ) else 0 := by
  simpa only [TestSystem.mem_edgeDomain, TestSystem.mem_domain, tupleImage_toTuple]
    using cast_card_eq_sum (TestSystem.edgeDomain H S Q)

end
end GeneralUniformTuran.FinitePalette.OrderedTuples
