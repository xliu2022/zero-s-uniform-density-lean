/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.FaceCoordinateSplit

/-!
# The actual global face coordinates

The ambient vertex count is independent of the hypergraph rank. In
particular, when there are fewer than `r` ambient vertices, the whole
ambient set can still be an actual face. Splitting singletons from native
numerical address coordinates therefore uses the cardinality bound `|A|<r`,
not properness relative to the ambient vertex set.
-/

@[expose] public section

namespace GeneralUniformTuran.FaceCoordinateSplit

open Finset UniformTuran.Regularity
open scoped Classical

noncomputable section

variable {r n : ℕ}

abbrev ActualNumericFace (r n : ℕ) :=
  AddressFace (Finset.univ : Finset (Fin n)) (r - 1)

def actualSingletonFace (hr : 2 ≤ r) (i : Fin n) : ActualFace r n :=
  ⟨{i}, Finset.singleton_nonempty i, by simpa using (show 1 < r by omega)⟩

@[simp] theorem actualSingletonFace_val (hr : 2 ≤ r) (i : Fin n) :
    (actualSingletonFace hr i).val = {i} := rfl

def actualAsFace (A : ActualNumericFace r n) : ActualFace r n :=
  ⟨A.val, Finset.card_pos.mp (by have := A.property.2.1; omega), by
    have := A.property.2
    omega⟩

def actualOfFace (A : ActualFace r n) (hA : 2 ≤ A.val.card) : ActualNumericFace r n :=
  ⟨A.val, Finset.subset_univ _, hA, by have := A.property.2; omega⟩

@[simp] theorem actualOfFace_asFace (A : ActualNumericFace r n) :
    actualOfFace (actualAsFace A) A.property.2.1 = A := rfl

@[simp] theorem actualAsFace_ofFace (A : ActualFace r n) (hA : 2 ≤ A.val.card) :
    actualAsFace (actualOfFace A hA) = A := rfl

/-- The global coordinate splitting is valid for every ambient size. -/
def actualSumFaceEquiv (hr : 2 ≤ r) :
    Fin n ⊕ ActualNumericFace r n ≃ ActualFace r n :=
  Equiv.ofBijective (Sum.elim (actualSingletonFace hr) actualAsFace) (by
    constructor
    · intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          have h' : ({i} : Finset (Fin n)) = {j} := congrArg Subtype.val h
          exact congrArg Sum.inl (Finset.singleton_injective h')
        | inr A =>
          have hc : 1 = A.val.card := by
            simpa [actualAsFace] using congrArg (fun B : ActualFace r n => B.val.card) h
          have ha := A.property.2.1
          omega
      | inr A =>
        cases y with
        | inl i =>
          have hc : A.val.card = 1 := by
            simpa [actualAsFace] using congrArg (fun B : ActualFace r n => B.val.card) h
          have ha := A.property.2.1
          omega
        | inr B =>
          have hv : A.val = B.val := congrArg (fun C : ActualFace r n => C.val) h
          exact congrArg Sum.inr (Subtype.ext hv)
    · intro A
      by_cases hc : A.val.card = 1
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
        exact ⟨Sum.inl i, Subtype.ext hi.symm⟩
      · have hc2 : 2 ≤ A.val.card := by
          have := Finset.card_pos.mpr A.property.1
          omega
        exact ⟨Sum.inr (actualOfFace A hc2), rfl⟩)

@[simp] theorem actualSumFaceEquiv_inl (hr : 2 ≤ r) (i : Fin n) :
    actualSumFaceEquiv hr (Sum.inl i) = actualSingletonFace hr i := rfl

@[simp] theorem actualSumFaceEquiv_inr (hr : 2 ≤ r) (A : ActualNumericFace r n) :
    actualSumFaceEquiv hr (Sum.inr A) = actualAsFace A := rfl

end

end GeneralUniformTuran.FaceCoordinateSplit
