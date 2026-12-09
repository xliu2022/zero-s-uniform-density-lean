/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.PositionAddresses
public import GeneralUniformTuran.RegularityCompletion

/-!
# Singleton and numerical face coordinates

For rank at least two, every nonempty proper coordinate is either a unique
singleton or a numerical address face. The same decomposition restricts to
the genuine head mask: its singleton coordinates are exactly the uncovered
positions, and its numerical coordinates are the complement of the input
downset.
-/

@[expose] public section

namespace GeneralUniformTuran.FaceCoordinateSplit

open Finset PositionAddresses RegularityCompletion
open scoped Classical

noncomputable section

variable {r : ℕ}

def singletonFace (hr : 2 ≤ r) (i : Fin r) : ProperCoordinate r :=
  ⟨{i}, (isProperFace_iff_nonempty_card_lt {i}).mpr
    ⟨Finset.singleton_nonempty i, by simpa using (show 1 < r by omega)⟩⟩

@[simp] theorem singletonFace_val (hr : 2 ≤ r) (i : Fin r) :
    (singletonFace hr i).val = {i} := rfl

@[simp] theorem singleton_mem_input (hr : 2 ≤ r) (S : TestFamily r) (i : Fin r) :
    singletonFace hr i ∈ faceInputMask S ↔ i ∈ coveredPositions S := by
  simp [mem_faceInputMask, singletonFace, Downset, mem_coveredPositions]

/-- The two sorts of coordinate are disjoint and exhaust the proper faces. -/
def sumFaceEquiv (hr : 2 ≤ r) : Fin r ⊕ NumericFace r ≃ ProperCoordinate r :=
  Equiv.ofBijective (Sum.elim (singletonFace hr) asProper) (by
    constructor
    · intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          have h' : ({i} : Finset (Fin r)) = {j} := congrArg Subtype.val h
          exact congrArg Sum.inl (Finset.singleton_injective h')
        | inr A =>
          have hc : 1 = A.val.card := by
            simpa [asProper] using congrArg (fun B : ProperCoordinate r => B.val.card) h
          have ha := A.property.2.1
          omega
      | inr A =>
        cases y with
        | inl i =>
          have hc : A.val.card = 1 := by
            simpa [asProper] using congrArg (fun B : ProperCoordinate r => B.val.card) h
          have ha := A.property.2.1
          omega
        | inr B =>
          have hv : A.val = B.val := congrArg (fun C : ProperCoordinate r => C.val) h
          exact congrArg Sum.inr (Subtype.ext hv)
    · intro A
      by_cases hc : A.val.card = 1
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
        exact ⟨Sum.inl i, Subtype.ext hi.symm⟩
      · have hpos := (isProperFace_iff_nonempty_card_lt A.val).mp A.property
        have hc2 : 2 ≤ A.val.card := by
          have := Finset.card_pos.mpr hpos.1
          omega
        exact ⟨Sum.inr (ofProper A hc2), rfl⟩)

@[simp] theorem sumFaceEquiv_inl (hr : 2 ≤ r) (i : Fin r) :
    sumFaceEquiv hr (Sum.inl i) = singletonFace hr i := rfl

@[simp] theorem sumFaceEquiv_inr (hr : 2 ≤ r) (A : NumericFace r) :
    sumFaceEquiv hr (Sum.inr A) = asProper A := rfl

/-- The same actual coordinate bijection on the unfrozen head variables. -/
def headSumEquiv (hr : 2 ≤ r) (S : TestFamily r) :
    {i : Fin r // i ∉ coveredPositions S} ⊕
      {A : NumericFace r // A ∉ inputNumericMask S} ≃
    {A : ProperCoordinate r // A ∉ faceInputMask S} :=
  Equiv.ofBijective
    (Sum.elim
      (fun i => ⟨singletonFace hr i.val, fun h =>
        i.property ((singleton_mem_input hr S i.val).mp h)⟩)
      (fun A => ⟨asProper A.val, fun h =>
        A.property ((mem_inputNumericMask S A.val).mpr h)⟩)) (by
    constructor
    · intro x y h
      have he : (Sum.map Subtype.val Subtype.val x : Fin r ⊕ NumericFace r) =
          Sum.map Subtype.val Subtype.val y := by
        apply (sumFaceEquiv hr).injective
        cases x <;> cases y <;> exact congrArg Subtype.val h
      cases x <;> cases y <;> simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
        Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl] at he ⊢
      · exact Subtype.ext he
      · exact Subtype.ext he
    · intro A
      obtain ⟨x, hx⟩ := (sumFaceEquiv hr).surjective A.val
      cases x with
      | inl i =>
        have hi : i ∉ coveredPositions S := by
          intro hi
          apply A.property
          rw [← hx]
          exact (singleton_mem_input hr S i).mpr hi
        exact ⟨Sum.inl ⟨i, hi⟩, Subtype.ext hx⟩
      | inr B =>
        have hB : B ∉ inputNumericMask S := by
          intro hB
          apply A.property
          rw [← hx]
          exact (mem_inputNumericMask S B).mp hB
        exact ⟨Sum.inr ⟨B, hB⟩, Subtype.ext hx⟩)

@[simp] theorem headSumEquiv_inl_val (hr : 2 ≤ r) (S : TestFamily r)
    (i : {i : Fin r // i ∉ coveredPositions S}) :
    (headSumEquiv hr S (Sum.inl i)).val = singletonFace hr i.val := rfl

@[simp] theorem headSumEquiv_inr_val (hr : 2 ≤ r) (S : TestFamily r)
    (A : {A : NumericFace r // A ∉ inputNumericMask S}) :
    (headSumEquiv hr S (Sum.inr A)).val = asProper A.val := rfl

end

end GeneralUniformTuran.FaceCoordinateSplit
