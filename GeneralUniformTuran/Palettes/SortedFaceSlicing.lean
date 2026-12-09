/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.RandomDiscrepancy

/-!
# Slicing increasing edges along an actual position-face

This module turns simultaneous face discrepancy into a replacement estimate
on increasing ambient edges. The complementary positions are fixed, and the
variable face is enumerated increasingly. All remaining ordering conditions
are constant or depend on one variable position; no internal pairwise order
constraint is incorrectly treated as a proper-face factor.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette.FaceDiscrepancy

open UniformTuran
open scoped BigOperators

noncomputable section

variable {r q k n : ℕ}

/-- An unordered edge and its unique increasing tuple contain the same data. -/
def increasingEquiv (r n : ℕ) : RSubset r n ≃ {x : Fin r → Fin n // StrictMono x} where
  toFun e := ⟨e.val.orderEmbOfFin e.property, (e.val.orderEmbOfFin e.property).strictMono⟩
  invFun x := ⟨Finset.univ.image x.val, by
    rw [Finset.card_image_of_injective _ x.property.injective, Finset.card_univ, Fintype.card_fin]⟩
  left_inv e := by
    apply Subtype.ext
    exact Finset.image_orderEmbOfFin_univ e.val e.property
  right_inv x := by
    apply Subtype.ext
    symm
    apply Finset.orderEmbOfFin_unique
    · intro i
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · exact x.property

theorem sum_increasing (F : (Fin r → Fin n) → ℝ) :
    (∑ e : RSubset r n, F (e.val.orderEmbOfFin e.property)) =
      ∑ x : Fin r → Fin n, if StrictMono x then F x else 0 := by
  classical
  calc
    _ = ∑ x : {x : Fin r → Fin n // StrictMono x}, F x.val :=
      Fintype.sum_equiv (increasingEquiv r n) _ _ (by intro e; rfl)
    _ = _ := by
      rw [← Finset.sum_subtype (Finset.univ.filter StrictMono) (by simp) F]
      exact Finset.sum_filter _ _

/-- The actual complementary positions of a face. -/
abbrev Outside (A : Face q (Fin r)) := {i : Fin r // i ∉ A.val}

/-- Join an increasing-coordinate parametrization on `A` to fixed outside
values. Monotonicity is a separate, explicit condition. -/
def joinFace (A : Face q (Fin r)) (y : Outside A → Fin n)
    (x : Fin q → Fin n) (i : Fin r) : Fin n :=
  if hi : i ∈ A.val then x ((A.val.orderIsoOfFin A.property).symm ⟨i, hi⟩)
    else y ⟨i, hi⟩

@[simp] theorem joinFace_inside (A : Face q (Fin r)) (y : Outside A → Fin n)
    (x : Fin q → Fin n) (i : Fin q) :
    joinFace A y x (A.val.orderEmbOfFin A.property i) = x i := by
  simp only [joinFace, Finset.orderEmbOfFin_mem, ↓reduceDIte]
  change x ((A.val.orderIsoOfFin A.property).symm
    ((A.val.orderIsoOfFin A.property) i)) = x i
  rw [OrderIso.symm_apply_apply]

@[simp] theorem joinFace_outside (A : Face q (Fin r)) (y : Outside A → Fin n)
    (x : Fin q → Fin n) (i : Outside A) : joinFace A y x i.val = y i := by
  simp only [joinFace, i.property, ↓reduceDIte]

@[simp] theorem joinFace_restrictions (A : Face q (Fin r)) (x : Fin r → Fin n) :
    joinFace A (fun i => x i.val) (fun i => x (A.val.orderEmbOfFin A.property i)) = x := by
  funext i
  by_cases hi : i ∈ A.val
  · simp only [joinFace, hi, ↓reduceDIte]
    change x (((A.val.orderIsoOfFin A.property)
      ((A.val.orderIsoOfFin A.property).symm ⟨i, hi⟩)).val) = x i
    rw [OrderIso.apply_symm_apply]
  · simp [joinFace, hi]

/-- Exact coordinate splitting, with the outside tuple listed first. -/
def faceSplitEquiv (A : Face q (Fin r)) :
    (Fin r → Fin n) ≃ (Outside A → Fin n) × (Fin q → Fin n) where
  toFun x := (fun i => x i.val, fun i => x (A.val.orderEmbOfFin A.property i))
  invFun p := joinFace A p.1 p.2
  left_inv := joinFace_restrictions A
  right_inv p := by
    apply Prod.ext
    · funext i
      exact joinFace_outside A p.1 p.2 i
    · funext i
      exact joinFace_inside A p.1 p.2 i

theorem sum_joinFace (A : Face q (Fin r)) (F : (Fin r → Fin n) → ℝ) :
    (∑ x : Fin r → Fin n, F x) =
      ∑ y : Outside A → Fin n, ∑ x : Fin q → Fin n, F (joinFace A y x) := by
  calc
    _ = ∑ p : (Outside A → Fin n) × (Fin q → Fin n), F (joinFace A p.1 p.2) :=
      Fintype.sum_equiv (faceSplitEquiv A) _ _ (by intro x; simp [faceSplitEquiv])
    _ = _ := Fintype.sum_prod_type _

theorem strictMono_inside_of_joinFace (A : Face q (Fin r))
    (y : Outside A → Fin n) (x : Fin q → Fin n) (h : StrictMono (joinFace A y x)) :
    StrictMono x := by
  intro i j hij
  simpa using h ((A.val.orderEmbOfFin A.property).strictMono hij)

/-- Finite Fubini for actual sorted edges. The inner domain consists of
actual sorted `q`-faces, with the exact validity condition on the merged edge. -/
theorem sum_sorted_slices (A : Face q (Fin r)) (F : (Fin r → Fin n) → ℝ) :
    (∑ e : RSubset r n, F (e.val.orderEmbOfFin e.property)) =
      ∑ y : Outside A → Fin n, ∑ s : RSubset q n,
        if StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) then
          F (joinFace A y (s.val.orderEmbOfFin s.property)) else 0 := by
  classical
  rw [sum_increasing, sum_joinFace A]
  apply Finset.sum_congr rfl
  intro y _
  rw [sum_increasing (fun x => if StrictMono (joinFace A y x) then F (joinFace A y x) else 0)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : StrictMono x
  · simp [hx]
  · have hjoin : ¬ StrictMono (joinFace A y x) :=
      fun h => hx (strictMono_inside_of_joinFace A y x h)
    simp [hx, hjoin]

theorem card_outside (A : Face q (Fin r)) : Fintype.card (Outside A) = r - q := by
  rw [Fintype.card_subtype_compl]
  simp [A.property]

@[simp] theorem insidePosition_index (A : Face q (Fin r)) (i : A.val) :
    A.val.orderEmbOfFin A.property ((A.val.orderIsoOfFin A.property).symm i) = i.val :=
  congrArg Subtype.val ((A.val.orderIsoOfFin A.property).apply_symm_apply i)

theorem exists_inside_index (A : Face q (Fin r)) {i : Fin r} (hi : i ∈ A.val) :
    ∃ j, A.val.orderEmbOfFin A.property j = i :=
  ⟨(A.val.orderIsoOfFin A.property).symm ⟨i, hi⟩, insidePosition_index A ⟨i, hi⟩⟩

/-- A global tuple factor is determined by its coordinates in `U`. -/
def DependsOnScope (U : Finset (Fin r)) (f : (Fin r → Fin n) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ U, x i = y i) → f x = f y

theorem joinFace_agree_of_ne (A : Face q (Fin r)) (y : Outside A → Fin n)
    (x x' : Fin q → Fin n) (i : Fin q)
    (h : ∀ j, j ≠ i → x j = x' j) {a : Fin r}
    (ha : a ≠ A.val.orderEmbOfFin A.property i) :
    joinFace A y x a = joinFace A y x' a := by
  by_cases haA : a ∈ A.val
  · simp only [joinFace, haA, ↓reduceDIte]
    apply h
    intro heq
    apply ha
    calc
      a = A.val.orderEmbOfFin A.property
        ((A.val.orderIsoOfFin A.property).symm ⟨a, haA⟩) :=
          (insidePosition_index A ⟨a, haA⟩).symm
      _ = _ := congrArg (A.val.orderEmbOfFin A.property) heq
  · simp [joinFace, haA]

theorem exists_omitted_position (A : Face q (Fin r)) (U : Finset (Fin r))
    (hU : ¬ A.val ⊆ U) : ∃ i, A.val.orderEmbOfFin A.property i ∉ U := by
  obtain ⟨a, ha, hna⟩ := Finset.not_subset.mp hU
  obtain ⟨i, rfl⟩ := exists_inside_index A ha
  exact ⟨i, hna⟩

theorem DependsOnScope.ignoresPosition {U : Finset (Fin r)}
    {f : (Fin r → Fin n) → ℝ} (h : DependsOnScope U f)
    (A : Face (k + 1) (Fin r)) (y : Outside A → Fin n)
    (i : Fin (k + 1)) (hi : A.val.orderEmbOfFin A.property i ∉ U) :
    IgnoresPosition i (fun x => f (joinFace A y x)) := by
  intro x x' hxx'
  apply h
  intro a ha
  apply joinFace_agree_of_ne A y x x' i hxx'
  intro heq
  exact hi (heq ▸ ha)

/-- The two possible comparisons between one inside vertex and fixed
outside vertices. This condition depends on just one variable value. -/
def CrossCompatible (A : Face q (Fin r)) (y : Outside A → Fin n)
    (i : Fin q) (v : Fin n) : Prop :=
  ∀ j : Outside A,
    (A.val.orderEmbOfFin A.property i < j.val → v < y j) ∧
    (j.val < A.val.orderEmbOfFin A.property i → y j < v)

theorem strictMono_joinFace_iff (A : Face q (Fin r)) (y : Outside A → Fin n)
    (x : Fin q → Fin n) (hx : StrictMono x) :
    StrictMono (joinFace A y x) ↔ StrictMono y ∧ ∀ i, CrossCompatible A y i (x i) := by
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa only [joinFace_outside] using h hij
    · intro i j
      constructor
      · intro hij
        simpa only [joinFace_inside, joinFace_outside] using h hij
      · intro hji
        simpa only [joinFace_inside, joinFace_outside] using h hji
  · rintro ⟨hy, hcross⟩ i j hij
    by_cases hi : i ∈ A.val
    · obtain ⟨a, rfl⟩ := exists_inside_index A hi
      by_cases hj : j ∈ A.val
      · obtain ⟨b, rfl⟩ := exists_inside_index A hj
        simpa only [joinFace_inside] using hx ((A.val.orderEmbOfFin A.property).lt_iff_lt.mp hij)
      · rw [joinFace_inside]
        simpa only [joinFace, hj, ↓reduceDIte] using
          (hcross a ⟨j, hj⟩).1 hij
    · by_cases hj : j ∈ A.val
      · obtain ⟨b, rfl⟩ := exists_inside_index A hj
        rw [joinFace_inside]
        simpa only [joinFace, hi, ↓reduceDIte] using
          (hcross b ⟨i, hi⟩).2 hij
      · simpa only [joinFace, hi, hj, ↓reduceDIte] using hy (show (⟨i, hi⟩ : Outside A) < ⟨j, hj⟩ from hij)

/-- The bounded one-coordinate factor encoding all inside/outside order
comparisons at position `i`. -/
def intervalFactor (A : Face q (Fin r)) (y : Outside A → Fin n)
    (i : Fin q) (x : Fin q → Fin n) : ℝ := by
  classical
  exact if CrossCompatible A y i (x i) then 1 else 0

theorem intervalFactor_mem_Icc (A : Face q (Fin r)) (y : Outside A → Fin n)
    (i : Fin q) (x : Fin q → Fin n) : intervalFactor A y i x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold intervalFactor
  split_ifs <;> constructor <;> norm_num

theorem intervalFactor_ignoresPosition (A : Face (k + 1) (Fin r))
    (y : Outside A → Fin n) (i j : Fin (k + 1)) (hij : i ≠ j) :
    IgnoresPosition j (intervalFactor A y i) := by
  intro x x' h
  unfold intervalFactor
  rw [h i hij]

theorem strictMono_indicator_eq (A : Face q (Fin r)) (y : Outside A → Fin n)
    (x : Fin q → Fin n) (hx : StrictMono x) :
    (if StrictMono (joinFace A y x) then (1 : ℝ) else 0) =
      (if StrictMono y then (1 : ℝ) else 0) * ∏ i, intervalFactor A y i x := by
  classical
  by_cases hj : StrictMono (joinFace A y x)
  · obtain ⟨hy, hcross⟩ := (strictMono_joinFace_iff A y x hx).mp hj
    rw [ite_eq_left hj, ite_eq_left hy, one_mul]
    symm
    apply Finset.prod_eq_one
    intro i _
    exact ite_eq_left (hcross i)
  · rw [ite_eq_right hj]
    by_cases hy : StrictMono y
    · rw [ite_eq_left hy, one_mul]
      have hnot : ¬ ∀ i, CrossCompatible A y i (x i) :=
        fun hcross => hj ((strictMono_joinFace_iff A y x hx).mpr ⟨hy, hcross⟩)
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    · rw [ite_eq_right hy, zero_mul]

theorem image_joinFace (A : Face q (Fin r)) (y : Outside A → Fin n)
    (x : Fin q → Fin n) : A.val.image (joinFace A y x) = Finset.univ.image x := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, hav⟩
    obtain ⟨i, rfl⟩ := exists_inside_index A ha
    exact ⟨i, by simpa only [joinFace_inside] using hav⟩
  · rintro ⟨i, hiv⟩
    exact ⟨A.val.orderEmbOfFin A.property i, A.val.orderEmbOfFin_mem A.property i,
      (joinFace_inside A y x i).trans hiv⟩

@[simp] theorem image_joinFace_sorted (A : Face q (Fin r)) (y : Outside A → Fin n)
    (s : RSubset q n) :
    A.val.image (joinFace A y (s.val.orderEmbOfFin s.property)) = s.val := by
  rw [image_joinFace, Finset.image_orderEmbOfFin_univ]

theorem edgeFaces_eq_image (A : Face q (Fin r)) (e : RSubset r n) :
    RandomModel.edgeFaces e.val e.property A = A.val.image (e.val.orderEmbOfFin e.property) := by
  change A.val.map (e.val.orderEmbOfFin e.property).toEmbedding = _
  exact Finset.map_eq_image _ _

variable {C J : Type*} [DecidableEq C] [Fintype J]

theorem sum_sorted_slices_centered (A : Face q (Fin r)) (w : C → ℝ)
    (color : Finset (Fin n) → C) (c : C) (F : (Fin r → Fin n) → ℝ) :
    (∑ e : RSubset r n,
      ((if color (RandomModel.edgeFaces e.val e.property A) = c then (1 : ℝ) else 0) - w c) *
        F (e.val.orderEmbOfFin e.property)) =
      ∑ y : Outside A → Fin n, ∑ s : RSubset q n,
        if StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) then
          ((if color s.val = c then (1 : ℝ) else 0) - w c) *
            F (joinFace A y (s.val.orderEmbOfFin s.property)) else 0 := by
  simpa only [edgeFaces_eq_image, image_joinFace_sorted] using
    sum_sorted_slices A (fun x => ((if color (A.val.image x) = c then (1 : ℝ) else 0) - w c) * F x)

/-- A fixed-outside sorted slice obeys the original discrepancy bound.
The supplied scope conditions are converted to actual proper dependencies,
and the remaining order conditions are included as one-coordinate factors. -/
theorem WeightedDiscrepancy.sorted_slice_sum_mul_prod_le
    {w : C → ℝ} {color : Finset (Fin n) → C} {ζ : ℝ}
    (h : WeightedDiscrepancy w color k ζ) (A : Face (k + 1) (Fin r))
    (hk : 1 ≤ k) (hn : 0 < n) (hζ : 0 ≤ ζ) (c : C)
    (U : J → Finset (Fin r)) (f : J → (Fin r → Fin n) → ℝ)
    (hf : ∀ j x, f j x ∈ Set.Icc (0 : ℝ) 1)
    (hdep : ∀ j, DependsOnScope (U j) (f j)) (hU : ∀ j, ¬ A.val ⊆ U j)
    (y : Outside A → Fin n) :
    |∑ s : RSubset (k + 1) n,
      if StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) then
        ((if color s.val = c then (1 : ℝ) else 0) - w c) *
          ∏ j, f j (joinFace A y (s.val.orderEmbOfFin s.property)) else 0| ≤
      ζ * (n : ℝ) ^ (k + 1) := by
  classical
  by_cases hy : StrictMono y
  · choose omitted hOm using fun j => exists_omitted_position A (U j) (hU j)
    have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    choose other hother using fun i : Fin (k + 1) => exists_ne i
    let omission : J ⊕ Fin (k + 1) → Fin (k + 1) := Sum.elim omitted other
    let factors : J ⊕ Fin (k + 1) → (Fin (k + 1) → Fin n) → ℝ :=
      Sum.elim (fun j x => f j (joinFace A y x)) (intervalFactor A y)
    have hfac : ∀ j x, factors j x ∈ Set.Icc (0 : ℝ) 1 := by
      intro j x
      cases j with
      | inl j => exact hf j _
      | inr i => exact intervalFactor_mem_Icc A y i x
    have hignore : ∀ j, IgnoresPosition (omission j) (factors j) := by
      intro j
      cases j with
      | inl j => exact (hdep j).ignoresPosition A y (omitted j) (hOm j)
      | inr i => exact intervalFactor_ignoresPosition A y i (other i) (hother i).symm
    have hbound := h.sum_mul_prod_le c ⟨0, hn⟩ omission factors hfac hignore
    have heq (s : RSubset (k + 1) n) :
        (if StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) then
          ((if color s.val = c then (1 : ℝ) else 0) - w c) *
            ∏ j, f j (joinFace A y (s.val.orderEmbOfFin s.property)) else 0) =
        ((if color s.val = c then (1 : ℝ) else 0) - w c) *
          ∏ j, factors j (s.val.orderEmbOfFin s.property) := by
      rw [Fintype.prod_sum_type]
      simp only [factors, Sum.elim_inl, Sum.elim_inr]
      have hm := strictMono_indicator_eq A y (s.val.orderEmbOfFin s.property)
        (s.val.orderEmbOfFin s.property).strictMono
      rw [ite_eq_left hy, one_mul] at hm
      rw [← hm]
      split_ifs <;> simp
    simpa only [heq] using hbound
  · have hfalse (s : RSubset (k + 1) n) :
        ¬ StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) := by
      intro hs
      exact hy ((strictMono_joinFace_iff A y _
        (s.val.orderEmbOfFin s.property).strictMono).mp hs).1
    simp only [hfalse, ↓reduceIte, Finset.sum_const_zero, abs_zero]
    exact mul_nonneg hζ (by positivity)

/-- Single-coordinate replacement on actual increasing ambient edges, with
the manuscript's `ζ n^r` error and no unproved slice-representability input. -/
theorem WeightedDiscrepancy.sortedFace_sum_mul_prod_le
    {w : C → ℝ} {color : Finset (Fin n) → C} {ζ : ℝ}
    (h : WeightedDiscrepancy w color k ζ) (A : Face (k + 1) (Fin r))
    (hk : 1 ≤ k) (hn : 0 < n) (hζ : 0 ≤ ζ) (c : C)
    (U : J → Finset (Fin r)) (f : J → (Fin r → Fin n) → ℝ)
    (hf : ∀ j x, f j x ∈ Set.Icc (0 : ℝ) 1)
    (hdep : ∀ j, DependsOnScope (U j) (f j)) (hU : ∀ j, ¬ A.val ⊆ U j) :
    |∑ e : RSubset r n,
      ((if color (RandomModel.edgeFaces e.val e.property A) = c then (1 : ℝ) else 0) - w c) *
        ∏ j, f j (e.val.orderEmbOfFin e.property)| ≤ ζ * (n : ℝ) ^ r := by
  rw [sum_sorted_slices_centered A w color c (fun x => ∏ j, f j x)]
  calc
    _ ≤ ∑ y : Outside A → Fin n,
        |∑ s : RSubset (k + 1) n,
          if StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) then
            ((if color s.val = c then (1 : ℝ) else 0) - w c) *
              ∏ j, f j (joinFace A y (s.val.orderEmbOfFin s.property)) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Outside A → Fin n, ζ * (n : ℝ) ^ (k + 1) :=
      Finset.sum_le_sum fun y _ => h.sorted_slice_sum_mul_prod_le A hk hn hζ c U f hf hdep hU y
    _ = ζ * (n : ℝ) ^ r := by
      have hqr : k + 1 ≤ r := by simpa [A.property] using Finset.card_le_univ A.val
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin, card_outside, Nat.cast_pow]
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hqr]

/-- Local-scope form of the replacement estimate, directly accepting a
bounded function on each scope's assignment space. -/
theorem WeightedDiscrepancy.sortedFace_sum_mul_prod_le_of_local
    {w : C → ℝ} {color : Finset (Fin n) → C} {ζ : ℝ}
    (h : WeightedDiscrepancy w color k ζ) (A : Face (k + 1) (Fin r))
    (hk : 1 ≤ k) (hn : 0 < n) (hζ : 0 ≤ ζ) (c : C)
    (U : J → Finset (Fin r)) (f : ∀ j, (U j → Fin n) → ℝ)
    (hf : ∀ j x, f j x ∈ Set.Icc (0 : ℝ) 1) (hU : ∀ j, ¬ A.val ⊆ U j) :
    |∑ e : RSubset r n,
      ((if color (RandomModel.edgeFaces e.val e.property A) = c then (1 : ℝ) else 0) - w c) *
        ∏ j, f j (fun i => e.val.orderEmbOfFin e.property i.val)| ≤ ζ * (n : ℝ) ^ r := by
  apply h.sortedFace_sum_mul_prod_le A hk hn hζ c U
    (fun j x => f j (fun i => x i.val)) (fun j x => hf j _) ?_ hU
  intro j x x' hxx'
  apply congrArg (f j)
  funext i
  exact hxx' i.val i.property

end
end GeneralUniformTuran.FinitePalette.FaceDiscrepancy
