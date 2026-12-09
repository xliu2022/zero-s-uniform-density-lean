/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.ScopedPatterns
public import GeneralUniformTuran.Palettes.SortedFaceSlicing
public import GeneralUniformTuran.Palettes.ConditionalCompletion

/-!
# Actual slice geometry for conditional palette replacement

After the vertices outside one position-face have been fixed, the target
face ranges over faces disjoint from these vertices. Every other position
face meets the fixed outside vertices, so its color belongs to the frozen
environment. The original test relations and the validity of the increasing
merge are represented by one ordinary omission test, independently of the
number of colors and palette patterns.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette.ConditionalSliceGeometry

open UniformTuran FaceDiscrepancy ScopedPatterns PermutedTests
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

local instance faceFintype (q r : ℕ) : Fintype (Face q (Fin r)) :=
  Subtype.fintype (fun A : Finset (Fin r) => A.card = q)

local instance faceDecidableEq (q r : ℕ) : DecidableEq (Face q (Fin r)) :=
  fun a b => Classical.propDecidable (a = b)

variable {r q k n : ℕ} {C : Type*}

/-- The actual fixed outside vertices, with repetitions discarded. -/
def outsideVertices (A : Face q (Fin r)) (y : Outside A → Fin n) : Finset (Fin n) :=
  Finset.univ.image y

/-- The independent coordinates left after all outside-intersecting faces
have been exposed. All other subsets are part of the environment as well. -/
def activeFaces (A : Face q (Fin r)) (y : Outside A → Fin n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun s => s.card = q ∧ Disjoint s (outsideVertices A y)

@[simp] theorem mem_activeFaces (A : Face q (Fin r)) (y : Outside A → Fin n)
    (s : Finset (Fin n)) :
    s ∈ activeFaces A y ↔ s.card = q ∧ Disjoint s (outsideVertices A y) := by
  simp only [activeFaces, Finset.mem_filter, Finset.mem_univ, true_and]

theorem activeFaces_uniform (A : Face q (Fin r)) (y : Outside A → Fin n)
    {s : Finset (Fin n)} (hs : s ∈ activeFaces A y) : s.card = q :=
  ((mem_activeFaces A y s).mp hs).1

/-- A valid increasing merge never reuses an outside vertex in the target
face, so its target coordinate is independent of the exposed environment. -/
theorem mem_activeFaces_of_strictMono (A : Face q (Fin r))
    (y : Outside A → Fin n) (s : RSubset q n)
    (hs : StrictMono (joinFace A y (s.val.orderEmbOfFin s.property))) :
    s.val ∈ activeFaces A y := by
  refine (mem_activeFaces A y s.val).mpr ⟨s.property, ?_⟩
  apply Finset.disjoint_left.mpr
  intro v hv hvy
  rw [← image_joinFace_sorted A y s] at hv
  obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp hv
  obtain ⟨j, _, hjv⟩ := Finset.mem_image.mp hvy
  have hij : i = j.val := hs.injective (by
    rw [joinFace_outside]
    exact hiv.trans hjv.symm)
  exact j.property (hij ▸ hi)

/-- Every other face has a position outside the target face. Its physical
image therefore lies in the exposed environment, even for an invalid merge. -/
theorem image_otherFace_not_mem_activeFaces (A B : Face q (Fin r))
    (hBA : B ≠ A) (y : Outside A → Fin n) (x : Fin q → Fin n) :
    B.val.image (joinFace A y x) ∉ activeFaces A y := by
  obtain ⟨i, hiB, hiA⟩ := Finset.not_subset.mp (face_not_subset_of_ne hBA)
  intro hactive
  have hd := ((mem_activeFaces A y _).mp hactive).2
  have hB : y ⟨i, hiA⟩ ∈ B.val.image (joinFace A y x) := by
    refine Finset.mem_image.mpr ⟨i, hiB, ?_⟩
    exact joinFace_outside A y x ⟨i, hiA⟩
  have hy : y ⟨i, hiA⟩ ∈ outsideVertices A y :=
    Finset.mem_image.mpr ⟨⟨i, hiA⟩, Finset.mem_univ _, rfl⟩
  exact (Finset.disjoint_left.mp hd) hB hy

/-- Extend the exposed environment by an arbitrary fallback on active faces.
The fallback disappears once the target coordinate has been overwritten. -/
def environmentColor (fallback : C) (A : Face q (Fin r)) (y : Outside A → Fin n)
    (env : {s : Finset (Fin n) // s ∉ activeFaces A y} → C)
    (s : Finset (Fin n)) : C :=
  if hs : s ∉ activeFaces A y then env ⟨s, hs⟩ else fallback

theorem environmentColor_of_not_mem (fallback : C) (A : Face q (Fin r))
    (y : Outside A → Fin n)
    (env : {s : Finset (Fin n) // s ∉ activeFaces A y} → C)
    (s : Finset (Fin n)) (hs : s ∉ activeFaces A y) :
    environmentColor fallback A y env s = env ⟨s, hs⟩ := by
  simp [environmentColor, hs]

/-- All non-target coordinates are read exactly from the environment.
No validity hypothesis is required for this literal image identity. -/
theorem faceColors_environment_eq (fallback : C) (color : Finset (Fin n) → C)
    (A B : Face q (Fin r)) (hBA : B ≠ A)
    (y : Outside A → Fin n) (x : Fin q → Fin n) :
    faceColors (environmentColor fallback A y (fun s => color s.val))
      (joinFace A y x) B = faceColors color (joinFace A y x) B := by
  unfold faceColors
  exact environmentColor_of_not_mem fallback A y _ _
    (image_otherFace_not_mem_activeFaces A B hBA y x)

/-- Overwriting the active coordinate restores the entire original color
vector from the frozen environment, for every candidate target color. -/
theorem update_faceColors_environment_eq (fallback c : C)
    (color : Finset (Fin n) → C) (A : Face q (Fin r))
    (y : Outside A → Fin n) (x : Fin q → Fin n) :
    Function.update
      (faceColors (environmentColor fallback A y (fun s => color s.val))
        (joinFace A y x)) A c =
      Function.update (faceColors color (joinFace A y x)) A c := by
  classical
  funext B
  by_cases hBA : B = A
  · subst B
    simp
  · simp only [Function.update_of_ne hBA]
    exact faceColors_environment_eq fallback color A B hBA y x

private theorem prod_zero_one_eq {J : Type*} [Fintype J] (f : J → ℝ)
    (hf : ∀ j, f j = 0 ∨ f j = 1) :
    (∏ j, f j) = if ∀ j, f j = 1 then 1 else 0 := by
  classical
  by_cases h : ∀ j, f j = 1
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((hf j).resolve_right hj)

/-- Boolean factors with arbitrary proper scopes can be grouped into the
fixed finite family of omission relations. -/
theorem exists_omissionTests_of_zero_one_factors {J : Type*} [Fintype J]
    (v : Fin n) (omission : J → Fin (k + 1))
    (f : J → (Fin (k + 1) → Fin n) → ℝ)
    (hf : ∀ j x, f j x = 0 ∨ f j x = 1)
    (hdep : ∀ j, IgnoresPosition (omission j) (f j)) :
    ∃ R : OmissionTests k n, ∀ s : RSubset (k + 1) n,
      (∏ i : Fin (k + 1), if faceRestriction s i ∈ R i then (1 : ℝ) else 0) =
        ∏ j, f j (s.val.orderEmbOfFin s.property) := by
  classical
  let R : OmissionTests k n := fun i => Finset.univ.filter fun x =>
    ∀ j, omission j = i → f j (Fin.insertNth i v x) = 1
  refine ⟨R, ?_⟩
  intro s
  have hiff : (∀ i, faceRestriction s i ∈ R i) ↔
      ∀ j, f j (s.val.orderEmbOfFin s.property) = 1 := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j
      have hj := h (omission j) j rfl
      exact ((hdep j).insertNth_eq v (s.val.orderEmbOfFin s.property)).symm.trans hj
    · intro h i j hj
      have hd : IgnoresPosition i (f j) := hj ▸ hdep j
      exact (hd.insertNth_eq v (s.val.orderEmbOfFin s.property)).trans (h j)
  rw [prod_zero_one_eq (fun j => f j (s.val.orderEmbOfFin s.property))
    (fun j => hf j _)]
  simp only [Finset.prod_boole, Finset.mem_univ, forall_const, hiff]

/-- The original test product, restricted to valid increasing merges. -/
def sliceTestWeight (A : Face q (Fin r)) (y : Outside A → Fin n)
    (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n)) (s : RSubset q n) : ℝ :=
  if StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) then
    ∏ U : S, testFactorOnTuple σ Q U (joinFace A y (s.val.orderEmbOfFin s.property))
  else 0

theorem sliceTestWeight_zero_or_one (A : Face q (Fin r))
    (y : Outside A → Fin n) (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n)) (s : RSubset q n) :
    sliceTestWeight A y σ Q s = 0 ∨ sliceTestWeight A y σ Q s = 1 := by
  unfold sliceTestWeight
  rw [prod_testFactorOnTuple_eq]
  split_ifs <;> simp

theorem sliceTestWeight_eq_zero_of_not_mem_activeFaces (A : Face q (Fin r))
    (y : Outside A → Fin n) (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n)) (s : RSubset q n)
    (hs : s.val ∉ activeFaces A y) : sliceTestWeight A y σ Q s = 0 := by
  apply ite_eq_right
  exact fun h => hs (mem_activeFaces_of_strictMono A y s h)

/-- For an unobserved face, arbitrary original relations and every ordering
constraint compile to one omission test on the actual target face. -/
theorem exists_omissionTests_eq_sliceTestWeight (A : Face (k + 1) (Fin r))
    (hk : 1 ≤ k) (hn : 0 < n) (y : Outside A → Fin n)
    (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n))
    (hA : A ∉ permuteFaces σ (observedFaces (k + 1) S)) :
    ∃ R : OmissionTests k n, ∀ s : RSubset (k + 1) n,
      (∏ i : Fin (k + 1), if faceRestriction s i ∈ R i then (1 : ℝ) else 0) =
        sliceTestWeight A y σ Q s := by
  classical
  by_cases hy : StrictMono y
  · choose omitted hOm using fun U : S =>
      exists_omitted_position A (permutedScope σ U.val)
        (not_subset_permutedScope_of_not_mem σ S hA U)
    have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    choose other hother using fun i : Fin (k + 1) => exists_ne i
    let omission : S ⊕ Fin (k + 1) → Fin (k + 1) := Sum.elim omitted other
    let factors : S ⊕ Fin (k + 1) → (Fin (k + 1) → Fin n) → ℝ :=
      Sum.elim (fun U x => testFactorOnTuple σ Q U (joinFace A y x))
        (intervalFactor A y)
    have hf : ∀ j x, factors j x = 0 ∨ factors j x = 1 := by
      intro j x
      cases j with
      | inl U =>
        change (if _ then (1 : ℝ) else 0) = 0 ∨ (if _ then (1 : ℝ) else 0) = 1
        split_ifs <;> simp
      | inr i =>
        change (if _ then (1 : ℝ) else 0) = 0 ∨ (if _ then (1 : ℝ) else 0) = 1
        split_ifs <;> simp
    have hdep : ∀ j, IgnoresPosition (omission j) (factors j) := by
      intro j
      cases j with
      | inl U =>
        apply DependsOnScope.ignoresPosition
          (fun x x' h => testFactorOnTuple_congr σ Q U h) A y (omitted U) (hOm U)
      | inr i =>
        exact intervalFactor_ignoresPosition A y i (other i) (hother i).symm
    obtain ⟨R, hR⟩ := exists_omissionTests_of_zero_one_factors ⟨0, hn⟩ omission factors hf hdep
    refine ⟨R, ?_⟩
    intro s
    rw [hR s, Fintype.prod_sum_type]
    simp only [factors, Sum.elim_inl, Sum.elim_inr]
    have hm := strictMono_indicator_eq A y (s.val.orderEmbOfFin s.property)
      (s.val.orderEmbOfFin s.property).strictMono
    rw [ite_eq_left hy, one_mul] at hm
    rw [← hm]
    unfold sliceTestWeight
    split_ifs <;> simp
  · refine ⟨fun _ => ∅, ?_⟩
    intro s
    have hnot : ¬ StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) := by
      intro hs
      exact hy ((strictMono_joinFace_iff A y _
        (s.val.orderEmbOfFin s.property).strictMono).mp hs).1
    simp [sliceTestWeight, hnot]

/-- The target set carried by an active coordinate, retaining its size. -/
def activeFace (A : Face (k + 1) (Fin r)) (y : Outside A → Fin n)
    (s : ↥(activeFaces A y)) : RSubset (k + 1) n :=
  ⟨s.val, activeFaces_uniform A y s.property⟩

/-- The Boolean indicator of one omission test. -/
def omissionWeight (R : OmissionTests k n) (s : RSubset (k + 1) n) : ℝ :=
  ∏ i : Fin (k + 1), if faceRestriction s i ∈ R i then 1 else 0

theorem omissionWeight_zero_or_one (R : OmissionTests k n) (s : RSubset (k + 1) n) :
    omissionWeight R s = 0 ∨ omissionWeight R s = 1 := by
  unfold omissionWeight
  rw [Finset.prod_boole]
  split_ifs <;> simp

theorem omissionWeight_mem_Icc (R : OmissionTests k n) (s : RSubset (k + 1) n) :
    omissionWeight R s ∈ Set.Icc (0 : ℝ) 1 := by
  rcases omissionWeight_zero_or_one R s with h | h <;> simp [h]

section Completion

variable [Fintype C] [Nonempty C]

/-- The bounded whole-completion function for one exposed environment.
Only the active target color is left as an independent argument. -/
def sliceCompletion (P : FacePalette r (k + 1) C) (w : C → ℝ)
    (K : Finset (Face (k + 1) (Fin r))) (A : Face (k + 1) (Fin r))
    (y : Outside A → Fin n) (fallback : C) (R : OmissionTests k n)
    (env : {s : Finset (Fin n) // s ∉ activeFaces A y} → C)
    (s : ↥(activeFaces A y)) (c : C) : ℝ :=
  omissionWeight R (activeFace A y s) *
    conditionalValue P w K (Function.update
      (faceColors (environmentColor fallback A y env)
        (joinFace A y ((activeFace A y s).val.orderEmbOfFin (activeFace A y s).property))) A c)

theorem sliceCompletion_mem_Icc (P : FacePalette r (k + 1) C) (w : C → ℝ)
    (hw : IsProbabilityWeight w) (K : Finset (Face (k + 1) (Fin r)))
    (A : Face (k + 1) (Fin r)) (y : Outside A → Fin n)
    (fallback : C) (R : OmissionTests k n)
    (env : {s : Finset (Fin n) // s ∉ activeFaces A y} → C)
    (s : ↥(activeFaces A y)) (c : C) :
    sliceCompletion P w K A y fallback R env s c ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sliceCompletion
  have hR := omissionWeight_mem_Icc R (activeFace A y s)
  have hv := ConditionalCompletion.update_mem_Icc P w hw K A
    (faceColors (environmentColor fallback A y env)
      (joinFace A y ((activeFace A y s).val.orderEmbOfFin (activeFace A y s).property))) c
  exact ⟨mul_nonneg hR.1 hv.1, by simpa using mul_le_mul hR.2 hv.2 hv.1 (by norm_num : (0 : ℝ) ≤ 1)⟩

/-- The centered independent contribution is the exact actual one-coordinate
completion replacement, with no sum over palette patterns. -/
theorem sliceCompletion_centered_eq (P : FacePalette r (k + 1) C) (w : C → ℝ)
    (K : Finset (Face (k + 1) (Fin r))) (A : Face (k + 1) (Fin r)) (hAK : A ∈ K)
    (y : Outside A → Fin n) (fallback : C) (R : OmissionTests k n)
    (color : Finset (Fin n) → C) (s : ↥(activeFaces A y)) :
    sliceCompletion P w K A y fallback R (fun t => color t.val) s (color s.val) -
        ∑ c, w c * sliceCompletion P w K A y fallback R (fun t => color t.val) s c =
      omissionWeight R (activeFace A y s) *
        (conditionalValue P w K
          (faceColors color (joinFace A y
            ((activeFace A y s).val.orderEmbOfFin (activeFace A y s).property))) -
        conditionalValue P w (K.erase A)
          (faceColors color (joinFace A y
            ((activeFace A y s).val.orderEmbOfFin (activeFace A y s).property)))) := by
  classical
  let x := joinFace A y
    ((activeFace A y s).val.orderEmbOfFin (activeFace A y s).property)
  have htarget : faceColors color x A = color s.val := by
    exact congrArg color (image_joinFace_sorted A y (activeFace A y s))
  simp only [sliceCompletion, update_faceColors_environment_eq]
  change omissionWeight R (activeFace A y s) *
      conditionalValue P w K (Function.update (faceColors color x) A (color s.val)) -
      (∑ c, w c * (omissionWeight R (activeFace A y s) *
        conditionalValue P w K (Function.update (faceColors color x) A c))) = _
  rw [← htarget, Function.update_eq_self]
  have hsum : (∑ c, w c * (omissionWeight R (activeFace A y s) *
      conditionalValue P w K (Function.update (faceColors color x) A c))) =
      omissionWeight R (activeFace A y s) * conditionalValue P w (K.erase A) (faceColors color x) := by
    rw [← ConditionalCompletion.average_update_eq_erase P w K A hAK (faceColors color x),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hsum]
  ring

end Completion

end
end GeneralUniformTuran.FinitePalette.ConditionalSliceGeometry
