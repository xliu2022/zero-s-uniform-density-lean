module

public import GeneralUniformTuran.MixedRankGeometry
public import GeneralUniformTuran.MixedRankHost
public import GeneralUniformTuran.Palettes.ConditionalSliceGeometry
public import GeneralUniformTuran.Palettes.ConditionalUniformRandomLower

/-!
# Actual mixed-rank conditional slices, including singleton faces

The ordering indicator is part of the bounded function at each independent
physical face. Omission tests represent only the original test relations.
This avoids the rank-two assumption needed when ordering constraints are
absorbed into omission tests, and covers singleton faces by the same proof.
-/

@[expose] public section

namespace GeneralUniformTuran.MixedRankSliceGeometry

open UniformTuran UniformTuran.Probability
open FinitePalette FinitePalette.FaceDiscrepancy
open FinitePalette.ScopedPatterns FinitePalette.PermutedTests
open FinitePalette.ConditionalSliceGeometry
open scoped BigOperators Classical

noncomputable section
attribute [local instance] Classical.propDecidable

local instance properDecidableEq (r : ℕ) : DecidableEq (ProperCoordinate r) :=
  fun a b => Classical.propDecidable (a = b)

variable {r k n : ℕ} {C : Type*}

/-- A positive rank strictly below the edge rank is a proper coordinate. -/
def properOfRank (A : Face (k + 1) (Fin r)) (hkr : k + 1 < r) :
    ProperCoordinate r :=
  ⟨A.val, (isProperFace_iff_nonempty_card_lt A.val).mpr
    ⟨Finset.card_pos.mp (by rw [A.property]; omega), by rw [A.property]; exact hkr⟩⟩

theorem properOfRank_mem_input_iff (A : Face (k + 1) (Fin r))
    (hkr : k + 1 < r) (S : TestFamily r) (σ : Equiv.Perm (Fin r)) :
    properOfRank A hkr ∈ faceInputMask (permuteTests σ S) ↔
      A ∈ permuteFaces σ (observedFaces (k + 1) S) := by
  rw [mem_faceInputMask, mem_permuted_observedFaces]
  change (A.val = ∅ ∨ ∃ T ∈ permuteTests σ S, A.val ⊆ T) ↔ _
  constructor
  · rintro (h | ⟨T, hT, hAT⟩)
    · have hcard := A.property
      rw [h, Finset.card_empty] at hcard
      omega
    · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
      exact ⟨U, hU, hAT⟩
  · rintro ⟨U, hU, hAU⟩
    exact Or.inr ⟨permutedScope σ U, Finset.mem_image.mpr ⟨U, hU, rfl⟩, hAU⟩

/-- Test relations alone have proper scopes even at rank one. The increasing
merge is deliberately not included in the omission relations. -/
theorem exists_omissionTests_eq_testProduct (A : Face (k + 1) (Fin r))
    (hn : 0 < n) (y : Outside A → Fin n)
    (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n))
    (hA : A ∉ permuteFaces σ (observedFaces (k + 1) S)) :
    ∃ R : OmissionTests k n, ∀ s : RSubset (k + 1) n,
      omissionWeight R s =
        ∏ U : S, testFactorOnTuple σ Q U
          (joinFace A y (s.val.orderEmbOfFin s.property)) := by
  choose omitted hOm using fun U : S =>
    exists_omitted_position A (permutedScope σ U.val)
      (not_subset_permutedScope_of_not_mem σ S hA U)
  let factors (U : S) (x : Fin (k + 1) → Fin n) :=
    testFactorOnTuple σ Q U (joinFace A y x)
  have hf : ∀ U x, factors U x = 0 ∨ factors U x = 1 := by
    intro U x
    change (if _ then (1 : ℝ) else 0) = 0 ∨ (if _ then (1 : ℝ) else 0) = 1
    split_ifs <;> simp
  have hdep : ∀ U, IgnoresPosition (omitted U) (factors U) := by
    intro U
    exact DependsOnScope.ignoresPosition
      (fun x x' h => testFactorOnTuple_congr σ Q U h) A y (omitted U) (hOm U)
  exact exists_omissionTests_of_zero_one_factors ⟨0, hn⟩ omitted factors hf hdep

/-- Every other proper face, of any rank, belongs to the frozen environment. -/
theorem image_other_not_active (A : Face (k + 1) (Fin r)) (hkr : k + 1 < r)
    (B : ProperCoordinate r) (hBA : B ≠ properOfRank A hkr)
    (y : Outside A → Fin n) (x : Fin (k + 1) → Fin n) :
    B.val.image (joinFace A y x) ∉ activeFaces A y := by
  intro hactive
  obtain ⟨hcard, hdisjoint⟩ := (mem_activeFaces A y _).mp hactive
  by_cases hsub : B.val ⊆ A.val
  · have hne : B.val ≠ A.val := fun h => hBA (Subtype.ext h)
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have himage : (B.val.image (joinFace A y x)).card ≤ B.val.card := Finset.card_image_le
    rw [A.property] at hlt
    omega
  · obtain ⟨i, hiB, hiA⟩ := Finset.not_subset.mp hsub
    have hB : y ⟨i, hiA⟩ ∈ B.val.image (joinFace A y x) := by
      refine Finset.mem_image.mpr ⟨i, hiB, ?_⟩
      exact joinFace_outside A y x ⟨i, hiA⟩
    have hy : y ⟨i, hiA⟩ ∈ outsideVertices A y :=
      Finset.mem_image.mpr ⟨⟨i, hiA⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.disjoint_left.mp hdisjoint) hB hy

theorem update_pattern_environment_eq (fallback c : C)
    (color : Finset (Fin n) → C) (A : Face (k + 1) (Fin r))
    (hkr : k + 1 < r) (y : Outside A → Fin n) (x : Fin (k + 1) → Fin n) :
    Function.update
      (MixedRankHost.pattern (environmentColor fallback A y (fun s => color s.val))
        (joinFace A y x)) (properOfRank A hkr) c =
      Function.update (MixedRankHost.pattern color (joinFace A y x))
        (properOfRank A hkr) c := by
  funext B
  by_cases hBA : B = properOfRank A hkr
  · simp only [hBA, Function.update_self]
  · simp only [Function.update_of_ne hBA, MixedRankHost.pattern]
    exact environmentColor_of_not_mem fallback A y _ _ (image_other_not_active A hkr B hBA y x)

variable [Fintype C] [Nonempty C]

/-- The bounded conditional contribution at a genuinely independent physical
face. Keeping the order test inside this function works at every positive rank. -/
def sliceCompletion (P : FinitePalette (ProperCoordinate r) C) (w : C → ℝ)
    (K : Finset (ProperCoordinate r)) (A : Face (k + 1) (Fin r))
    (hkr : k + 1 < r) (y : Outside A → Fin n) (fallback : C)
    (R : OmissionTests k n)
    (env : {s : Finset (Fin n) // s ∉ activeFaces A y} → C)
    (s : ↥(activeFaces A y)) (c : C) : ℝ :=
  let z := joinFace A y
    ((activeFace A y s).val.orderEmbOfFin (activeFace A y s).property)
  if StrictMono z then
    omissionWeight R (activeFace A y s) *
      conditionalValue P w K (Function.update
        (MixedRankHost.pattern (environmentColor fallback A y env) z) (properOfRank A hkr) c)
  else 0

theorem sliceCompletion_mem_Icc (P : FinitePalette (ProperCoordinate r) C)
    (w : C → ℝ) (hw : IsProbabilityWeight w) (K : Finset (ProperCoordinate r))
    (A : Face (k + 1) (Fin r)) (hkr : k + 1 < r) (y : Outside A → Fin n)
    (fallback : C) (R : OmissionTests k n)
    (env : {s : Finset (Fin n) // s ∉ activeFaces A y} → C)
    (s : ↥(activeFaces A y)) (c : C) :
    sliceCompletion P w K A hkr y fallback R env s c ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sliceCompletion
  dsimp only
  split_ifs
  · have hR := omissionWeight_mem_Icc R (activeFace A y s)
    have hv := ConditionalCompletion.update_mem_Icc P w hw K (properOfRank A hkr)
      (MixedRankHost.pattern (environmentColor fallback A y env)
        (joinFace A y ((activeFace A y s).val.orderEmbOfFin (activeFace A y s).property))) c
    exact ⟨mul_nonneg hR.1 hv.1, by
      simpa using mul_le_mul hR.2 hv.2 hv.1 (by norm_num : (0 : ℝ) ≤ 1)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Exact equality with the actual conditional replacement on one active face. -/
theorem sliceCompletion_centered_eq (P : FinitePalette (ProperCoordinate r) C)
    (w : C → ℝ) (K : Finset (ProperCoordinate r)) (A : Face (k + 1) (Fin r))
    (hkr : k + 1 < r) (hAK : properOfRank A hkr ∈ K)
    (y : Outside A → Fin n) (fallback : C) (R : OmissionTests k n)
    (color : Finset (Fin n) → C) (s : ↥(activeFaces A y)) :
    sliceCompletion P w K A hkr y fallback R (fun t => color t.val) s (color s.val) -
        ∑ c, w c * sliceCompletion P w K A hkr y fallback R (fun t => color t.val) s c =
      let z := joinFace A y
        ((activeFace A y s).val.orderEmbOfFin (activeFace A y s).property)
      if StrictMono z then
        omissionWeight R (activeFace A y s) *
          (conditionalValue P w K (MixedRankHost.pattern color z) -
            conditionalValue P w (K.erase (properOfRank A hkr)) (MixedRankHost.pattern color z))
      else 0 := by
  let z := joinFace A y
    ((activeFace A y s).val.orderEmbOfFin (activeFace A y s).property)
  have htarget : MixedRankHost.pattern color z (properOfRank A hkr) = color s.val := by
    exact congrArg color (image_joinFace_sorted A y (activeFace A y s))
  by_cases hz : StrictMono z
  · simp only [sliceCompletion, show StrictMono (joinFace A y
      ((activeFace A y s).val.orderEmbOfFin (activeFace A y s).property)) from hz,
      ↓reduceIte, update_pattern_environment_eq]
    change omissionWeight R (activeFace A y s) *
        conditionalValue P w K (Function.update (MixedRankHost.pattern color z)
          (properOfRank A hkr) (color s.val)) -
        (∑ c, w c * (omissionWeight R (activeFace A y s) *
          conditionalValue P w K (Function.update (MixedRankHost.pattern color z)
            (properOfRank A hkr) c))) = _
    rw [← htarget, Function.update_eq_self]
    have hsum : (∑ c, w c * (omissionWeight R (activeFace A y s) *
        conditionalValue P w K (Function.update (MixedRankHost.pattern color z)
          (properOfRank A hkr) c))) =
        omissionWeight R (activeFace A y s) *
          conditionalValue P w (K.erase (properOfRank A hkr)) (MixedRankHost.pattern color z) := by
      rw [← ConditionalCompletion.average_update_eq_erase P w K (properOfRank A hkr)
        hAK (MixedRankHost.pattern color z), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    rw [hsum]
    ring
  · simp only [sliceCompletion, show ¬ StrictMono (joinFace A y
      ((activeFace A y s).val.orderEmbOfFin (activeFace A y s).property)) from hz,
      ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_self]

end
end GeneralUniformTuran.MixedRankSliceGeometry
