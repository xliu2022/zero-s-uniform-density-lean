module

public import GeneralUniformTuran.MixedRankSliceGeometry
public import GeneralUniformTuran.MixedRankCounting

/-!
# Actual mixed-rank slice sums imply whole-host completion discrepancy

The increasing-order indicator is already inside each bounded slice statistic.
Original test relations alone are expressed as omission tests. Thus the exact
sorted Fubini argument applies to every positive proper-face rank, including
rank one, with no rank-two premise and no assumed freezing certificate.
-/

@[expose] public section

namespace GeneralUniformTuran.MixedRankSliceBridge

open UniformTuran UniformTuran.Probability
open FinitePalette FinitePalette.FaceDiscrepancy
open FinitePalette.ScopedPatterns FinitePalette.PermutedTests
open FinitePalette.ConditionalSliceGeometry
open MixedRankSliceGeometry
open scoped BigOperators Classical

noncomputable section

attribute [local instance] Classical.propDecidable

local instance properDecidableEq (r : ℕ) : DecidableEq (ProperCoordinate r) :=
  fun a b => Classical.propDecidable (a = b)

variable {r k n : ℕ} {C : Type*}

/-- Exact reindexing of independent active subsets as actual target faces.
The excluded faces have zero contribution because their merge is invalid. -/
theorem sum_activeFaces_eq_sum_faces (A : Face (k + 1) (Fin r))
    (y : Outside A → Fin n) (f : RSubset (k + 1) n → ℝ)
    (hzero : ∀ s, s.val ∉ activeFaces A y → f s = 0) :
    (∑ s : ↥(activeFaces A y), f (activeFace A y s)) =
      ∑ s : RSubset (k + 1) n, f s := by
  let e : ↥(activeFaces A y) ≃
      {s : RSubset (k + 1) n // s.val ∈ activeFaces A y} :=
    { toFun := fun s => ⟨activeFace A y s, s.property⟩
      invFun := fun s => ⟨s.val.val, s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ s : {s : RSubset (k + 1) n // s.val ∈ activeFaces A y}, f s.val :=
      Fintype.sum_equiv e _ _ (by intro s; rfl)
    _ = ∑ s : RSubset (k + 1) n, if s.val ∈ activeFaces A y then f s else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun s : RSubset (k + 1) n =>
        s.val ∈ activeFaces A y) (by simp) f]
      exact Finset.sum_filter _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s.val ∈ activeFaces A y
      · simp only [ite_eq_left hs]
      · simp only [ite_eq_right hs, hzero s hs]

/-- Every proper nonempty coordinate has exactly a positive rank below `r`. -/
theorem exists_rank_representation (A : ProperCoordinate r) :
    ∃ (k : ℕ) (B : Face (k + 1) (Fin r)) (hkr : k + 1 < r),
      properOfRank B hkr = A := by
  have hp := (isProperFace_iff_nonempty_card_lt A.val).mp A.property
  have hpos : 0 < A.val.card := Finset.card_pos.mpr hp.1
  let k := A.val.card - 1
  have hcard : A.val.card = k + 1 := by dsimp [k]; omega
  let B : Face (k + 1) (Fin r) := ⟨A.val, hcard⟩
  have hkr : k + 1 < r := hcard ▸ hp.2
  exact ⟨k, B, hkr, Subtype.ext rfl⟩

variable [Fintype C] [Nonempty C]

/-- The actual independent centered sum equals the full sorted slice sum.
All order constraints remain in the function being concentrated. -/
theorem centeredSum_eq_slice_sum (P : FinitePalette (ProperCoordinate r) C)
    (w : C → ℝ) (hw : IsProbabilityWeight w)
    (K : Finset (ProperCoordinate r)) (A : Face (k + 1) (Fin r))
    (hkr : k + 1 < r) (hAK : properOfRank A hkr ∈ K)
    (y : Outside A → Fin n) (fallback : C) (R : OmissionTests k n)
    (color : Finset (Fin n) → C) (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n))
    (hR : ∀ s : RSubset (k + 1) n, omissionWeight R s =
      ∏ U : S, testFactorOnTuple σ Q U (joinFace A y (s.val.orderEmbOfFin s.property))) :
    ConditionalUniform.centeredSum (RandomModel.colorLaw w hw) (activeFaces A y)
      (MixedRankSliceGeometry.sliceCompletion P w K A hkr y fallback R) color =
      ∑ s : RSubset (k + 1) n,
        if StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) then
          (∏ U : S, testFactorOnTuple σ Q U
            (joinFace A y (s.val.orderEmbOfFin s.property))) *
          (conditionalValue P w K (MixedRankHost.pattern color
            (joinFace A y (s.val.orderEmbOfFin s.property))) -
          conditionalValue P w (K.erase (properOfRank A hkr)) (MixedRankHost.pattern color
            (joinFace A y (s.val.orderEmbOfFin s.property))))
        else 0 := by
  unfold ConditionalUniform.centeredSum ConditionalUniform.activeSum
    ConditionalUniform.conditionalMean
  simp only [FinLaw.expect, RandomModel.colorLaw]
  rw [← Finset.sum_sub_distrib]
  simp_rw [MixedRankSliceGeometry.sliceCompletion_centered_eq
    P w K A hkr hAK y fallback R color, hR]
  apply sum_activeFaces_eq_sum_faces A y (fun s =>
    if StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) then
      (∏ U : S, testFactorOnTuple σ Q U
        (joinFace A y (s.val.orderEmbOfFin s.property))) *
      (conditionalValue P w K (MixedRankHost.pattern color
        (joinFace A y (s.val.orderEmbOfFin s.property))) -
      conditionalValue P w (K.erase (properOfRank A hkr)) (MixedRankHost.pattern color
        (joinFace A y (s.val.orderEmbOfFin s.property)))) else 0)
  intro s hs
  exact ite_eq_right (fun hz => hs (mem_activeFaces_of_strictMono A y s hz))

/-- Actual simultaneous centered estimates, at their separate face-rank
scales, imply whole-host discrepancy for every original test relation. -/
theorem completionDiscrepancy_of_centeredSums
    (P : FinitePalette (ProperCoordinate r) C)
    (S : TestSystem r) (w : C → ℝ) (hw : IsProbabilityWeight w)
    (color : Finset (Fin n) → C) (fallback : C) (hn : 0 < n) (ζ : ℝ)
    (hslice : ∀ (k : ℕ) (A : Face (k + 1) (Fin r)) (hkr : k + 1 < r)
      (K : Finset (ProperCoordinate r)) (y : Outside A → Fin n) (R : OmissionTests k n),
      |ConditionalUniform.centeredSum (RandomModel.colorLaw w hw) (activeFaces A y)
        (MixedRankSliceGeometry.sliceCompletion P w K A hkr y fallback R) color| ≤
          ζ * (n : ℝ) ^ (k + 1)) :
    MixedRankCounting.CompletionDiscrepancy P S w color ζ := by
  intro σ Q K B hBK hBI
  obtain ⟨k, A, hkr, rfl⟩ := exists_rank_representation B
  have hAI : A ∉ permuteFaces σ (observedFaces (k + 1) S) := by
    intro hA
    exact hBI ((properOfRank_mem_input_iff A hkr S σ).mpr hA)
  simp_rw [ConditionalCompletion.average_update_eq_erase P w K (properOfRank A hkr) hBK]
  change |∑ e : RSubset r n,
      (∏ U : S, testFactorOnTuple σ Q U (e.val.orderEmbOfFin e.property)) *
        (conditionalValue P w K (MixedRankHost.pattern color (e.val.orderEmbOfFin e.property)) -
        conditionalValue P w (K.erase (properOfRank A hkr))
          (MixedRankHost.pattern color (e.val.orderEmbOfFin e.property)))| ≤ _
  rw [sum_sorted_slices A (fun x => (∏ U : S, testFactorOnTuple σ Q U x) *
    (conditionalValue P w K (MixedRankHost.pattern color x) -
      conditionalValue P w (K.erase (properOfRank A hkr)) (MixedRankHost.pattern color x)))]
  have hbound (y : Outside A → Fin n) :
      |∑ s : RSubset (k + 1) n,
        if StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) then
          (∏ U : S, testFactorOnTuple σ Q U
            (joinFace A y (s.val.orderEmbOfFin s.property))) *
          (conditionalValue P w K (MixedRankHost.pattern color
            (joinFace A y (s.val.orderEmbOfFin s.property))) -
          conditionalValue P w (K.erase (properOfRank A hkr)) (MixedRankHost.pattern color
            (joinFace A y (s.val.orderEmbOfFin s.property)))) else 0| ≤
        ζ * (n : ℝ) ^ (k + 1) := by
    obtain ⟨R, hR⟩ := exists_omissionTests_eq_testProduct A hn y σ Q hAI
    have hh := hslice k A hkr K y R
    rw [centeredSum_eq_slice_sum P w hw K A hkr hBK y fallback R color σ Q hR] at hh
    exact hh
  calc
    _ ≤ ∑ y : Outside A → Fin n,
        |∑ s : RSubset (k + 1) n,
          if StrictMono (joinFace A y (s.val.orderEmbOfFin s.property)) then
            (∏ U : S, testFactorOnTuple σ Q U
              (joinFace A y (s.val.orderEmbOfFin s.property))) *
            (conditionalValue P w K (MixedRankHost.pattern color
              (joinFace A y (s.val.orderEmbOfFin s.property))) -
            conditionalValue P w (K.erase (properOfRank A hkr)) (MixedRankHost.pattern color
              (joinFace A y (s.val.orderEmbOfFin s.property)))) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Outside A → Fin n, ζ * (n : ℝ) ^ (k + 1) :=
      Finset.sum_le_sum (fun y _ => hbound y)
    _ = ζ * (n : ℝ) ^ r := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin, card_outside, Nat.cast_pow]
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hkr.le]

end
end GeneralUniformTuran.MixedRankSliceBridge
