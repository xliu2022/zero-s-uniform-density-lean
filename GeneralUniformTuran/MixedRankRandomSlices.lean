module

public import GeneralUniformTuran.MixedRankProbability
public import GeneralUniformTuran.MixedRankSliceGeometry

/-!
# One actual coloring for all conditional slices at every proper rank

The finite test family contains each positive proper face rank, target face,
retained-coordinate set, outside assignment, and omission test. Ordering is
already included in the bounded slice function, so the same enumeration and
concentration proof include singleton faces.
-/

@[expose] public section

namespace GeneralUniformTuran.MixedRankRandomSlices

open UniformTuran UniformTuran.Probability
open FinitePalette FinitePalette.FaceDiscrepancy
open FinitePalette.ConditionalUniform FinitePalette.ConditionalSliceGeometry
open MixedRankSliceGeometry MixedRankProbability
open scoped BigOperators Classical

noncomputable section

variable {r k n : ℕ}

/-- All tests at one positive face rank. -/
abbrev RankIndex (r k n : ℕ) :=
  Σ A : Face (k + 1) (Fin r),
    Finset (ProperCoordinate r) × (Outside A → Fin n) × OmissionTests k n

/-- All positive proper ranks, including rank one. -/
abbrev JointIndex (r n : ℕ) := Σ k : Fin (r - 1), RankIndex r k.val n

theorem card_rankIndex (r k n : ℕ) :
    Fintype.card (RankIndex r k n) =
      Fintype.card (Face (k + 1) (Fin r)) *
        2 ^ Fintype.card (ProperCoordinate r) *
          n ^ (r - (k + 1)) * 2 ^ ((k + 1) * n ^ k) := by
  simp only [RankIndex, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, card_outside,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

theorem card_rankIndex_le (hkr : k + 1 < r) :
    Fintype.card (RankIndex r k n) ≤
      Fintype.card (ProperCoordinate r) *
        2 ^ Fintype.card (ProperCoordinate r) *
          n ^ (r - (k + 1)) * 2 ^ ((k + 1) * n ^ k) := by
  rw [card_rankIndex]
  have hc : Fintype.card (Face (k + 1) (Fin r)) ≤ Fintype.card (ProperCoordinate r) := by
    apply Fintype.card_le_of_injective (fun A => properOfRank A hkr)
    intro A B h
    exact Subtype.ext (congrArg (fun X : ProperCoordinate r => X.val) h)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))

theorem activeFaces_card_le (A : Face (k + 1) (Fin r)) (y : Outside A → Fin n) :
    (activeFaces A y).card ≤ n ^ (k + 1) := by
  have hsub : activeFaces A y ⊆ (Finset.univ : Finset (Fin n)).powersetCard (k + 1) := by
    intro s hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, activeFaces_uniform A y hs⟩
  calc
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).card := Finset.card_le_card hsub
    _ = n.choose (k + 1) := by simp
    _ ≤ _ := Nat.choose_le_pow n (k + 1)

theorem mixedSliceBudget_eq_rank_sum (N r n : ℕ) (ζ : ℝ) :
    mixedSliceBudget N r n ζ =
      ∑ k : Fin (r - 1), sliceBudget N r (k.val + 1) n ζ := by
  cases r with
  | zero => simp [mixedSliceBudget]
  | succ r =>
    simp only [Nat.succ_sub_one, mixedSliceBudget, Fin.sum_univ_succ]
    simp

variable {C : Type*} [Fintype C] [Nonempty C]

/-- A single coloring meets every actual conditional-slice discrepancy. -/
def SliceDiscrepancy (P : FinitePalette (ProperCoordinate r) C) (w : C → ℝ)
    (hw : IsProbabilityWeight w) (fallback : C) (color : Finset (Fin n) → C)
    (ζ : ℝ) : Prop :=
  ∀ (k : ℕ) (A : Face (k + 1) (Fin r)) (hkr : k + 1 < r)
    (K : Finset (ProperCoordinate r)) (y : Outside A → Fin n) (R : OmissionTests k n),
    |centeredSum (RandomModel.colorLaw w hw) (activeFaces A y)
      (MixedRankSliceGeometry.sliceCompletion P w K A hkr y fallback R) color| ≤ ζ * (n : ℝ)^(k + 1)

/-- The actual mixed-rank coloring exists at every order satisfying the
explicit finite union budget. No environment or color factor enters the bound. -/
theorem exists_supported_sliceDiscrepancy_at_order
    (P : FinitePalette (ProperCoordinate r) C) (w : C → ℝ) (hw : IsProbabilityWeight w)
    (fallback : C) (hn : 0 < n) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hsmall : mixedSliceBudget (Fintype.card (ProperCoordinate r)) r n ζ < 1) :
    ∃ color : Finset (Fin n) → C, (∀ s, 0 < w (color s)) ∧
      SliceDiscrepancy P w hw fallback color ζ := by
  let active (j : JointIndex r n) := activeFaces j.2.1 j.2.2.2.1
  have hrank (j : JointIndex r n) : j.1.val + 1 < r := by have := j.1.isLt; omega
  let F (j : JointIndex r n) : Environment (C := C) (active j) → active j → C → ℝ :=
    MixedRankSliceGeometry.sliceCompletion P w j.2.2.1 j.2.1 (hrank j)
      j.2.2.2.1 fallback j.2.2.2.2
  have hF : ∀ j env i c, F j env i c ∈ Set.Icc (0 : ℝ) 1 := by
    intro j env i c
    exact MixedRankSliceGeometry.sliceCompletion_mem_Icc P w hw j.2.2.1 j.2.1 (hrank j)
      j.2.2.2.1 fallback j.2.2.2.2 env i c
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : ∀ j, ((active j).card : ℝ) ≤ (n : ℝ)^(j.1.val + 1) := by
    intro j
    exact_mod_cast activeFaces_card_le j.2.1 j.2.2.2.1
  have he (k : ℕ) : -(ζ * (n : ℝ)^(k + 1))^2 / (2 * (n : ℝ)^(k + 1)) =
      -ζ^2 * (n : ℝ)^(k + 1) / 2 := by field_simp
  have hbudget : (∑ j : JointIndex r n,
      2 * Real.exp (-(ζ * (n : ℝ)^(j.1.val + 1))^2 /
        (2 * (n : ℝ)^(j.1.val + 1)))) < 1 := by
    simp_rw [he]
    apply lt_of_le_of_lt _ hsmall
    rw [mixedSliceBudget_eq_rank_sum]
    simp only [JointIndex, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply Finset.sum_le_sum
    intro k _
    have hkr : k.val + 1 < r := by have := k.isLt; omega
    have hc : (Fintype.card (RankIndex r k.val n) : ℝ) ≤
        (Fintype.card (ProperCoordinate r) : ℝ) *
          2 ^ Fintype.card (ProperCoordinate r) *
            (n : ℝ) ^ (r - (k.val + 1)) * (2 : ℝ) ^ ((k.val + 1) * n ^ k.val) := by
      exact_mod_cast card_rankIndex_le (n := n) hkr
    simpa only [sliceBudget, Nat.add_sub_cancel] using
      mul_le_mul_of_nonneg_right hc
        (by positivity : 0 ≤ 2 * Real.exp (-ζ^2 * (n : ℝ)^(k.val + 1) / 2))
  obtain ⟨color, hsupport, hgood⟩ := exists_supported_centeredSums_variableBudget
    (RandomModel.colorLaw w hw) active F hF
    (fun j => (n : ℝ)^(j.1.val + 1)) (fun j => ζ * (n : ℝ)^(j.1.val + 1))
    (fun _ => by positivity) hcard (fun _ => mul_nonneg hζ (by positivity)) hbudget
  refine ⟨color, hsupport, ?_⟩
  intro k A hkr K y R
  exact hgood ⟨⟨k, by omega⟩, A, K, y, R⟩

/-- The threshold is fixed before the color alphabet, palette, and weight.
At every later order an actual common coloring satisfies all rank slices. -/
theorem exists_uniform_order_threshold (r : ℕ) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀,
      ∀ (C : Type*) [Fintype C] [Nonempty C],
      ∀ (P : FinitePalette (ProperCoordinate r) C) (w : C → ℝ)
        (hw : IsProbabilityWeight w) (fallback : C),
      ∃ color : Finset (Fin n) → C, (∀ s, 0 < w (color s)) ∧
        SliceDiscrepancy P w hw fallback color ζ := by
  obtain ⟨m, hm, hwork⟩ := exists_mixedSliceBudget_threshold
    (Fintype.card (ProperCoordinate r)) r ζ hζ
  refine ⟨m, hm, ?_⟩
  intro n hn C _ _ P w hw fallback
  exact exists_supported_sliceDiscrepancy_at_order P w hw fallback
    (hm.trans_le hn) ζ hζ.le (hwork n hn)

end

end GeneralUniformTuran.MixedRankRandomSlices
