module

public import GeneralUniformTuran.Palettes.ConditionalUniformRandomLower
public import GeneralUniformTuran.Palettes.ConditionalUniformThreshold
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Conditional concentration with several face ranks

The active face set, its variance budget, and the error scale may all vary
with the slice. Rank one is included: its outside assignments grow only
polynomially, while its two-sided concentration tail decays exponentially.
-/

@[expose] public section

namespace GeneralUniformTuran.MixedRankProbability

open UniformTuran.Probability
open GeneralUniformTuran.FinitePalette
open ConditionalUniform
open scoped BigOperators Topology
open Filter

noncomputable section

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]

/-- A union bound retaining the distinct rank-dependent scales. -/
theorem exists_supported_centeredSums_variableBudget {J : Type*} [Fintype J]
    (μ : FinLaw C) (S : J → Finset I)
    (F : (j : J) → Environment (C := C) (S j) → S j → C → ℝ)
    (hF : ∀ j env i c, F j env i c ∈ Set.Icc (0 : ℝ) 1)
    (N t : J → ℝ) (hN : ∀ j, 0 < N j)
    (hcard : ∀ j, ((S j).card : ℝ) ≤ N j) (ht : ∀ j, 0 ≤ t j)
    (hsmall : (∑ j, 2 * Real.exp (-(t j) ^ 2 / (2 * N j))) < 1) :
    ∃ color : I → C, (∀ i, 0 < μ.weight (color i)) ∧
      ∀ j, |centeredSum μ (S j) (F j) color| ≤ t j := by
  classical
  let ν := FinLaw.pi (fun _ : I => μ)
  let bad : J → (I → C) → Prop :=
    fun j color => t j < |centeredSum μ (S j) (F j) color|
  have hsum : (∑ j, ν.prob (bad j)) < 1 := by
    apply lt_of_le_of_lt _ hsmall
    exact Finset.sum_le_sum (fun j _ => centeredSum_abs_tail μ (S j) (F j)
      (hF j) (N j) (t j) (hN j) (hcard j) (ht j))
  obtain ⟨color, hpos, hgood⟩ :=
    FaceDiscrepancy.exists_pos_forall_of_sum_prob_lt_one ν bad hsum
  exact ⟨color, coordinate_weight_pos μ hpos, fun j => le_of_not_gt (hgood j)⟩

omit [Fintype I] [DecidableEq I] [Fintype C] in
/-- Polynomially many singleton slices are dominated by their exponential tail. -/
theorem tendsto_polynomial_exp_neg (A c : ℝ) (d : ℕ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => A * (n : ℝ)^d * Real.exp (-c * (n : ℝ)))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp hs).const_mul
    (A / c^d)
  simp only [mul_zero] at h
  convert h using 1
  funext n
  dsimp only [Function.comp_def]
  simp only [mul_pow, neg_mul]
  field_simp

/-- The actual cardinality-times-tail bound for one rank of slices. -/
def sliceBudget (N r q n : ℕ) (ζ : ℝ) : ℝ :=
  (N : ℝ) * 2^N * (n : ℝ)^(r - q) * (2 : ℝ)^(q * n^(q - 1)) *
    (2 * Real.exp (-ζ^2 * (n : ℝ)^q / 2))

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem singleton_sliceBudget_tendsto (N r : ℕ) (ζ : ℝ) (hζ : 0 < ζ) :
    Tendsto (fun n : ℕ => sliceBudget N r 1 n ζ) atTop (𝓝 0) := by
  have hc : 0 < ζ^2 / 2 := by positivity
  have h := tendsto_polynomial_exp_neg (4 * (N : ℝ) * 2^N) (ζ^2/2) (r - 1) hc
  convert h using 1
  funext n
  simp only [sliceBudget, Nat.sub_self, pow_zero, mul_one, pow_one]
  have he : -ζ^2 * (n : ℝ) / 2 = -(ζ^2/2) * (n : ℝ) := by ring
  rw [he]
  ring

omit [Fintype I] [DecidableEq I] [Fintype C] in
/-- Every positive rank has a threshold for an arbitrarily small union budget.
The rank-one case is proved separately, rather than excluded by a `q ≥ 2` premise. -/
theorem exists_sliceBudget_threshold (N r q : ℕ) (hq : 1 ≤ q)
    (ζ : ℝ) (hζ : 0 < ζ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, sliceBudget N r q n ζ < ε := by
  by_cases hq1 : q = 1
  · subst q
    have hevent := (singleton_sliceBudget_tendsto N r ζ hζ).eventually
      (Iio_mem_nhds hε)
    obtain ⟨m, hm⟩ := eventually_atTop.mp hevent
    exact ⟨max m 1, by omega, fun n hn => hm n ((le_max_left _ _).trans hn)⟩
  · have hq2 : 2 ≤ q := by omega
    obtain ⟨m, hm, hwork⟩ := ConditionalUniformThreshold.exists_order_threshold
      (2 * (N : ℝ) * 2^N / ε) (by positivity) (r - q) (q - 1) (by omega) ζ hζ
    refine ⟨m, hm, ?_⟩
    intro n hn
    have hb := (hwork n hn).2
    rw [Nat.sub_add_cancel hq] at hb
    calc
      sliceBudget N r q n ζ = ε *
          ((2 * (N : ℝ) * 2^N / ε) * (n : ℝ)^(r - q) *
            (2 : ℝ)^(q * n^(q - 1)) * Real.exp (-ζ^2 * (n : ℝ)^q / 2)) := by
        unfold sliceBudget
        field_simp
      _ < ε := by simpa using mul_lt_mul_of_pos_left hb hε

/-- The budget after grouping the slices by their positive proper-face rank. -/
def mixedSliceBudget (N r n : ℕ) (ζ : ℝ) : ℝ :=
  ∑ q : Fin r, if 0 < q.val then sliceBudget N r q.val n ζ else 0

omit [Fintype I] [DecidableEq I] [Fintype C] in
/-- One threshold makes the sum over all positive proper-face ranks strict. -/
theorem exists_mixedSliceBudget_threshold (N r : ℕ) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, mixedSliceBudget N r n ζ < 1 := by
  classical
  let ε : ℝ := 1 / ((r : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hex (q : Fin r) : ∃ m : ℕ, 0 < m ∧ ∀ n ≥ m,
      (if 0 < q.val then sliceBudget N r q.val n ζ else 0) < ε := by
    by_cases hq : 0 < q.val
    · obtain ⟨m, hm, hgood⟩ := exists_sliceBudget_threshold N r q.val hq ζ hζ ε hε
      exact ⟨m, hm, fun n hn => by simpa only [ite_eq_left hq] using hgood n hn⟩
    · exact ⟨1, by omega, fun _ _ => by simpa only [ite_eq_right hq] using hε⟩
  choose m hm hgood using hex
  refine ⟨max 1 (Finset.univ.sup m), by omega, ?_⟩
  intro n hn
  have hle (q : Fin r) : m q ≤ n :=
    (Finset.le_sup (Finset.mem_univ q)).trans ((le_max_right _ _).trans hn)
  have hsum : mixedSliceBudget N r n ζ ≤ (r : ℝ) * ε := by
    unfold mixedSliceBudget
    calc
      _ ≤ ∑ _q : Fin r, ε := Finset.sum_le_sum (fun q _ => (hgood q n (hle q)).le)
      _ = _ := by simp
  apply hsum.trans_lt
  dsimp [ε]
  rw [mul_one_div, div_lt_one (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
  linarith

omit [Fintype I] [DecidableEq I] [Fintype C] in
/-- The same threshold can enforce any prescribed lower bound on host order. -/
theorem exists_large_mixedSliceBudget (N r : ℕ) (ζ : ℝ) (hζ : 0 < ζ) (nbase : ℕ) :
    ∃ n ≥ nbase, 0 < n ∧ mixedSliceBudget N r n ζ < 1 := by
  obtain ⟨m, hm, hwork⟩ := exists_mixedSliceBudget_threshold N r ζ hζ
  exact ⟨max nbase m, le_max_left _ _, hm.trans_le (le_max_right _ _),
    hwork _ (le_max_right _ _)⟩

/-- Group a finite family of genuine frozen-environment statistics by rank.
Each rank keeps its own variance and error scales. -/
theorem exists_supported_centeredSums_mixedRanks {J : Type*} [Fintype J]
    (μ : FinLaw C) (S : J → Finset I)
    (F : (j : J) → Environment (C := C) (S j) → S j → C → ℝ)
    (hF : ∀ j env i c, F j env i c ∈ Set.Icc (0 : ℝ) 1)
    (N r n : ℕ) (rank : J → Fin r) (hrank : ∀ j, 0 < (rank j).val)
    (hn : 0 < n) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hactive : ∀ j, ((S j).card : ℝ) ≤ (n : ℝ)^(rank j).val)
    (hcount : ∀ q : Fin r, (Fintype.card {j : J // rank j = q} : ℝ) ≤
      (N : ℝ) * 2^N * (n : ℝ)^(r - q.val) * (2 : ℝ)^(q.val * n^(q.val - 1)))
    (hsmall : mixedSliceBudget N r n ζ < 1) :
    ∃ color : I → C, (∀ i, 0 < μ.weight (color i)) ∧
      ∀ j, |centeredSum μ (S j) (F j) color| ≤ ζ * (n : ℝ)^(rank j).val := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply exists_supported_centeredSums_variableBudget μ S F hF
    (fun j => (n : ℝ)^(rank j).val) (fun j => ζ * (n : ℝ)^(rank j).val)
    (fun _ => by positivity) hactive (fun _ => mul_nonneg hζ (by positivity))
  have he (q : Fin r) :
      -(ζ * (n : ℝ)^q.val)^2 / (2 * (n : ℝ)^q.val) =
        -ζ^2 * (n : ℝ)^q.val / 2 := by field_simp
  simp_rw [he]
  apply lt_of_le_of_lt _ hsmall
  rw [← Fintype.sum_fiberwise' rank
    (fun q : Fin r => 2 * Real.exp (-ζ^2 * (n : ℝ)^q.val / 2))]
  unfold mixedSliceBudget
  apply Finset.sum_le_sum
  intro q _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hq : 0 < q.val
  · rw [ite_eq_left hq]
    exact mul_le_mul_of_nonneg_right (hcount q) (by positivity)
  · have hempty : IsEmpty {j : J // rank j = q} := by
      refine ⟨fun j => ?_⟩
      have hj := hrank j.val
      rw [j.property] at hj
      exact hq hj
    let : IsEmpty {j : J // rank j = q} := hempty
    simp only [Fintype.card_of_isEmpty, Nat.cast_zero, zero_mul, ite_eq_right hq, le_refl]

end

end GeneralUniformTuran.MixedRankProbability
