module

public import UniformTuran.Probability.MomentBounds
public import Mathlib.Analysis.Real.Sqrt

/-!
# Finite approximate inverse splitting

The old library proves splitting under exact equality of the diagonal and
off-diagonal moments. Canonization in the present manuscript gives only an
error `ε`. This module derives the extra `4 * number_of_rows * ε` term from
the actual approximate moment hypotheses and mutual independence of whole
row vectors. The test variable need not be independent of those rows.
-/

@[expose] public section

open scoped BigOperators
open UniformTuran.Probability UniformTuran.Probability.FinLaw

namespace GeneralUniformTuran
namespace FiniteProbability

noncomputable section

def scalarAverage {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, f i

theorem scalarAverage_const {n : ℕ} (hn : 0 < n) (a : ℝ) :
    scalarAverage (fun _ : Fin n => a) = a := by
  simp only [scalarAverage, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp

theorem scalarAverage_mono {n : ℕ} {f g : Fin n → ℝ}
    (h : ∀ i, f i ≤ g i) : scalarAverage f ≤ scalarAverage g := by
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem scalarAverage_mem_Icc {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ)
    (h : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) : scalarAverage f ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · simpa only [scalarAverage_const hn] using
      (scalarAverage_mono (fun i => (h i).1))
  · simpa only [scalarAverage_const hn] using
      (scalarAverage_mono (fun i => (h i).2))

theorem abs_scalarAverage_sub_le {n : ℕ} (hn : 0 < n)
    (f g : Fin n → ℝ) {ε : ℝ} (h : ∀ i, |f i - g i| ≤ ε) :
    |scalarAverage f - scalarAverage g| ≤ ε := by
  have heq : scalarAverage f - scalarAverage g =
      (n : ℝ)⁻¹ * ∑ i, (f i - g i) := by
    simp only [scalarAverage, Finset.sum_sub_distrib, mul_sub]
  rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ε := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun i _ => h i))
    _ = ε := scalarAverage_const hn ε

theorem abs_scalarAverage_sub_const_le {n : ℕ} (hn : 0 < n)
    (f : Fin n → ℝ) {a ε : ℝ} (h : ∀ i, |f i - a| ≤ ε) :
    |scalarAverage f - a| ≤ ε := by
  simpa only [scalarAverage_const hn] using abs_scalarAverage_sub_le hn f (fun _ => a) h

/-- Products of numbers in `[0,1]` accumulate at most the sum of their errors. -/
theorem abs_prod_sub_prod_le_card_mul {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1)
    (herr : ∀ i, |f i - g i| ≤ ε) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hfa : |f a| ≤ 1 := by rw [abs_of_nonneg (hf a).1]; exact (hf a).2
      have hgs : |∏ i ∈ s, g i| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hg i).1))]
        exact Finset.prod_le_one₀ (fun i _ => (hg i).1) (fun i _ => (hg i).2)
      calc
        _ = |f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) +
              (f a - g a) * ∏ i ∈ s, g i| := by congr 1; ring
        _ ≤ |f a| * |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| +
              |f a - g a| * |∏ i ∈ s, g i| := by
          simpa only [abs_mul] using abs_add_le
            (f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i))
            ((f a - g a) * ∏ i ∈ s, g i)
        _ ≤ 1 * (s.card * ε) + ε * 1 := by gcongr; exact herr a
        _ = _ := by push_cast; ring

def modelMoment {n : ℕ} (a c : ℝ) (t u : Fin n) : ℝ :=
  if t = u then a else c

def modelAverageMoment (n : ℕ) (a c : ℝ) : ℝ := c + (a - c) / n

theorem scalarAverage_modelMoment {n : ℕ} (hn : 0 < n)
    (a c : ℝ) (t : Fin n) :
    scalarAverage (modelMoment a c t) = modelAverageMoment n a c := by
  have hs : (∑ u : Fin n, if t = u then a else c) = a + ((n : ℝ) - 1) * c := by
    calc
      _ = ∑ u : Fin n, (c + if t = u then a - c else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        split_ifs <;> ring
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  simp only [scalarAverage, modelMoment, hs, modelAverageMoment]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp
  ring

theorem modelAverageMoment_mem_Icc {n : ℕ} (hn : 0 < n) {a c : ℝ}
    (hc0 : 0 ≤ c) (hca : c ≤ a) (ha1 : a ≤ 1) :
    modelAverageMoment n a c ∈ Set.Icc (0 : ℝ) 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiv0 : 0 ≤ (a - c) / n := div_nonneg (sub_nonneg.mpr hca) hnpos.le
  have hdiv : (a - c) / n ≤ a - c := by
    apply (div_le_iff₀ hnpos).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr hn1)]
  constructor <;> dsimp [modelAverageMoment] <;> linarith

variable {Ω : Type*} [Fintype Ω] (μ : FinLaw Ω) {n : ℕ}

def ApproximateSecondMomentPattern (X : Fin n → Ω → ℝ) (a c ε : ℝ) : Prop :=
  ∀ t u, |μ.expect (fun ω => X t ω * X u ω) - modelMoment a c t u| ≤ ε

theorem expect_entry_mul_average_approx (hn : 0 < n) (X : Fin n → Ω → ℝ)
    {a c ε : ℝ} (h : ApproximateSecondMomentPattern μ X a c ε) (t : Fin n) :
    |μ.expect (fun ω => X t ω * average X ω) - modelAverageMoment n a c| ≤ ε := by
  rw [μ.expect_mul_average]
  change |scalarAverage (fun u => μ.expect (fun ω => X t ω * X u ω)) -
    modelAverageMoment n a c| ≤ ε
  rw [← scalarAverage_modelMoment hn a c t]
  exact abs_scalarAverage_sub_le hn _ _ (h t)

theorem expect_average_sq_approx (hn : 0 < n) (X : Fin n → Ω → ℝ)
    {a c ε : ℝ} (h : ApproximateSecondMomentPattern μ X a c ε) :
    |μ.expect (fun ω => average X ω ^ 2) - modelAverageMoment n a c| ≤ ε := by
  simp only [pow_two]
  rw [μ.expect_average_mul]
  exact abs_scalarAverage_sub_const_le hn _
    (fun t => expect_entry_mul_average_approx μ hn X h t)

section Rows

variable {ι : Type*} [Fintype ι]

omit [Fintype Ω] in
theorem average_mem_Icc (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hX : ∀ t ω, X t ω ∈ Set.Icc (0 : ℝ) 1) (ω : Ω) :
    average X ω ∈ Set.Icc (0 : ℝ) 1 :=
  scalarAverage_mem_Icc hn _ (fun t => hX t ω)

theorem expect_mul_mem_Icc (X Y : Ω → ℝ)
    (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hY : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.expect (fun ω => X ω * Y ω) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact μ.expect_nonneg (fun ω => mul_nonneg (hX ω).1 (hY ω).1)
  · apply μ.expect_le_const
    intro ω
    calc
      _ ≤ 1 * 1 := mul_le_mul (hX ω).2 (hY ω).2 (hY ω).1 (by norm_num)
      _ = _ := by ring

theorem approximateSecondMomentPattern_prod
    (Y : ι → Fin n → Ω → ℝ) {a c : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hInd : μ.Independent (fun s ω => fun t => Y s t ω))
    (hY : ∀ s t ω, Y s t ω ∈ Set.Icc (0 : ℝ) 1)
    (hMom : ∀ s, ApproximateSecondMomentPattern μ (Y s) (a s) (c s) ε)
    (hc0 : ∀ s, 0 ≤ c s) (hca : ∀ s, c s ≤ a s) (ha1 : ∀ s, a s ≤ 1) :
    ApproximateSecondMomentPattern μ (fun t ω => ∏ s, Y s t ω)
      (∏ s, a s) (∏ s, c s) (Fintype.card ι * ε) := by
  classical
  intro t u
  have hfactor : μ.expect (fun ω => (∏ s, Y s t ω) * ∏ s, Y s u ω) =
      ∏ s, μ.expect (fun ω => Y s t ω * Y s u ω) := by
    calc
      _ = μ.expect (fun ω => ∏ s, Y s t ω * Y s u ω) :=
        μ.expect_congr (fun _ => Finset.prod_mul_distrib.symm)
      _ = _ := hInd (fun _ row => row t * row u)
  have hmodel : modelMoment (∏ s, a s) (∏ s, c s) t u =
      ∏ s, modelMoment (a s) (c s) t u := by
    by_cases htu : t = u <;> simp [modelMoment, htu]
  have hmodelrange (s : ι) : modelMoment (a s) (c s) t u ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases htu : t = u
    · simpa only [modelMoment, ite_eq_left htu] using
        (show a s ∈ Set.Icc (0 : ℝ) 1 from ⟨(hc0 s).trans (hca s), ha1 s⟩)
    · simpa only [modelMoment, ite_eq_right htu] using
        (show c s ∈ Set.Icc (0 : ℝ) 1 from ⟨hc0 s, (hca s).trans (ha1 s)⟩)
  rw [hfactor, hmodel]
  simpa only [Finset.card_univ] using abs_prod_sub_prod_le_card_mul Finset.univ _ _ hε
    (fun s => expect_mul_mem_Icc μ _ _ (hY s t) (hY s u))
    hmodelrange (fun s => hMom s t u)

theorem expect_diagonalAverage_sq_approx (hn : 0 < n)
    (Y : ι → Fin n → Ω → ℝ) {a c : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hInd : μ.Independent (fun s ω => fun t => Y s t ω))
    (hY : ∀ s t ω, Y s t ω ∈ Set.Icc (0 : ℝ) 1)
    (hMom : ∀ s, ApproximateSecondMomentPattern μ (Y s) (a s) (c s) ε)
    (hc0 : ∀ s, 0 ≤ c s) (hca : ∀ s, c s ≤ a s) (ha1 : ∀ s, a s ≤ 1) :
    |μ.expect (fun ω => diagonalAverage Y ω ^ 2) -
      modelAverageMoment n (∏ s, a s) (∏ s, c s)| ≤ Fintype.card ι * ε :=
  expect_average_sq_approx μ hn _
    (approximateSecondMomentPattern_prod μ Y hε hInd hY hMom hc0 hca ha1)

theorem expect_productAverage_sq_approx (hn : 0 < n)
    (Y : ι → Fin n → Ω → ℝ) {a c : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hInd : μ.Independent (fun s ω => fun t => Y s t ω))
    (hY : ∀ s t ω, Y s t ω ∈ Set.Icc (0 : ℝ) 1)
    (hMom : ∀ s, ApproximateSecondMomentPattern μ (Y s) (a s) (c s) ε)
    (hc0 : ∀ s, 0 ≤ c s) (hca : ∀ s, c s ≤ a s) (ha1 : ∀ s, a s ≤ 1) :
    |μ.expect (fun ω => productAverage Y ω ^ 2) -
      ∏ s, modelAverageMoment n (a s) (c s)| ≤ Fintype.card ι * ε := by
  have hfactor : μ.expect (fun ω => productAverage Y ω ^ 2) =
      ∏ s, μ.expect (fun ω => average (Y s) ω ^ 2) := by
    calc
      _ = μ.expect (fun ω => ∏ s, average (Y s) ω ^ 2) :=
        μ.expect_congr (fun _ => by simp only [productAverage, Finset.prod_pow])
      _ = _ := hInd (fun _ row => ((n : ℝ)⁻¹ * ∑ t, row t) ^ 2)
  rw [hfactor]
  have hbound (s : ι) : μ.expect (fun ω => average (Y s) ω ^ 2) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [pow_two] using expect_mul_mem_Icc μ _ _
      (average_mem_Icc hn (Y s) (hY s)) (average_mem_Icc hn (Y s) (hY s))
  simpa only [Finset.card_univ] using abs_prod_sub_prod_le_card_mul Finset.univ _ _ hε
    hbound (fun s => modelAverageMoment_mem_Icc hn (hc0 s) (hca s) (ha1 s))
    (fun s => expect_average_sq_approx μ hn (Y s) (hMom s))

theorem expect_diagonalAverage_mul_productAverage_approx (hn : 0 < n)
    (Y : ι → Fin n → Ω → ℝ) {a c : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hInd : μ.Independent (fun s ω => fun t => Y s t ω))
    (hY : ∀ s t ω, Y s t ω ∈ Set.Icc (0 : ℝ) 1)
    (hMom : ∀ s, ApproximateSecondMomentPattern μ (Y s) (a s) (c s) ε)
    (hc0 : ∀ s, 0 ≤ c s) (hca : ∀ s, c s ≤ a s) (ha1 : ∀ s, a s ≤ 1) :
    |μ.expect (fun ω => diagonalAverage Y ω * productAverage Y ω) -
      ∏ s, modelAverageMoment n (a s) (c s)| ≤ Fintype.card ι * ε := by
  have hentry (t : Fin n) :
      μ.expect (fun ω => (∏ s, Y s t ω) * productAverage Y ω) =
        ∏ s, μ.expect (fun ω => Y s t ω * average (Y s) ω) := by
    calc
      _ = μ.expect (fun ω => ∏ s, Y s t ω * average (Y s) ω) :=
        μ.expect_congr (fun _ => Finset.prod_mul_distrib.symm)
      _ = _ := hInd (fun _ row => row t * ((n : ℝ)⁻¹ * ∑ u, row u))
  unfold diagonalAverage
  rw [μ.expect_average_mul]
  simp_rw [hentry]
  apply abs_scalarAverage_sub_const_le hn
  intro t
  simpa only [Finset.card_univ] using abs_prod_sub_prod_le_card_mul Finset.univ _ _ hε
    (fun s => expect_mul_mem_Icc μ _ _ (hY s t) (average_mem_Icc hn (Y s) (hY s)))
    (fun s => modelAverageMoment_mem_Icc hn (hc0 s) (hca s) (ha1 s))
    (fun s => expect_entry_mul_average_approx μ hn (Y s) (hMom s) t)

/-- The approximate second-moment bound used to identify split vertices.
Its independence hypothesis concerns entire rows, not just pairs of entries. -/
theorem diagonal_product_average_sq_sub_le_approx (hn : 0 < n)
    (Y : ι → Fin n → Ω → ℝ) {a c : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hInd : μ.Independent (fun s ω => fun t => Y s t ω))
    (hY : ∀ s t ω, Y s t ω ∈ Set.Icc (0 : ℝ) 1)
    (hMom : ∀ s, ApproximateSecondMomentPattern μ (Y s) (a s) (c s) ε)
    (hc0 : ∀ s, 0 ≤ c s) (hca : ∀ s, c s ≤ a s) (ha1 : ∀ s, a s ≤ 1) :
    μ.expect (fun ω => (diagonalAverage Y ω - productAverage Y ω) ^ 2) ≤
      1 / n + 4 * Fintype.card ι * ε := by
  have hU := (abs_le.mp (expect_diagonalAverage_sq_approx μ hn Y hε hInd hY hMom hc0 hca ha1)).2
  have hV := (abs_le.mp (expect_productAverage_sq_approx μ hn Y hε hInd hY hMom hc0 hca ha1)).2
  have hUV := (abs_le.mp (expect_diagonalAverage_mul_productAverage_approx
    μ hn Y hε hInd hY hMom hc0 hca ha1)).1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hprod0 : 0 ≤ ∏ s, c s := Finset.prod_nonneg (fun s _ => hc0 s)
  have hprod1 : (∏ s, a s) ≤ 1 :=
    Finset.prod_le_one₀ (fun s _ => (hc0 s).trans (hca s)) (fun s _ => ha1 s)
  have hprod : (∏ s, c s) ≤ ∏ s, modelAverageMoment n (a s) (c s) := by
    apply Finset.prod_le_prod₀ (fun s _ => hc0 s)
    intro s _
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hca s)) hn0)
  have hfrac : ((∏ s, a s) - ∏ s, c s) / (n : ℝ) ≤ 1 / n := by
    apply div_le_div_of_nonneg_right _ hn0
    linarith
  have hmodel : modelAverageMoment n (∏ s, a s) (∏ s, c s) -
      (∏ s, modelAverageMoment n (a s) (c s)) ≤ 1 / n := by
    dsimp only [modelAverageMoment]
    dsimp only [modelAverageMoment] at hprod
    linarith
  rw [μ.expect_sq_sub]
  linarith

/-- Inverse splitting with an arbitrary correlated `[0,1]`-valued test. -/
theorem diagonal_product_average_test_abs_le_approx (hn : 0 < n)
    (Y : ι → Fin n → Ω → ℝ) {a c : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hInd : μ.Independent (fun s ω => fun t => Y s t ω))
    (hY : ∀ s t ω, Y s t ω ∈ Set.Icc (0 : ℝ) 1)
    (hMom : ∀ s, ApproximateSecondMomentPattern μ (Y s) (a s) (c s) ε)
    (hc0 : ∀ s, 0 ≤ c s) (hca : ∀ s, c s ≤ a s) (ha1 : ∀ s, a s ≤ 1)
    (Z : Ω → ℝ) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1) :
    |μ.expect (fun ω => Z ω * diagonalAverage Y ω) -
      μ.expect (fun ω => Z ω * productAverage Y ω)| ≤
        Real.sqrt (1 / n + 4 * Fintype.card ι * ε) := by
  apply Real.abs_le_sqrt
  calc
    _ = (μ.expect (fun ω => Z ω * (diagonalAverage Y ω - productAverage Y ω))) ^ 2 := by
      simp_rw [mul_sub]
      rw [μ.expect_sub]
    _ ≤ μ.expect (fun ω => (diagonalAverage Y ω - productAverage Y ω) ^ 2) :=
      μ.expect_mul_sq_le_expect_sq Z _ hZ0 hZ1
    _ ≤ _ := diagonal_product_average_sq_sub_le_approx μ hn Y hε hInd hY hMom hc0 hca ha1

end Rows

end
end FiniteProbability
end GeneralUniformTuran
