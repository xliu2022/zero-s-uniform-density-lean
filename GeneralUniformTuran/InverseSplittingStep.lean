/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ApproximateSplitting
public import UniformTuran.Probability.Concentration

/-!
# The quantitative loss in one inverse splitting step

Distinct independent choices of clones have a prescribed success bound.
Discarding collisions costs at most `number_of_rows^2 / number_of_clones`.
The approximate inverse-splitting estimate compares independent choices with
one shared choice. Approximate equality of the diagonal probabilities then
gives the same lower bound for every prescribed shared clone.
-/

@[expose] public section

namespace GeneralUniformTuran.FiniteProbability

open UniformTuran.Probability UniformTuran.Probability.FinLaw
open scoped BigOperators Classical

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {n : ℕ}

omit [Fintype Ω] in
/-- Independent uniform choices of one column in each row realize the product
of row averages, pointwise, without any hypothesis on the random variables. -/
theorem productAverage_eq_expect_choices [Nonempty (Fin n)]
    (Y : ι → Fin n → Ω → ℝ) (ω : Ω) :
    productAverage Y ω = (FinLaw.pi (fun _ : ι => FinLaw.uniform (Fin n))).expect
      (fun s => ∏ i, Y i (s i) ω) := by
  rw [FinLaw.expect_pi_prod (fun _ : ι => FinLaw.uniform (Fin n))
    (fun i t => Y i t ω)]
  simp only [productAverage, FinLaw.expect_uniform, Fintype.card_fin, average]

/-- A positive bound for all distinct clone choices gives a lower bound on
the product average. The collision estimate is deliberately conservative. -/
theorem productAverage_lower_of_distinct_choices (μ : FinLaw Ω) (hn : 0 < n)
    (Y : ι → Fin n → Ω → ℝ) (Z : Ω → ℝ) {p : ℝ}
    (hp1 : p ≤ 1)
    (hY0 : ∀ i t ω, 0 ≤ Y i t ω) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hlower : ∀ s : ι → Fin n, Function.Injective s →
      p ≤ μ.expect (fun ω => Z ω * ∏ i, Y i (s i) ω)) :
    p - (Fintype.card ι : ℝ) ^ 2 / n ≤
      μ.expect (fun ω => Z ω * productAverage Y ω) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ν := FinLaw.pi (fun _ : ι => FinLaw.uniform (Fin n))
  let F : (ι → Fin n) → ℝ := fun s => μ.expect (fun ω => Z ω * ∏ i, Y i (s i) ω)
  have hF0 : ∀ s, 0 ≤ F s := fun s => μ.expect_nonneg (fun ω =>
    mul_nonneg (hZ0 ω) (Finset.prod_nonneg (fun i _ => hY0 i (s i) ω)))
  have hprod : μ.expect (fun ω => Z ω * productAverage Y ω) = ν.expect F := by
    calc
      _ = μ.expect (fun ω => ν.expect (fun s => Z ω * ∏ i, Y i (s i) ω)) := by
        apply μ.expect_congr
        intro ω
        rw [productAverage_eq_expect_choices Y ω, FinLaw.expect_const_mul]
      _ = _ := μ.expect_comm ν _
  have hbad := FinLaw.prob_uniform_pi_not_injective (ι := ι) (C := Fin n)
  have hbad' : ν.prob (fun s => ¬Function.Injective s) ≤
      (Fintype.card ι : ℝ) ^ 2 / n := by simpa using hbad
  have hpoint : ∀ s, p - (if ¬Function.Injective s then (1 : ℝ) else 0) ≤ F s := by
    intro s
    by_cases hs : Function.Injective s
    · simpa [hs] using hlower s hs
    · simpa [hs] using (sub_nonpos.mpr hp1).trans (hF0 s)
  have hbound := ν.expect_mono hpoint
  rw [ν.expect_sub, ν.expect_const, ← FinLaw.prob_eq_expect] at hbound
  rw [hprod]
  linarith

/-- One inverse split, with the test `Z` allowed to depend on all rows.
The conclusion holds for every fixed shared column, not merely one favorable
column or a column selected after sampling. -/
theorem shared_choice_lower_of_distinct_choices (μ : FinLaw Ω) (hn : 0 < n)
    (Y : ι → Fin n → Ω → ℝ) (Z : Ω → ℝ) {a c : ι → ℝ} {ε η p : ℝ}
    (hε : 0 ≤ ε) (hp1 : p ≤ 1)
    (hInd : μ.Independent (fun i ω => fun t => Y i t ω))
    (hY : ∀ i t ω, Y i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1)
    (hMom : ∀ i, ApproximateSecondMomentPattern μ (Y i) (a i) (c i) ε)
    (hc0 : ∀ i, 0 ≤ c i) (hca : ∀ i, c i ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hlower : ∀ s : ι → Fin n, Function.Injective s →
      p ≤ μ.expect (fun ω => Z ω * ∏ i, Y i (s i) ω))
    (hdiag : ∀ t u : Fin n,
      |μ.expect (fun ω => Z ω * ∏ i, Y i t ω) -
        μ.expect (fun ω => Z ω * ∏ i, Y i u ω)| ≤ η) (t : Fin n) :
    p - (Fintype.card ι : ℝ) ^ 2 / n -
        Real.sqrt (1 / n + 4 * Fintype.card ι * ε) - η ≤
      μ.expect (fun ω => Z ω * ∏ i, Y i t ω) := by
  have hprod := productAverage_lower_of_distinct_choices μ hn Y Z hp1
    (fun i t ω => (hY i t ω).1) hZ0 hlower
  have hsplit := (abs_le.mp (diagonal_product_average_test_abs_le_approx μ hn Y hε
    hInd hY hMom hc0 hca ha1 Z hZ0 hZ1)).1
  have havg : |μ.expect (fun ω => Z ω * diagonalAverage Y ω) -
      μ.expect (fun ω => Z ω * ∏ i, Y i t ω)| ≤ η := by
    rw [diagonalAverage, μ.expect_mul_average]
    exact abs_scalarAverage_sub_const_le hn _ (fun u => hdiag u t)
  have hdiag' := (abs_le.mp havg).2
  linarith

end

end GeneralUniformTuran.FiniteProbability
