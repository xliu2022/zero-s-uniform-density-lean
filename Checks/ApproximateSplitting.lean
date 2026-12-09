module

import GeneralUniformTuran.ApproximateSplitting

/-! The splitting conclusion is checked against an independently expanded
statement. In particular, joint row independence, the approximate moments,
and the allowed dependence of the test variable are visible here. -/

open scoped BigOperators
open UniformTuran.Probability UniformTuran.Probability.FinLaw
open GeneralUniformTuran.FiniteProbability

example {Ω ι : Type*} [Fintype Ω] [Fintype ι] {M : ℕ} (hM : 0 < M)
    (μ : FinLaw Ω) (Y : ι → Fin M → Ω → ℝ) (a c : ι → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hInd : ∀ f : ι → (Fin M → ℝ) → ℝ,
      μ.expect (fun ω => ∏ i, f i (fun t => Y i t ω)) =
        ∏ i, μ.expect (fun ω => f i (fun t => Y i t ω)))
    (hY : ∀ i t ω, 0 ≤ Y i t ω ∧ Y i t ω ≤ 1)
    (hMom : ∀ i t u,
      |μ.expect (fun ω => Y i t ω * Y i u ω) -
        (if t = u then a i else c i)| ≤ ε)
    (hc : ∀ i, 0 ≤ c i) (hca : ∀ i, c i ≤ a i) (ha : ∀ i, a i ≤ 1)
    (Z : Ω → ℝ) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1) :
    |μ.expect (fun ω => Z ω * ((M : ℝ)⁻¹ * ∑ t, ∏ i, Y i t ω)) -
      μ.expect (fun ω => Z ω * ∏ i, ((M : ℝ)⁻¹ * ∑ t, Y i t ω))| ≤
        Real.sqrt (1 / M + 4 * Fintype.card ι * ε) := by
  exact diagonal_product_average_test_abs_le_approx μ hM Y hε hInd hY hMom hc hca ha Z hZ0 hZ1
