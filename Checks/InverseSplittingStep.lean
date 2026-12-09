module

import GeneralUniformTuran.InverseSplittingStep

/-!
# One inverse split with an arbitrary correlated test

The input requires independence of whole row vectors and explicit approximate
moments. Distinct choices receive a bound by hypothesis; the shared-choice
bound is derived with its collision, square-root and canonization losses.
-/

open GeneralUniformTuran.FiniteProbability
open UniformTuran.Probability UniformTuran.Probability.FinLaw
open scoped BigOperators

noncomputable section

example {Ω ι : Type} [Fintype Ω] [Fintype ι] {n : ℕ}
    (μ : FinLaw Ω) (hn : 0 < n) (Y : ι → Fin n → Ω → ℝ) (Z : Ω → ℝ)
    {a c : ι → ℝ} {ε η p : ℝ} (hε : 0 ≤ ε) (hp1 : p ≤ 1)
    (hInd : μ.Independent (fun i ω => fun t => Y i t ω))
    (hY : ∀ i t ω, Y i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1)
    (hMom : ∀ i t u,
      |μ.expect (fun ω => Y i t ω * Y i u ω) - (if t = u then a i else c i)| ≤ ε)
    (hc0 : ∀ i, 0 ≤ c i) (hca : ∀ i, c i ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hlower : ∀ s : ι → Fin n, Function.Injective s →
      p ≤ μ.expect (fun ω => Z ω * ∏ i, Y i (s i) ω))
    (hdiag : ∀ t u : Fin n,
      |μ.expect (fun ω => Z ω * ∏ i, Y i t ω) -
        μ.expect (fun ω => Z ω * ∏ i, Y i u ω)| ≤ η) (t : Fin n) :
    p - (Fintype.card ι : ℝ) ^ 2 / n -
        Real.sqrt (1 / n + 4 * Fintype.card ι * ε) - η ≤
      μ.expect (fun ω => Z ω * ∏ i, Y i t ω) :=
  shared_choice_lower_of_distinct_choices μ hn Y Z hε hp1 hInd hY hZ0 hZ1
    hMom hc0 hca ha1 hlower hdiag t

end
