/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import UniformTuran.Probability.FiniteProducts

/-!
# Exact extension from indicator tests to bounded weighted tests

Independent Bernoulli membership choices express a product of `[0,1]`-valued
test functions as an average of actual indicator tests. The evaluation maps
may overlap or be arbitrarily correlated; independence is used only in the
auxiliary rounding bits. This supplies the weighted form of the manuscript's
face discrepancy estimate without any measure-theoretic integration input.

The finite-rounding argument is adapted to the pinned `FinLaw` API from
`SingletonTransfer.Weighted.FiniteRounding`, inspected at revision
`eb5aa7f860634f80ce1423f0cb63e97fb1649d19`. No new build dependency is needed.
-/

@[expose] public section

namespace GeneralUniformTuran.WeightedTests

open UniformTuran.Probability
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A Bernoulli membership bit, including the boundary probabilities. -/
def bernoulliLaw (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : FinLaw Bool where
  weight b := if b then p else 1 - p
  weight_nonneg := by
    intro b
    cases b
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  weight_sum := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    ring

@[simp] theorem expect_bernoulli_indicator (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliLaw p hp).expect (fun b => if b = true then (1 : ℝ) else 0) = p := by
  simp [FinLaw.expect, bernoulliLaw]

variable {J : Type*} {X : J → Type*} [Fintype J] [∀ i, Fintype (X i)]

/-- Every membership bit of every boundary relation is sampled independently. -/
def roundingLaw (g : ∀ i, X i → ℝ) (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1) :
    FinLaw (∀ i, X i → Bool) :=
  FinLaw.pi (fun i => FinLaw.pi (fun x => bernoulliLaw (g i x) (hg i x)))

def roundedRelations (σ : ∀ i, X i → Bool) : ∀ i, Finset (X i) :=
  fun i => Finset.univ.filter (fun x => σ i x = true)

/-- The exact pointwise rounding identity, without conditions on how the
coordinates `x i` were obtained. -/
theorem expect_rounded_product (g : ∀ i, X i → ℝ)
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1) (x : ∀ i, X i) :
    (roundingLaw g hg).expect (fun σ =>
      ∏ i, if x i ∈ roundedRelations σ i then (1 : ℝ) else 0) = ∏ i, g i (x i) := by
  simp only [roundedRelations, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [roundingLaw, FinLaw.expect_pi_prod
    (fun i => FinLaw.pi (fun y => bernoulliLaw (g i y) (hg i y)))
    (fun i (σ : X i → Bool) => if σ (x i) = true then (1 : ℝ) else 0)]
  apply Finset.prod_congr rfl
  intro i _
  rw [FinLaw.expect_pi_eval (fun y => bernoulliLaw (g i y) (hg i y))
    (x i) (fun b => if b = true then (1 : ℝ) else 0)]
  exact expect_bernoulli_indicator (g i (x i)) (hg i (x i))

/-- A finite weighted test sum is an actual finite probability average of
indicator-relation test sums. -/
theorem sum_product_eq_expect_indicator {Ω : Type*} (s : Finset Ω) (f : Ω → ℝ)
    (evaluate : ∀ i, Ω → X i) (g : ∀ i, X i → ℝ)
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ ω ∈ s, f ω * ∏ i, g i (evaluate i ω)) =
      (roundingLaw g hg).expect (fun σ =>
        ∑ ω ∈ s, f ω * ∏ i,
          if evaluate i ω ∈ roundedRelations σ i then (1 : ℝ) else 0) := by
  rw [FinLaw.expect_finset_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [FinLaw.expect_const_mul, expect_rounded_product]

/-- Every bound valid simultaneously for indicator relations holds with the
same error for arbitrary `[0,1]`-valued factors on those domains. -/
theorem abs_sum_product_le_of_indicator {Ω : Type*}
    (s : Finset Ω) (f : Ω → ℝ) (evaluate : ∀ i, Ω → X i) {ε : ℝ}
    (hbound : ∀ R : ∀ i, Finset (X i),
      |∑ ω ∈ s, f ω * ∏ i, if evaluate i ω ∈ R i then (1 : ℝ) else 0| ≤ ε)
    (g : ∀ i, X i → ℝ) (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1) :
    |∑ ω ∈ s, f ω * ∏ i, g i (evaluate i ω)| ≤ ε := by
  rw [sum_product_eq_expect_indicator s f evaluate g hg]
  apply abs_le.mpr
  constructor
  · apply FinLaw.const_le_expect
    intro σ
    exact (abs_le.mp (hbound (roundedRelations σ))).1
  · apply FinLaw.expect_le_const
    intro σ
    exact (abs_le.mp (hbound (roundedRelations σ))).2

end
end GeneralUniformTuran.WeightedTests
