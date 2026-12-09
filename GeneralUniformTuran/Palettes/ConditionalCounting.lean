/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.ConditionalCapacity
public import UniformTuran.Regularity.Telescoping

/-!
# Finite pattern replacement and conditional completion counts

Replacing the unobserved color indicators in every allowed pattern leaves
the conditional completion value at the actual observed colors. This file
proves the exact finite identities and the accumulated error estimate. The
single-coordinate discrepancies are explicit inputs here and are discharged
by actual face slicing in the random lower-bound application.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette.ConditionalCounting

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable {ι C Ω : Type*} [Fintype ι] [Fintype C] [Nonempty C] [Fintype Ω]

/-- The indicator that a pattern agrees with the actual color at a coordinate. -/
def matchIndicator (actual pattern : ι → C) (i : ι) : ℝ :=
  if pattern i = actual i then 1 else 0

omit [Fintype C] [Nonempty C] in
theorem prod_matchIndicator (actual pattern : ι → C) (I : Finset ι) :
    (∏ i ∈ I, matchIndicator actual pattern i) =
      if ∀ i ∈ I, pattern i = actual i then 1 else 0 := by
  by_cases h : ∀ i ∈ I, pattern i = actual i
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro i hi
    simp only [matchIndicator, ite_eq_left (h i hi)]
  · rw [ite_eq_right h]
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ I, pattern i ≠ actual i := by
      simpa only [not_forall, exists_prop] using h
    exact Finset.prod_eq_zero hi (by simp only [matchIndicator, ite_eq_right hne])

omit [Fintype C] [Nonempty C] in
theorem prod_matchIndicator_univ (actual pattern : ι → C) :
    (∏ i, matchIndicator actual pattern i) = if pattern = actual then 1 else 0 := by
  rw [prod_matchIndicator]
  simp only [Finset.mem_univ, forall_const, funext_iff]

theorem sum_pattern_indicator (P : FinitePalette ι C) (actual : ι → C) :
    (∑ t ∈ P.tuples, ∏ i, matchIndicator actual t i) =
      if actual ∈ P.tuples then 1 else 0 := by
  simp_rw [prod_matchIndicator_univ]
  simp

theorem conditionalValue_eq_sum_patterns (P : FinitePalette ι C)
    (w : C → ℝ) (I : Finset ι) (actual : ι → C) :
    conditionalValue P w I actual =
      ∑ t ∈ P.tuples, (∏ i ∈ Iᶜ, w (t i)) *
        (∏ i ∈ I, matchIndicator actual t i) := by
  rw [conditionalValue_eq]
  apply Finset.sum_congr rfl
  intro t _
  rw [prod_matchIndicator]
  split_ifs <;> simp [Finset.compl_eq_univ_sdiff]

theorem acceptance_sum_eq (P : FinitePalette ι C) (W : Ω → ℝ)
    (color : Ω → ι → C) :
    (∑ x, W x * (if color x ∈ P.tuples then 1 else 0)) =
      ∑ t ∈ P.tuples, ∑ x, W x * ∏ i, matchIndicator (color x) t i := by
  simp_rw [← sum_pattern_indicator P, Finset.mul_sum]
  exact Finset.sum_comm

theorem completion_sum_eq (P : FinitePalette ι C) (w : C → ℝ)
    (I : Finset ι) (W : Ω → ℝ) (color : Ω → ι → C) :
    (∑ x, W x * conditionalValue P w I (color x)) =
      ∑ t ∈ P.tuples, (∏ i ∈ Iᶜ, w (t i)) *
        (∑ x, W x * ∏ i ∈ I, matchIndicator (color x) t i) := by
  simp_rw [conditionalValue_eq_sum_patterns, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [Nonempty C] in
/-- The exact observed/unobserved split, followed by finite telescoping. -/
theorem pattern_replacement (w : C → ℝ) (hw : IsProbabilityWeight w)
    (I : Finset ι) (W : Ω → ℝ) (color : Ω → ι → C) (t : ι → C)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ i ∈ Iᶜ, ∀ T ⊆ Iᶜ.erase i,
      |∑ x, (W x * ∏ j ∈ I, matchIndicator (color x) t j) *
        (matchIndicator (color x) t i - w (t i)) *
          ∏ j ∈ T, matchIndicator (color x) t j| ≤ ε) :
    |(∑ x, W x * ∏ i, matchIndicator (color x) t i) -
      (∏ i ∈ Iᶜ, w (t i)) * (∑ x, W x * ∏ i ∈ I, matchIndicator (color x) t i)| ≤
        (Iᶜ.card : ℝ) * ε := by
  have h := UniformTuran.Regularity.count_prod_discrepancy_le_card
    (fun x => W x * ∏ j ∈ I, matchIndicator (color x) t j)
    (fun i x => matchIndicator (color x) t i) (fun i => w (t i)) Iᶜ hε
    (fun i _ => ⟨hw.1 _, hw.le_one _⟩) hstep
  have heq : (∑ x, (W x * ∏ j ∈ I, matchIndicator (color x) t j) *
      ∏ j ∈ Iᶜ, matchIndicator (color x) t j) =
        ∑ x, W x * ∏ j, matchIndicator (color x) t j := by
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_assoc, Finset.prod_mul_prod_compl]
  rwa [heq] at h

/-- Summing the allowed patterns replaces their unobserved coordinates with
the actual conditional completion probability, with an explicit error. -/
theorem acceptance_sub_completion_abs_le (P : FinitePalette ι C)
    (w : C → ℝ) (hw : IsProbabilityWeight w) (I : Finset ι)
    (W : Ω → ℝ) (color : Ω → ι → C) {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ t ∈ P.tuples, ∀ i ∈ Iᶜ, ∀ T ⊆ Iᶜ.erase i,
      |∑ x, (W x * ∏ j ∈ I, matchIndicator (color x) t j) *
        (matchIndicator (color x) t i - w (t i)) *
          ∏ j ∈ T, matchIndicator (color x) t j| ≤ ε) :
    |(∑ x, W x * (if color x ∈ P.tuples then 1 else 0)) -
        ∑ x, W x * conditionalValue P w I (color x)| ≤
      (P.tuples.card : ℝ) * (Iᶜ.card : ℝ) * ε := by
  rw [acceptance_sum_eq, completion_sum_eq, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ P.tuples, |(∑ x, W x * ∏ i, matchIndicator (color x) t i) -
        (∏ i ∈ Iᶜ, w (t i)) * (∑ x, W x * ∏ i ∈ I, matchIndicator (color x) t i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ P.tuples, (Iᶜ.card : ℝ) * ε :=
      Finset.sum_le_sum (fun t ht => pattern_replacement w hw I W color t hε (hstep t ht))
    _ = _ := by simp [mul_assoc]

/-- Supported completion lower bounds turn the pattern replacement estimate
into the desired lower bound on actual accepted patterns. -/
theorem acceptance_lower_bound (P : FinitePalette ι C)
    (w : C → ℝ) (hw : IsProbabilityWeight w) (I : Finset ι)
    (W : Ω → ℝ) (color : Ω → ι → C) {d ε : ℝ}
    (hW : ∀ x, 0 ≤ W x) (hε : 0 ≤ ε)
    (hd : ∀ x, d ≤ conditionalValue P w I (color x))
    (hstep : ∀ t ∈ P.tuples, ∀ i ∈ Iᶜ, ∀ T ⊆ Iᶜ.erase i,
      |∑ x, (W x * ∏ j ∈ I, matchIndicator (color x) t j) *
        (matchIndicator (color x) t i - w (t i)) *
          ∏ j ∈ T, matchIndicator (color x) t j| ≤ ε) :
    d * (∑ x, W x) - (P.tuples.card : ℝ) * (Iᶜ.card : ℝ) * ε ≤
      ∑ x, W x * (if color x ∈ P.tuples then 1 else 0) := by
  have herror := (abs_le.mp
    (acceptance_sub_completion_abs_le P w hw I W color hε hstep)).1
  have hmean : d * (∑ x, W x) ≤ ∑ x, W x * conditionalValue P w I (color x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    simpa only [mul_comm d] using mul_le_mul_of_nonneg_left (hd x) (hW x)
  linarith

end
end GeneralUniformTuran.FinitePalette.ConditionalCounting
