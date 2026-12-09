/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import UniformTuran.Probability.LawHomogenization

/-!
# Finite meshes for the laws used in colored canonization

The mesh itself is reused from the existing uniform Turán formalization.
Here we record the total variation and bounded-test estimates needed after
colored Ramsey, with a single mesh chosen before any probability law.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredLaw

open UniformTuran UniformTuran.Probability
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Total variation distance for laws on a finite sample space. -/
def variation (μ ν : FinLaw Ω) : ℝ :=
  (∑ x, |μ.weight x - ν.weight x|) / 2

theorem variation_nonneg (μ ν : FinLaw Ω) : 0 ≤ variation μ ν :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)

theorem variation_le_of_weights (μ ν : FinLaw Ω) (δ : ℝ)
    (h : ∀ x, |μ.weight x - ν.weight x| ≤ δ) :
    variation μ ν ≤ (Fintype.card Ω : ℝ) * δ / 2 := by
  unfold variation
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ _ : Ω, δ := Finset.sum_le_sum (fun x _ => h x)
    _ = _ := by simp

/-- Equality of full-vector mesh colors controls every bounded test. -/
theorem test_close_of_mesh_eq {M : ℕ} (hM : 0 < M) (μ ν : FinLaw Ω)
    (h : FinLaw.meshColor M μ = FinLaw.meshColor M ν)
    (g : Ω → ℝ) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    |μ.expect g - ν.expect g| ≤ (Fintype.card Ω : ℝ) / M := by
  have hsum : (∑ x, |g x|) ≤ (Fintype.card Ω : ℝ) := by
    calc
      _ ≤ ∑ _ : Ω, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        rw [abs_of_nonneg (hg x).1]
        exact (hg x).2
      _ = _ := by simp
  calc
    _ ≤ (∑ x, |g x|) * (1 / (M : ℝ)) :=
      FinLaw.abs_expect_sub_le_of_weights μ ν _
        (FinLaw.weights_close_of_meshColor_eq hM μ ν h) g
    _ ≤ (Fintype.card Ω : ℝ) * (1 / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

theorem variation_close_of_mesh_eq {M : ℕ} (hM : 0 < M) (μ ν : FinLaw Ω)
    (h : FinLaw.meshColor M μ = FinLaw.meshColor M ν) :
    variation μ ν ≤ (Fintype.card Ω : ℝ) / M / 2 := by
  simpa only [mul_one_div] using variation_le_of_weights μ ν (1 / (M : ℝ))
    (FinLaw.weights_close_of_meshColor_eq hM μ ν h)

/-- A common finite bound for the number of atoms at every order at most `K`. -/
def atomBudget (r K : ℕ) : ℕ :=
  ∑ q : Fin (K + 1), Fintype.card (Configuration r q.val)

theorem card_configuration_le_atomBudget (r K q : ℕ) (hq : q ≤ K) :
    Fintype.card (Configuration r q) ≤ atomBudget r K := by
  unfold atomBudget
  exact Finset.single_le_sum (f := fun j : Fin (K + 1) =>
    Fintype.card (Configuration r j.val)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (⟨q, by omega⟩ : Fin (K + 1)))

/-- Choose the mesh width independently of the random law and of the host. -/
theorem exists_uniform_mesh (r K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ q, q ≤ K →
      (Fintype.card (Configuration r q) : ℝ) / M ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((atomBudget r K : ℝ) / ε)
  have hMpos : (0 : ℝ) < M :=
    (div_nonneg (Nat.cast_nonneg _) hε.le).trans_lt hM
  refine ⟨M, by exact_mod_cast hMpos, ?_⟩
  intro q hq
  have hc : (Fintype.card (Configuration r q) : ℝ) ≤ atomBudget r K := by
    exact_mod_cast card_configuration_le_atomBudget r K q hq
  apply (div_le_iff₀ hMpos).mpr
  have hbudget := (div_lt_iff₀ hε).mp hM
  nlinarith

end

end GeneralUniformTuran.ColoredLaw
