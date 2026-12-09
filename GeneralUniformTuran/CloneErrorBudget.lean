/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.InverseSplittingStep

/-!
# Uniform numerical parameters for the inverse-splitting iteration

Choose the number of clones and the canonization error before constructing
the canonizing host or receiving a law. The initial canonization loss and all
vertex-merging losses together consume less than half the positive starting
constant. The proof uses an explicit small scale and the Archimedean property.
-/

@[expose] public section

namespace GeneralUniformTuran.CloneErrorBudget

noncomputable section

/-- A sufficiently large clone count controls both collision and variance terms. -/
theorem exists_clone_count (r : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ M : ℕ, max r 2 ≤ M ∧
      (r : ℝ) ^ 2 / M ≤ b ∧ 1 / (M : ℝ) ≤ b ^ 2 / 4 := by
  obtain ⟨M, hM⟩ := exists_nat_gt
    (max ((max r 2 : ℕ) : ℝ) (max ((r : ℝ) ^ 2 / b) (4 / b ^ 2)))
  have hlarge : ((max r 2 : ℕ) : ℝ) ≤ M := (le_max_left _ _).trans hM.le
  have hMnat : max r 2 ≤ M := by exact_mod_cast hlarge
  have hMpos : (0 : ℝ) < M := by
    have htwo : 2 ≤ M := (le_max_right r 2).trans hMnat
    exact_mod_cast (show 0 < M by omega)
  have hrb : (r : ℝ) ^ 2 / b ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hM.le)
  have hbb : 4 / b ^ 2 ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hM.le)
  refine ⟨M, hMnat, ?_, ?_⟩
  · apply (div_le_iff₀ hMpos).mpr
    have h := (div_le_iff₀ hb).mp hrb
    nlinarith
  · apply (div_le_iff₀ hMpos).mpr
    have h := (div_le_iff₀ (sq_pos_of_pos hb)).mp hbb
    nlinarith

/-- A positive mesh error simultaneously controls its direct and variance losses. -/
theorem exists_mesh_error (r : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ b ∧ 4 * r * ε ≤ b ^ 2 / 4 := by
  let ε := min b (b ^ 2 / (16 * ((r : ℝ) + 1)))
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hden : 0 < 16 * ((r : ℝ) + 1) := by positivity
  have hε : 0 < ε := lt_min hb (div_pos (sq_pos_of_pos hb) hden)
  refine ⟨ε, hε, min_le_left _ _, ?_⟩
  have hfrac : ε ≤ b ^ 2 / (16 * ((r : ℝ) + 1)) := min_le_right _ _
  have h := (le_div_iff₀ hden).mp hfrac
  nlinarith

/-- Actual parameters, fixed independently of every host and probability law,
leave more than half the initial positive bound after all `n` merge steps. -/
theorem exists_parameters (n r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, max r 2 ≤ M ∧ ∃ ε : ℝ, 0 < ε ∧
      δ / 2 < δ - ε - (n : ℝ) *
        ((r : ℝ) ^ 2 / M + Real.sqrt (1 / (M : ℝ) + 4 * r * ε) + ε) := by
  let b := δ / (8 * ((n : ℝ) + 1))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb : 0 < b := div_pos hδ (by positivity)
  have hscale : 8 * ((n : ℝ) + 1) * b = δ := by
    dsimp [b]
    field_simp
  obtain ⟨M, hM, hcollision, hvariance⟩ := exists_clone_count r hb
  obtain ⟨ε, hε, hεb, hεvariance⟩ := exists_mesh_error r hb
  have hsqrt : Real.sqrt (1 / (M : ℝ) + 4 * r * ε) ≤ b := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hb.le, ?_⟩
    nlinarith [sq_nonneg b]
  have hsum : (r : ℝ) ^ 2 / M + Real.sqrt (1 / (M : ℝ) + 4 * r * ε) + ε ≤ 3 * b := by
    linarith
  have htotal := mul_le_mul_of_nonneg_left hsum hn0
  refine ⟨M, hM, ε, hε, ?_⟩
  nlinarith [mul_nonneg hn0 hb.le]

end

end GeneralUniformTuran.CloneErrorBudget
