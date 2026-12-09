/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.RandomDiscrepancy

/-!
# A palette-independent threshold for conditional slice union bounds

The number of slice tests is a fixed factor times an outside-vertex
polynomial and the omission-test count. For face rank at least two, the
single-slice exponential tail dominates all these factors at a threshold
depending only on the ranks, the fixed factor, and the requested error.
No finite color type, palette, or probability weight occurs in the bound.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette.ConditionalUniformThreshold

open UniformTuran UniformTuran.Probability
open scoped BigOperators

noncomputable section

/-- A generic polynomial-times-omission-tests union bound. The constant `A`
already includes any factor two from a two-sided concentration estimate. -/
theorem polynomial_omission_union_bound_lt_one
    (A : ℝ) (hA : 0 ≤ A) (d k n : ℕ) (hk : 1 ≤ k) (hn : 0 < n) (ζ : ℝ)
    (hlarge : 2 * (A + (d : ℝ) + (k + 1 : ℕ)) < ζ ^ 2 * (n : ℝ)) :
    A * (n : ℝ)^d * (2 : ℝ)^((k + 1) * n^k) *
      Real.exp (-ζ^2 * (n : ℝ)^(k + 1) / 2) < 1 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (1 : ℝ) ≤ (n : ℝ)^k := one_le_pow₀ hN1
  have hNpow : (n : ℝ) ≤ (n : ℝ)^k := by
    simpa using pow_le_pow_right₀ hN1 hk
  have hfactor : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  have hbase : (n : ℝ) ≤ Real.exp ((n : ℝ)^k) := by
    linarith [Real.add_one_le_exp ((n : ℝ)^k)]
  have houtside : (n : ℝ)^d ≤ Real.exp ((d : ℝ) * (n : ℝ)^k) := by
    calc
      _ ≤ (Real.exp ((n : ℝ)^k))^d := pow_le_pow_left₀ hN.le hbase d
      _ = _ := by rw [← Real.exp_nat_mul]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have htests : (2 : ℝ)^((k + 1) * n^k) ≤
      Real.exp ((k + 1 : ℕ) * (n : ℝ)^k) := by
    calc
      _ ≤ (Real.exp 1)^((k + 1) * n^k) := pow_le_pow_left₀ (by norm_num) htwo _
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  calc
    _ ≤ Real.exp A * Real.exp ((d : ℝ) * (n : ℝ)^k) *
        Real.exp ((k + 1 : ℕ) * (n : ℝ)^k) *
          Real.exp (-ζ^2 * (n : ℝ)^(k + 1) / 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      apply mul_le_mul _ htests (by positivity) (by positivity)
      exact mul_le_mul hfactor houtside (by positivity) (Real.exp_nonneg _)
    _ < 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        Real.exp_lt_one_iff, pow_succ (n : ℝ) k]
      have hgap := mul_pos (sub_pos.mpr hlarge) (pow_pos hN k)
      have hmul := mul_le_mul_of_nonneg_left hpow hA
      nlinarith

/-- The slice count with `N` possible faces, all retained-coordinate subsets,
outside assignments, omission tests, and the two signs. -/
theorem conditional_slice_union_bound_lt_one
    (N r q n : ℕ) (hq : 2 ≤ q) (hn : 0 < n) (ζ : ℝ)
    (hlarge : 2 * (2 * (N : ℝ) * 2^N + (r - q : ℕ) + q) < ζ^2 * (n : ℝ)) :
    (N : ℝ) * 2^N * (n : ℝ)^(r - q) * (2 : ℝ)^(q * n^(q - 1)) *
      (2 * Real.exp (-ζ^2 * (n : ℝ)^q / 2)) < 1 := by
  have h := polynomial_omission_union_bound_lt_one (2 * (N : ℝ) * 2^N)
    (by positivity) (r - q) (q - 1) n (by omega) hn ζ
    (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ q)] using hlarge)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h
  convert h using 1
  ring

/-- One uniform order threshold works for every subsequent host order. -/
theorem exists_order_threshold (A : ℝ) (hA : 0 ≤ A) (d k : ℕ) (hk : 1 ≤ k)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀,
      2 * (A + (d : ℝ) + (k + 1 : ℕ)) < ζ^2 * (n : ℝ) ∧
      A * (n : ℝ)^d * (2 : ℝ)^((k + 1) * n^k) *
        Real.exp (-ζ^2 * (n : ℝ)^(k + 1) / 2) < 1 := by
  have hz2 : 0 < ζ^2 := sq_pos_of_pos hζ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (A + (d : ℝ) + (k + 1 : ℕ)) / ζ^2)
  refine ⟨max m 1, by omega, ?_⟩
  intro n hn
  have hmn : m ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)
  have hreal : 2 * (A + (d : ℝ) + (k + 1 : ℕ)) / ζ^2 < (n : ℝ) :=
    hm.trans_le (by exact_mod_cast hmn)
  have hlarge : 2 * (A + (d : ℝ) + (k + 1 : ℕ)) < ζ^2 * (n : ℝ) := by
    have h := (div_lt_iff₀ hz2).mp hreal
    nlinarith
  exact ⟨hlarge, polynomial_omission_union_bound_lt_one A hA d k n hk hnpos ζ hlarge⟩

/-- Arbitrarily large orders obey the same palette-independent quantitative bound. -/
theorem exists_large_order (A : ℝ) (hA : 0 ≤ A) (d k : ℕ) (hk : 1 ≤ k)
    (ζ : ℝ) (hζ : 0 < ζ) (nbase : ℕ) :
    ∃ n ≥ nbase, 0 < n ∧
      2 * (A + (d : ℝ) + (k + 1 : ℕ)) < ζ^2 * (n : ℝ) ∧
      A * (n : ℝ)^d * (2 : ℝ)^((k + 1) * n^k) *
        Real.exp (-ζ^2 * (n : ℝ)^(k + 1) / 2) < 1 := by
  obtain ⟨n₀, hn₀, hwork⟩ := exists_order_threshold A hA d k hk ζ hζ
  exact ⟨max nbase n₀, le_max_left _ _, hn₀.trans_le (le_max_right _ _),
    hwork _ (le_max_right _ _)⟩

/-- The conditional-slice threshold can also enforce that a host contains
the face rank; it is uniform over every later host order. -/
theorem exists_conditional_slice_order_threshold (N r q : ℕ) (hq : 2 ≤ q)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ q ≤ n₀ ∧ ∀ n ≥ n₀,
      2 * (2 * (N : ℝ) * 2^N + (r - q : ℕ) + q) < ζ^2 * (n : ℝ) ∧
      (N : ℝ) * 2^N * (n : ℝ)^(r - q) * (2 : ℝ)^(q * n^(q - 1)) *
        (2 * Real.exp (-ζ^2 * (n : ℝ)^q / 2)) < 1 := by
  obtain ⟨m, hm, hwork⟩ := exists_order_threshold (2 * (N : ℝ) * 2^N)
    (by positivity) (r - q) (q - 1) (by omega) ζ hζ
  refine ⟨max m q, hm.trans_le (le_max_left _ _), le_max_right _ _, ?_⟩
  intro n hn
  have hmn : m ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := hm.trans_le hmn
  have hlarge := (hwork n hmn).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at hlarge
  exact ⟨hlarge, conditional_slice_union_bound_lt_one N r q n hq hnpos ζ hlarge⟩

/-- A cardinal bound and the two-sided slice tails select one positive-weight
sample satisfying every slice simultaneously. -/
theorem exists_pos_forall_of_conditional_slice_tails
    {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : FinLaw Ω) (bad : J → Ω → Prop)
    (N r q n : ℕ) (hq : 2 ≤ q) (hn : 0 < n) (ζ : ℝ)
    (hlarge : 2 * (2 * (N : ℝ) * 2^N + (r - q : ℕ) + q) < ζ^2 * (n : ℝ))
    (hcard : (Fintype.card J : ℝ) ≤
      (N : ℝ) * 2^N * (n : ℝ)^(r - q) * (2 : ℝ)^(q * n^(q - 1)))
    (htail : ∀ j, μ.prob (bad j) ≤ 2 * Real.exp (-ζ^2 * (n : ℝ)^q / 2)) :
    ∃ x, 0 < μ.weight x ∧ ∀ j, ¬bad j x := by
  apply FaceDiscrepancy.exists_pos_forall_of_sum_prob_lt_one
  calc
    (∑ j, μ.prob (bad j)) ≤ ∑ _j : J, 2 * Real.exp (-ζ^2 * (n : ℝ)^q / 2) :=
      Finset.sum_le_sum (fun j _ => htail j)
    _ = (Fintype.card J : ℝ) * (2 * Real.exp (-ζ^2 * (n : ℝ)^q / 2)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (N : ℝ) * 2^N * (n : ℝ)^(r - q) * (2 : ℝ)^(q * n^(q - 1)) *
        (2 * Real.exp (-ζ^2 * (n : ℝ)^q / 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ < 1 := conditional_slice_union_bound_lt_one N r q n hq hn ζ hlarge

end
end GeneralUniformTuran.FinitePalette.ConditionalUniformThreshold
