/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import UniformTuran.Probability.Collisions
public import Mathlib.Data.Fintype.Prod

/-!
# Positive overlap for arbitrary finite families of events

The events need not be independent. Pointwise, if `z` events occur, their
pair intersections occur `z.choose 2` times, and `z - 1 ≤ z.choose 2`.
Taking finite expectations gives a lower bound on the sum of pair overlaps.
A fixed pair attains the average. The number of events and the positive
lower bound can both be fixed before the probability law is supplied.
-/

@[expose] public section

namespace GeneralUniformTuran.IntervalOverlap

open Finset UniformTuran.Probability
open scoped Classical BigOperators

noncomputable section

universe u

/-- Each pair is listed once, in increasing order. -/
def pairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun p => p.1 < p.2)

@[simp] theorem mem_pairs {N : ℕ} {p : Fin N × Fin N} :
    p ∈ pairs N ↔ p.1 < p.2 := by simp [pairs]

@[simp] theorem card_pairs (N : ℕ) : (pairs N).card = N.choose 2 := by
  simpa [pairs] using (Fintype.card_product_filter_lt (α := Fin N))

/-- The pointwise counting inequality, including the case of no occurring event. -/
theorem sub_one_le_choose_two (z : ℕ) : (z : ℝ) - 1 ≤ z.choose 2 := by
  have h : z ≤ 1 + z.choose 2 := by
    cases z with
    | zero => simp
    | succ z =>
      rw [Nat.choose_succ_succ]
      simp only [Nat.choose_one_right]
      omega
  have hr : (z : ℝ) ≤ 1 + (z.choose 2 : ℝ) := by exact_mod_cast h
  linarith

/-- Sum of the occurring pair indicators is exactly the number of pairs of
occurring individual events. -/
theorem sum_pair_indicators (N : ℕ) (E : Fin N → Prop) :
    (∑ p ∈ pairs N, if E p.1 ∧ E p.2 then (1 : ℝ) else 0) =
      ((Finset.univ.filter E).card.choose 2 : ℝ) := by
  rw [Finset.sum_boole]
  have heq : (pairs N).filter (fun p => E p.1 ∧ E p.2) =
      ((Finset.univ.filter E) ×ˢ (Finset.univ.filter E)).filter (fun p => p.1 < p.2) := by
    ext p
    simp only [Finset.mem_filter, mem_pairs, Finset.mem_product, Finset.mem_univ,
      true_and]
    tauto
  rw [heq, Finset.card_product_filter_lt]

variable {Ω : Type u} [Fintype Ω] (μ : FinLaw Ω) {N : ℕ}

/-- The sum of pair intersection probabilities is bounded below without
any assumption on the dependence between the events. -/
theorem sum_pair_prob_ge (E : Fin N → Ω → Prop) :
    (∑ i, μ.prob (E i)) - 1 ≤
      ∑ p ∈ pairs N, μ.prob (fun ω => E p.1 ω ∧ E p.2 ω) := by
  calc
    _ = μ.expect (fun ω => (∑ i, if E i ω then (1 : ℝ) else 0) - 1) := by
      rw [μ.expect_sub, μ.expect_sum, μ.expect_const]
      simp only [← μ.prob_eq_expect]
    _ ≤ μ.expect (fun ω => ∑ p ∈ pairs N,
        if E p.1 ω ∧ E p.2 ω then (1 : ℝ) else 0) := by
      apply μ.expect_mono
      intro ω
      rw [Finset.sum_boole, sum_pair_indicators N (fun i => E i ω)]
      exact sub_one_le_choose_two _
    _ = _ := by
      rw [μ.expect_finset_sum]
      simp only [← μ.prob_eq_expect]

/-- A common marginal lower bound gives the quantitative overlap sum. -/
theorem sum_pair_prob_ge_of_marginal (E : Fin N → Ω → Prop) (δ : ℝ)
    (hE : ∀ i, δ ≤ μ.prob (E i)) :
    (N : ℝ) * δ - 1 ≤ ∑ p ∈ pairs N, μ.prob (fun ω => E p.1 ω ∧ E p.2 ω) := by
  have hs : (N : ℝ) * δ ≤ ∑ i, μ.prob (E i) := by
    calc
      _ = ∑ _ : Fin N, δ := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hE i)
  exact (sub_le_sub_right hs 1).trans (sum_pair_prob_ge μ E)

/-- One fixed increasing pair attains the average overlap lower bound. -/
theorem exists_pair_prob_ge (hN : 2 ≤ N) (E : Fin N → Ω → Prop) (δ : ℝ)
    (hE : ∀ i, δ ≤ μ.prob (E i)) :
    ∃ i j : Fin N, i < j ∧
      ((N : ℝ) * δ - 1) / (N.choose 2 : ℝ) ≤ μ.prob (fun ω => E i ω ∧ E j ω) := by
  have hden : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos hN
  have hpairs : (pairs N).Nonempty := Finset.card_pos.mp (by
    rw [card_pairs]
    exact Nat.choose_pos hN)
  by_contra hnone
  push Not at hnone
  have hlt : (∑ p ∈ pairs N, μ.prob (fun ω => E p.1 ω ∧ E p.2 ω)) <
      ∑ _ ∈ pairs N, ((N : ℝ) * δ - 1) / (N.choose 2 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hpairs (fun p hp => hnone p.1 p.2 (mem_pairs.mp hp))
  have heq : (∑ _ ∈ pairs N, ((N : ℝ) * δ - 1) / (N.choose 2 : ℝ)) =
      (N : ℝ) * δ - 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, card_pairs]
    exact mul_div_cancel₀ _ (ne_of_gt hden)
  rw [heq] at hlt
  exact (not_lt_of_ge (sum_pair_prob_ge_of_marginal μ E δ hE)) hlt

/-- The pair overlap is strictly positive once the sum of the marginal
lower bounds exceeds one. -/
theorem exists_positive_pair (hN : 2 ≤ N) (E : Fin N → Ω → Prop) (δ : ℝ)
    (hδ : 1 < (N : ℝ) * δ) (hE : ∀ i, δ ≤ μ.prob (E i)) :
    ∃ i j : Fin N, i < j ∧
      0 < ((N : ℝ) * δ - 1) / (N.choose 2 : ℝ) ∧
      ((N : ℝ) * δ - 1) / (N.choose 2 : ℝ) ≤ μ.prob (fun ω => E i ω ∧ E j ω) := by
  obtain ⟨i, j, hij, hp⟩ := exists_pair_prob_ge μ hN E δ hE
  refine ⟨i, j, hij, div_pos (sub_pos.mpr hδ) ?_, hp⟩
  exact_mod_cast Nat.choose_pos hN

/-- The replication count and positive probability threshold are chosen
before any law or family of events. -/
theorem exists_uniform_overlap_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ {Ω : Type u} [Fintype Ω] (μ : FinLaw Ω) (E : Fin N → Ω → Prop),
        (∀ i, δ ≤ μ.prob (E i)) →
        ∃ i j : Fin N, i < j ∧ ε ≤ μ.prob (fun ω => E i ω ∧ E j ω) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  let N := max 2 n
  have hN : 2 ≤ N := le_max_left _ _
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast (le_max_right 2 n)
  have hmass : 1 < (N : ℝ) * δ := by
    have h := (div_lt_iff₀ hδ).mp hn
    exact h.trans_le (mul_le_mul_of_nonneg_right hnN hδ.le)
  let ε := ((N : ℝ) * δ - 1) / (N.choose 2 : ℝ)
  refine ⟨N, hN, ε, div_pos (sub_pos.mpr hmass) ?_, ?_⟩
  · exact_mod_cast Nat.choose_pos hN
  · intro Ω _ μ E hE
    exact exists_pair_prob_ge μ hN E δ hE

end

end GeneralUniformTuran.IntervalOverlap
