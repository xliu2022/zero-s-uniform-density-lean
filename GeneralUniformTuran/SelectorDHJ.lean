/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import DensityHalesJewett.Main
public import UniformTuran.Probability.Concentration

/-!
# A fixed combinatorial line in a random word set

For every positive marginal lower bound, density Hales--Jewett supplies a
dimension and a positive probability lower bound, independently of the finite
probability space. Every random subset of the word space with those marginals
then contains one fixed combinatorial line with at least that probability.
The word events may have arbitrary dependence.

This is the probabilistic step of the consecutive-position selector. The proof
uses the actual density Hales--Jewett theorem, a first-moment estimate, and a
finite union bound over all nontrivial combinatorial lines.
-/

@[expose] public section

namespace GeneralUniformTuran.SelectorDHJ

open Finset Combinatorics UniformTuran.Probability
open scoped BigOperators

noncomputable section

/-- The proved density Hales--Jewett bound at density `ρ / 2`. -/
def dimension (a : ℕ) (ρ : ℝ) : ℕ :=
  ack (4 * a) (a + ⌈1 / (ρ / 2)⌉₊)

theorem dimension_pos (a : ℕ) (ρ : ℝ) : 0 < dimension a ρ :=
  ack_pos _ _

/-- A bound uniform in the probability space and in all dependence between words. -/
def lineProbability (a m : ℕ) (ρ : ℝ) : ℝ :=
  ρ / (2 * (a + 1 : ℝ) ^ m)

theorem lineProbability_pos (a m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < lineProbability a m ρ := by
  unfold lineProbability
  positivity

/-- Expected size is the sum of the word marginals. -/
theorem expect_card_eq_sum_prob {T Ω : Type*} [Fintype T] [Fintype Ω]
    (μ : FinLaw Ω) (W : Ω → Finset T) :
    μ.expect (fun ω => ((W ω).card : ℝ)) =
      ∑ t : T, μ.prob (fun ω => t ∈ W ω) := by
  classical
  calc
    _ = μ.expect (fun ω => ∑ t : T, if t ∈ W ω then (1 : ℝ) else 0) := by
      apply μ.expect_congr
      intro ω
      simp
    _ = ∑ t : T, μ.expect (fun ω => if t ∈ W ω then (1 : ℝ) else 0) :=
      μ.expect_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      exact (μ.prob_eq_expect _).symm

/-- Marginal density forces the random set to have density at least `ρ / 2`
with probability at least `ρ / 2`. -/
theorem prob_card_large {T Ω : Type*} [Fintype T] [Nonempty T] [Fintype Ω]
    (μ : FinLaw Ω) (W : Ω → Finset T) {ρ : ℝ} (hρ : 0 < ρ)
    (hmarginal : ∀ t, ρ ≤ μ.prob (fun ω => t ∈ W ω)) :
    ρ / 2 ≤ μ.prob (fun ω => (ρ / 2) * Fintype.card T ≤ ((W ω).card : ℝ)) := by
  classical
  let M : ℝ := Fintype.card T
  have hM : 0 < M := by
    change 0 < (Fintype.card T : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card T)
  have hlower : ρ * M ≤ μ.expect (fun ω => ((W ω).card : ℝ)) := by
    rw [expect_card_eq_sum_prob]
    calc
      ρ * M = ∑ _t : T, ρ := by simp [M, mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun t _ => hmarginal t)
  let D : Ω → Prop := fun ω => (ρ / 2) * M ≤ ((W ω).card : ℝ)
  have hpoint (ω : Ω) : ((W ω).card : ℝ) ≤
      (ρ / 2) * M + M * (if D ω then 1 else 0) := by
    by_cases hD : D ω
    · simp only [hD, ite_true, mul_one]
      have hcard : ((W ω).card : ℝ) ≤ M := by
        change ((W ω).card : ℝ) ≤ Fintype.card T
        exact_mod_cast (W ω).card_le_univ
      have : 0 ≤ (ρ / 2) * M := by positivity
      linarith
    · simp only [hD, ite_false, mul_zero, add_zero]
      exact le_of_lt (lt_of_not_ge hD)
  have hupper : μ.expect (fun ω => ((W ω).card : ℝ)) ≤
      (ρ / 2) * M + M * μ.prob D := by
    calc
      _ ≤ μ.expect (fun ω => (ρ / 2) * M + M * (if D ω then 1 else 0)) :=
        μ.expect_mono hpoint
      _ = _ := by
        rw [μ.expect_add, μ.expect_const, μ.expect_const_mul, μ.prob_eq_expect]
  change ρ / 2 ≤ μ.prob D
  nlinarith

/-- All nontrivial combinatorial lines form a finite type. -/
@[instance_reducible] def lineFintype (A : Type*) [Fintype A] (m : ℕ) :
    Fintype (Line A (Fin m)) :=
  Fintype.ofInjective (fun l => l.idxFun) (fun _ _ h => Line.ext h)

/-- A line is specified by one letter or the variable symbol at each coordinate. -/
theorem card_lines_le (A : Type*) [Fintype A] (m : ℕ)
    [Fintype (Line A (Fin m))] :
    Fintype.card (Line A (Fin m)) ≤ (Fintype.card A + 1) ^ m := by
  have h := Fintype.card_le_of_injective
    (fun l : Line A (Fin m) => l.idxFun) (fun _ _ h => Line.ext h)
  simpa using h

/-- The fixed-line probability estimate, with the actual DHJ threshold as its
only dimension hypothesis. There is no independence hypothesis. -/
theorem exists_line_probability {A Ω : Type*} [Fintype A] [Nonempty A]
    [Fintype Ω] {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hm : dimension (Fintype.card A) ρ ≤ m)
    (μ : FinLaw Ω) (W : Ω → Finset (Fin m → A))
    (hmarginal : ∀ w, ρ ≤ μ.prob (fun ω => w ∈ W ω)) :
    ∃ l : Line A (Fin m),
      lineProbability (Fintype.card A) m ρ ≤
        μ.prob (fun ω => ∀ a, l a ∈ W ω) := by
  classical
  let : Fintype (Line A (Fin m)) := lineFintype A m
  have hmpos : 0 < m := (dimension_pos _ _).trans_le hm
  let : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
  let P : Line A (Fin m) → Ω → Prop := fun l ω => ∀ a, l a ∈ W ω
  have hdense := prob_card_large μ W hρ hmarginal
  have hline : ρ / 2 ≤ μ.prob (fun ω => ∃ l : Line A (Fin m), P l ω) := by
    apply hdense.trans
    apply μ.prob_mono
    intro ω hω
    apply Line.exists_of_density (by positivity : 0 < ρ / 2) hm (W ω)
    simpa using hω
  have hsum : ρ / 2 ≤ ∑ l : Line A (Fin m), μ.prob (P l) :=
    hline.trans (μ.prob_exists_le_sum P)
  obtain ⟨l, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Line A (Fin m))) (fun l => μ.prob (P l))
    Finset.univ_nonempty
  have hcard : (Fintype.card (Line A (Fin m)) : ℝ) ≤
      (Fintype.card A + 1 : ℝ) ^ m := by
    exact_mod_cast card_lines_le A m
  have hmaxsum : ∑ l' : Line A (Fin m), μ.prob (P l') ≤
      (Fintype.card A + 1 : ℝ) ^ m * μ.prob (P l) := by
    calc
      _ ≤ ∑ _l' : Line A (Fin m), μ.prob (P l) :=
        Finset.sum_le_sum (fun l' _ => hmax l' (Finset.mem_univ _))
      _ = (Fintype.card (Line A (Fin m)) : ℝ) * μ.prob (P l) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (μ.prob_nonneg _)
  refine ⟨l, ?_⟩
  have hB : 0 < (Fintype.card A + 1 : ℝ) ^ m := by positivity
  unfold lineProbability
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hB)).2
  dsimp [P] at hmaxsum
  nlinarith

/-- Dimension and probability are chosen before the finite probability space and
the random word set. In particular, the conclusion is uniform over all laws. -/
theorem exists_uniform_line_bound (A : Type*) [Fintype A] [Nonempty A]
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Type*} [Fintype Ω] (μ : FinLaw Ω)
        (W : Ω → Finset (Fin m → A)),
        (∀ w, ρ ≤ μ.prob (fun ω => w ∈ W ω)) →
        ∃ l : Line A (Fin m), δ ≤ μ.prob (fun ω => ∀ a, l a ∈ W ω) := by
  refine ⟨dimension (Fintype.card A) ρ, dimension_pos _ _,
    lineProbability (Fintype.card A) (dimension (Fintype.card A) ρ) ρ,
    lineProbability_pos _ _ hρ, ?_⟩
  intro Ω _ μ W hmarginal
  exact exists_line_probability hρ le_rfl μ W hmarginal

end

end GeneralUniformTuran.SelectorDHJ
