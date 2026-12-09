/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.ConditionalCounting

/-!
# Whole conditional completion and color-independent replacement

The whole completion probability is a number in `[0,1]`, even when some
prescribed colors have zero weight. Averaging one prescribed coordinate
erases that coordinate exactly. Consequently, telescoping the whole
completion function costs one error per coordinate, without a factor
depending on the number of colors or allowed palette patterns.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette.ConditionalCompletion

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable {ι C Ω : Type*} [Fintype ι] [Fintype C] [Nonempty C]

/-- Averaging a prescribed coordinate gives the exact completion with that
coordinate erased. No positivity assumption on prescribed colors is needed. -/
theorem average_update_eq_erase (P : FinitePalette ι C) (w : C → ℝ)
    (K : Finset ι) (i : ι) (hi : i ∈ K) (a : ι → C) :
    (∑ c, w c * conditionalValue P w K (Function.update a i c)) =
      conditionalValue P w (K.erase i) a := by
  classical
  unfold conditionalValue
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  let R : ℝ := ∏ j ∈ Finset.univ.erase i,
    conditionalCoordinateWeight K a w j (t j)
  have hprod (c : C) :
      (∏ j, conditionalCoordinateWeight K (Function.update a i c) w j (t j)) =
        (if t i = c then (1 : ℝ) else 0) * R := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        conditionalCoordinateWeight K (Function.update a i c) w j (t j)) = R := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp only [conditionalCoordinateWeight, Function.update_of_ne hji]
    rw [hrest]
    simp [conditionalCoordinateWeight, hi]
  have htarget :
      (∏ j, conditionalCoordinateWeight (K.erase i) a w j (t j)) = w (t i) * R := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        conditionalCoordinateWeight (K.erase i) a w j (t j)) = R := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp [conditionalCoordinateWeight, hji]
    rw [hrest]
    simp [conditionalCoordinateWeight]
  simp_rw [hprod, htarget, ← mul_assoc]
  simp

/-- The whole conditional completion is uniformly bounded. -/
theorem update_mem_Icc (P : FinitePalette ι C) (w : C → ℝ)
    (hw : IsProbabilityWeight w) (K : Finset ι) (i : ι) (a : ι → C) (c : C) :
    conditionalValue P w K (Function.update a i c) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨conditionalValue_nonneg P hw.1 K _, conditionalValue_le_one P hw K _⟩

/-- After overriding the distinguished coordinate, only the other
prescribed coordinates of the environment are used. -/
theorem update_congr (P : FinitePalette ι C) (w : C → ℝ)
    (K : Finset ι) (i : ι) {a b : ι → C}
    (hab : ∀ j ∈ K, j ≠ i → a j = b j) (c : C) :
    conditionalValue P w K (Function.update a i c) =
      conditionalValue P w K (Function.update b i c) := by
  classical
  apply conditionalValue_congr
  intro j hj
  by_cases hji : j = i
  · simp [hji]
  · simp only [Function.update_of_ne hji, hab j hj hji]

section Replacement

variable [Fintype Ω]

/-- Finite whole-function telescoping on an arbitrary set of extra
prescribed coordinates. Its constant counts coordinates only. -/
theorem completion_sub_completion_abs_le (P : FinitePalette ι C)
    (w : C → ℝ) (I T : Finset ι) (hIT : Disjoint I T)
    (W : Ω → ℝ) (color : Ω → ι → C) {ε : ℝ}
    (hstep : ∀ K : Finset ι, ∀ i ∈ K, i ∉ I →
      |∑ x, W x * (conditionalValue P w K (color x) -
        ∑ c, w c * conditionalValue P w K (Function.update (color x) i c))| ≤ ε) :
    |(∑ x, W x * conditionalValue P w (I ∪ T) (color x)) -
        ∑ x, W x * conditionalValue P w I (color x)| ≤ (T.card : ℝ) * ε := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
      have hiI : i ∉ I := by
        intro h
        exact Finset.disjoint_left.mp hIT h (Finset.mem_insert_self i T)
      have hIT' : Disjoint I T := hIT.mono_right (Finset.subset_insert i T)
      have hki : i ∈ I ∪ insert i T := Finset.mem_union_right _ (Finset.mem_insert_self i T)
      have herase : (I ∪ insert i T).erase i = I ∪ T := by
        ext j
        by_cases hji : j = i <;> simp [hji, hiI, hi]
      have hs := hstep (I ∪ insert i T) i hki hiI
      simp_rw [average_update_eq_erase P w _ i hki, herase] at hs
      simp_rw [mul_sub, Finset.sum_sub_distrib] at hs
      have ht := ih hIT'
      calc
        _ ≤ |(∑ x, W x * conditionalValue P w (I ∪ insert i T) (color x)) -
              ∑ x, W x * conditionalValue P w (I ∪ T) (color x)| +
            |(∑ x, W x * conditionalValue P w (I ∪ T) (color x)) -
              ∑ x, W x * conditionalValue P w I (color x)| := abs_sub_le _ _ _
        _ ≤ ε + (T.card : ℝ) * ε := add_le_add hs ht
        _ = ((insert i T).card : ℝ) * ε := by rw [Finset.card_insert_of_notMem hi]; push_cast; ring

/-- Color-independent replacement of the acceptance indicator by the
conditional completion on the observed coordinates. -/
theorem acceptance_sub_completion_abs_le (P : FinitePalette ι C)
    (w : C → ℝ) (I : Finset ι) (W : Ω → ℝ) (color : Ω → ι → C) {ε : ℝ}
    (hstep : ∀ K : Finset ι, ∀ i ∈ K, i ∉ I →
      |∑ x, W x * (conditionalValue P w K (color x) -
        ∑ c, w c * conditionalValue P w K (Function.update (color x) i c))| ≤ ε) :
    |(∑ x, W x * (if color x ∈ P.tuples then (1 : ℝ) else 0)) -
        ∑ x, W x * conditionalValue P w I (color x)| ≤ (Iᶜ.card : ℝ) * ε := by
  classical
  simpa only [Finset.union_compl, conditionalValue_univ] using
    completion_sub_completion_abs_le P w I Iᶜ disjoint_compl_right W color hstep

/-- Supported conditional lower bounds and whole-function replacement give
the genuine acceptance count, with no palette-size loss. -/
theorem acceptance_lower_bound (P : FinitePalette ι C)
    (w : C → ℝ) (I : Finset ι) (W : Ω → ℝ) (color : Ω → ι → C) {d ε : ℝ}
    (hW : ∀ x, 0 ≤ W x)
    (hd : ∀ x, d ≤ conditionalValue P w I (color x))
    (hstep : ∀ K : Finset ι, ∀ i ∈ K, i ∉ I →
      |∑ x, W x * (conditionalValue P w K (color x) -
        ∑ c, w c * conditionalValue P w K (Function.update (color x) i c))| ≤ ε) :
    d * (∑ x, W x) - (Iᶜ.card : ℝ) * ε ≤
      ∑ x, W x * (if color x ∈ P.tuples then (1 : ℝ) else 0) := by
  have herr := (abs_le.mp (acceptance_sub_completion_abs_le P w I W color hstep)).1
  have hmean : d * (∑ x, W x) ≤ ∑ x, W x * conditionalValue P w I (color x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => by
      simpa only [mul_comm d] using mul_le_mul_of_nonneg_left (hd x) (hW x))
  linarith

end Replacement
end
end GeneralUniformTuran.FinitePalette.ConditionalCompletion
