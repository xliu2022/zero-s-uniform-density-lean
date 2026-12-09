/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.RandomLowerBound
public import GeneralUniformTuran.Palettes.WeightedTests

/-!
# Simultaneous supported face-color discrepancy

An indicator test has one relation on each face obtained by omitting one
position. The sample space of tested tuples is represented by unordered
`(k+1)`-sets, each with its unique increasing enumeration. Thus the discrepancy
sum has exactly the normalization of `ps-eq:discrepancy`.

Independent face colors, finite bounded differences, and a union bound give
actual arbitrarily large colorings satisfying every color/test discrepancy
bound simultaneously. The selected coloring uses only colors of positive
weight, including when the original probability weight lies on the boundary.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette.FaceDiscrepancy

open UniformTuran UniformTuran.Probability
open scoped BigOperators

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
variable {k q n : ℕ}

/-- One indicator relation for each omitted coordinate. -/
abbrev OmissionTests (k n : ℕ) := Fin (k + 1) → Finset (Fin k → Fin n)

/-- The increasing tuple of an actual face, with position `i` omitted. -/
def faceRestriction (e : RSubset (k + 1) n) (i : Fin (k + 1)) : Fin k → Fin n :=
  fun j => e.val.orderEmbOfFin e.property (i.succAbove j)

/-- Actual faces selected by all omission relations. -/
def testEdges (R : OmissionTests k n) : Finset (Finset (Fin n)) :=
  (Finset.univ.filter fun e : RSubset (k + 1) n =>
    ∀ i, faceRestriction e i ∈ R i).image Subtype.val

theorem testEdges_uniform (R : OmissionTests k n) :
    ∀ e ∈ testEdges R, e.card = k + 1 := by
  intro e he
  obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
  exact e'.property

theorem sum_testEdges (R : OmissionTests k n) (f : Finset (Fin n) → ℝ) :
    (∑ s ∈ testEdges R, f s) =
      ∑ e : RSubset (k + 1) n, f e.val *
        ∏ i : Fin (k + 1), if faceRestriction e i ∈ R i then (1 : ℝ) else 0 := by
  unfold testEdges
  rw [Finset.sum_image]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Finset.prod_boole, Finset.mem_univ, forall_const]
    split_ifs <;> simp
  · intro e _ e' _ he
    exact Subtype.ext he

theorem card_omissionTests (k n : ℕ) :
    Fintype.card (OmissionTests k n) = 2 ^ ((k + 1) * n ^ k) := by
  simp [OmissionTests, ← Nat.pow_mul, Nat.mul_comm]

/-- The count of one color in a specified finite set of faces. -/
def colorCount (tests : Finset (Finset (Fin n))) (c : C)
    (color : Finset (Fin n) → C) : ℝ :=
  ∑ e ∈ tests, if color e = c then (1 : ℝ) else 0

/-- The manuscript's centered indicator-test sum, indexed by increasing faces. -/
def discrepancySum (w : C → ℝ) (color : Finset (Fin n) → C)
    (c : C) (R : OmissionTests k n) : ℝ :=
  ∑ e : RSubset (k + 1) n, ((if color e.val = c then (1 : ℝ) else 0) - w c) *
    ∏ i : Fin (k + 1), if faceRestriction e i ∈ R i then (1 : ℝ) else 0

omit [Fintype C] [Nonempty C] in
theorem discrepancySum_eq (w : C → ℝ) (color : Finset (Fin n) → C)
    (c : C) (R : OmissionTests k n) :
    discrepancySum w color c R = colorCount (testEdges R) c color - w c * (testEdges R).card := by
  unfold discrepancySum
  rw [← sum_testEdges R (fun e => (if color e = c then (1 : ℝ) else 0) - w c)]
  simp [colorCount, Finset.sum_sub_distrib, mul_comm]

/-- All colors and all indicator relations satisfy the same error bound. -/
def IndicatorDiscrepancy (w : C → ℝ) (color : Finset (Fin n) → C)
    (k : ℕ) (ζ : ℝ) : Prop :=
  ∀ c : C, ∀ R : OmissionTests k n, |discrepancySum w color c R| ≤ ζ * (n : ℝ) ^ (k + 1)

omit [Nonempty C] in
theorem expected_colorCount (w : C → ℝ) (hw : IsProbabilityWeight w)
    (tests : Finset (Finset (Fin n))) (c : C) :
    (RandomModel.coloringLaw w hw).expect (colorCount tests c) = w c * tests.card := by
  change (RandomModel.coloringLaw w hw).expect
    (fun color => ∑ e ∈ tests, if color e = c then (1 : ℝ) else 0) = _
  rw [FinLaw.expect_finset_sum]
  calc
    _ = ∑ _e ∈ tests, w c := by
      apply Finset.sum_congr rfl
      intro e _
      rw [RandomModel.coloringLaw,
        FinLaw.expect_pi_eval (fun _ : Finset (Fin n) => RandomModel.colorLaw w hw) e
          (fun x => if x = c then (1 : ℝ) else 0)]
      simp [FinLaw.expect, RandomModel.colorLaw]
    _ = _ := by simp [mul_comm]

omit [Fintype C] [Nonempty C] in
theorem colorCount_change_le (tests : Finset (Finset (Fin n))) (c : C)
    (s : Finset (Fin n)) (color color' : Finset (Fin n) → C)
    (h : ∀ t, t ≠ s → color t = color' t) :
    |colorCount tests c color - colorCount tests c color'| ≤
      if s ∈ tests then (1 : ℝ) else 0 := by
  have hpoint (e : Finset (Fin n)) :
      |(if color e = c then (1 : ℝ) else 0) - (if color' e = c then (1 : ℝ) else 0)| ≤
        if e = s then (1 : ℝ) else 0 := by
    by_cases he : e = s
    · simp only [he, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h e he, sub_self, abs_zero, he, ↓reduceIte, le_refl]
  calc
    _ = |∑ e ∈ tests, ((if color e = c then (1 : ℝ) else 0) -
        (if color' e = c then (1 : ℝ) else 0))| := by
      rw [colorCount, colorCount, Finset.sum_sub_distrib]
    _ ≤ ∑ e ∈ tests, |(if color e = c then (1 : ℝ) else 0) -
        (if color' e = c then (1 : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ tests, if e = s then (1 : ℝ) else 0 :=
      Finset.sum_le_sum (fun e _ => hpoint e)
    _ = _ := by simp

omit [Fintype C] [Nonempty C] in
theorem colorCount_boundedDifferences (tests : Finset (Finset (Fin n)))
    (htests : ∀ e ∈ tests, e.card = q) (c : C) :
    FinLaw.BoundedDifferences (colorCount tests c) (paletteChangeBound (Fin n) q q) := by
  intro s color color' h
  apply (colorCount_change_le tests c s color color' h).trans
  by_cases hs : s ∈ tests
  · simp [paletteChangeBound, hs, htests s hs]
  · simpa only [hs, ↓reduceIte] using
      (paletteChangeBound_nonneg (r := q) (q := q) s)

omit [Fintype C] [Nonempty C] in
/-- The same coordinate-change bounds apply to the negative count. -/
theorem neg_colorCount_boundedDifferences (tests : Finset (Finset (Fin n)))
    (htests : ∀ e ∈ tests, e.card = q) (c : C) :
    FinLaw.BoundedDifferences (fun color => -colorCount tests c color)
      (paletteChangeBound (Fin n) q q) := by
  intro s color color' h
  simpa only [neg_sub_neg, abs_sub_comm] using colorCount_boundedDifferences tests htests c s color color' h

omit [DecidableEq C] [Nonempty C] in
/-- A lower tail for any function with single-face change at most one. -/
theorem face_lower_tail (w : C → ℝ) (hw : IsProbabilityWeight w)
    (f : (Finset (Fin n) → C) → ℝ)
    (hf : FinLaw.BoundedDifferences f (paletteChangeBound (Fin n) q q))
    (hn : 0 < n) (hq : q ≤ n) (ζ : ℝ) (hζ : 0 ≤ ζ) :
    (RandomModel.coloringLaw w hw).prob (fun color =>
      ζ * (n : ℝ) ^ q ≤ (RandomModel.coloringLaw w hw).expect f - f color) ≤
      Real.exp (-ζ ^ 2 * (n : ℝ) ^ q / 2) := by
  let S : ℝ := ∑ s : Finset (Fin n), (paletteChangeBound (Fin n) q q s) ^ 2
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : 0 < S := sum_paletteChangeBound_sq_pos (by simpa using hn) (by simpa using hq)
  have hSle : S ≤ (n : ℝ) ^ q := by
    simpa using (sum_paletteChangeBound_sq_le (V := Fin n) (r := q) (q := q))
  have htail := FinLaw.prob_lower_tail_boundedDifferences
    (fun _ : Finset (Fin n) => RandomModel.colorLaw w hw) f (paletteChangeBound (Fin n) q q)
    paletteChangeBound_nonneg hf hS (ζ * (n : ℝ) ^ q) (mul_nonneg hζ (by positivity))
  apply htail.trans
  apply Real.exp_le_exp.mpr
  calc
    -(ζ * (n : ℝ) ^ q) ^ 2 / (2 * S) ≤
        -(ζ * (n : ℝ) ^ q) ^ 2 / (2 * (n : ℝ) ^ q) := by
      rw [neg_div, neg_div]
      apply neg_le_neg
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hSle (by norm_num))
    _ = -ζ ^ 2 * (n : ℝ) ^ q / 2 := by field_simp

/-- Both signs are included so a one-sided tail bound controls absolute error. -/
def signedColorCount (positive : Bool) (tests : Finset (Finset (Fin n))) (c : C)
    (color : Finset (Fin n) → C) : ℝ :=
  if positive then colorCount tests c color else -colorCount tests c color

omit [Fintype C] [Nonempty C] in
theorem signedColorCount_boundedDifferences (positive : Bool)
    (tests : Finset (Finset (Fin n))) (htests : ∀ e ∈ tests, e.card = q) (c : C) :
    FinLaw.BoundedDifferences (signedColorCount positive tests c)
      (paletteChangeBound (Fin n) q q) := by
  cases positive
  · exact neg_colorCount_boundedDifferences tests htests c
  · exact colorCount_boundedDifferences tests htests c

/-- A good point can be selected in the actual support of the finite law. -/
theorem exists_pos_forall_of_sum_prob_lt_one {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : FinLaw Ω) (bad : J → Ω → Prop) (h : ∑ j, μ.prob (bad j) < 1) :
    ∃ x, 0 < μ.weight x ∧ ∀ j, ¬bad j x := by
  classical
  have hz : μ.prob (fun x => μ.weight x = 0) = 0 := by
    unfold FinLaw.prob FinLaw.expect
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : μ.weight x = 0 <;> simp [hx]
  let bad' : Option J → Ω → Prop := fun j =>
    match j with
    | none => fun x => μ.weight x = 0
    | some i => bad i
  have h' : (∑ j : Option J, μ.prob (bad' j)) < 1 := by
    simpa only [Fintype.sum_option, bad', hz, zero_add] using h
  obtain ⟨x, hx⟩ := μ.exists_forall_of_sum_prob_lt_one bad' h'
  have hx0 : μ.weight x ≠ 0 := hx none
  exact ⟨x, lt_of_le_of_ne (μ.weight_nonneg x) (Ne.symm hx0), fun j => hx (some j)⟩

/-- An explicit size condition makes the simultaneous color/test/sign union
bound strict. The palette and its number of allowed tuples do not enter it. -/
theorem discrepancy_union_bound_lt_one (m k n : ℕ) (hn : 0 < n) (ζ : ℝ)
    (hlarge : 2 * (2 * (m : ℝ) + (k + 1 : ℕ)) < ζ ^ 2 * (n : ℝ)) :
    (2 * (m : ℝ)) * (2 : ℝ) ^ ((k + 1) * n ^ k) *
      Real.exp (-ζ ^ 2 * (n : ℝ) ^ (k + 1) / 2) < 1 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ k := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hN1 k
  have hcolor : 2 * (m : ℝ) ≤ Real.exp (2 * (m : ℝ)) := by
    linarith [Real.add_one_le_exp (2 * (m : ℝ))]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have htests : (2 : ℝ) ^ ((k + 1) * n ^ k) ≤
      Real.exp ((k + 1 : ℕ) * (n : ℝ) ^ k) := by
    calc
      _ ≤ (Real.exp 1) ^ ((k + 1) * n ^ k) := pow_le_pow_left₀ (by norm_num) htwo _
      _ = Real.exp (((k + 1) * n ^ k : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; simp
      _ = _ := by simp
  calc
    _ ≤ Real.exp (2 * (m : ℝ)) * Real.exp ((k + 1 : ℕ) * (n : ℝ) ^ k) *
        Real.exp (-ζ ^ 2 * (n : ℝ) ^ (k + 1) / 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact mul_le_mul hcolor htests (by positivity) (Real.exp_nonneg _)
    _ < 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff, pow_succ (n : ℝ) k]
      have hgap := mul_pos (sub_pos.mpr hlarge) (pow_pos hN k)
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
      nlinarith

omit [Nonempty C] in
/-- A finite strict union bound produces a simultaneous discrepancy coloring
that uses only positive-weight colors on every coordinate. -/
theorem exists_supported_indicatorDiscrepancy_of_tail
    (w : C → ℝ) (hw : IsProbabilityWeight w) (hn : 0 < n) (hq : k + 1 ≤ n)
    (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hsmall : (2 * (Fintype.card C : ℝ)) * (2 : ℝ) ^ ((k + 1) * n ^ k) *
      Real.exp (-ζ ^ 2 * (n : ℝ) ^ (k + 1) / 2) < 1) :
    ∃ color : Finset (Fin n) → C,
      (∀ e, 0 < w (color e)) ∧ IndicatorDiscrepancy w color k ζ := by
  let μ := RandomModel.coloringLaw (V := Fin n) w hw
  let T := C × OmissionTests k n × Bool
  let bad : T → (Finset (Fin n) → C) → Prop := fun t color =>
    ζ * (n : ℝ) ^ (k + 1) <
      μ.expect (signedColorCount t.2.2 (testEdges t.2.1) t.1) -
        signedColorCount t.2.2 (testEdges t.2.1) t.1 color
  have hprob (t : T) : μ.prob (bad t) ≤ Real.exp (-ζ ^ 2 * (n : ℝ) ^ (k + 1) / 2) := by
    apply (μ.prob_mono (fun _ h => le_of_lt h)).trans
    exact face_lower_tail w hw _
      (signedColorCount_boundedDifferences t.2.2 _ (testEdges_uniform t.2.1) t.1) hn hq ζ hζ
  have hcard : (Fintype.card T : ℝ) =
      (2 * (Fintype.card C : ℝ)) * (2 : ℝ) ^ ((k + 1) * n ^ k) := by
    simp only [T, Fintype.card_prod, card_omissionTests, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hsum : (∑ t : T, μ.prob (bad t)) < 1 := by
    calc
      _ ≤ ∑ _t : T, Real.exp (-ζ ^ 2 * (n : ℝ) ^ (k + 1) / 2) :=
        Finset.sum_le_sum (fun t _ => hprob t)
      _ = (2 * (Fintype.card C : ℝ)) * (2 : ℝ) ^ ((k + 1) * n ^ k) *
          Real.exp (-ζ ^ 2 * (n : ℝ) ^ (k + 1) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ < 1 := hsmall
  obtain ⟨color, hweight, hgood⟩ := exists_pos_forall_of_sum_prob_lt_one μ bad hsum
  refine ⟨color, ?_, ?_⟩
  · intro e
    have hprod : 0 < ∏ s : Finset (Fin n), w (color s) := hweight
    have hne : w (color e) ≠ 0 := by
      intro hz
      exact (ne_of_gt hprod) (Finset.prod_eq_zero (Finset.mem_univ e) hz)
    exact lt_of_le_of_ne (hw.1 _) (Ne.symm hne)
  · intro c R
    have hlo := le_of_not_gt (hgood (c, R, true))
    have hhi := le_of_not_gt (hgood (c, R, false))
    change μ.expect (colorCount (testEdges R) c) - colorCount (testEdges R) c color ≤ _ at hlo
    change μ.expect (fun χ => -colorCount (testEdges R) c χ) -
      (-colorCount (testEdges R) c color) ≤ _ at hhi
    rw [FinLaw.expect_neg, sub_neg_eq_add] at hhi
    have hmean := expected_colorCount w hw (testEdges R) c
    change μ.expect (colorCount (testEdges R) c) = _ at hmean
    rw [hmean] at hlo hhi
    rw [discrepancySum_eq, abs_le]
    constructor <;> linarith

omit [Nonempty C] in
/-- Arbitrarily large colorings with the manuscript's simultaneous indicator
discrepancy and positive support exist for every positive tolerance. -/
theorem exists_supported_indicatorDiscrepancy (w : C → ℝ) (hw : IsProbabilityWeight w)
    (k : ℕ) (ζ : ℝ) (hζ : 0 < ζ) (n0 : ℕ) :
    ∃ n ≥ n0, ∃ color : Finset (Fin n) → C,
      (∀ e, 0 < w (color e)) ∧ IndicatorDiscrepancy w color k ζ := by
  have hz2 : 0 < ζ ^ 2 := sq_pos_of_pos hζ
  obtain ⟨m, hm⟩ := exists_nat_gt
    (2 * (2 * (Fintype.card C : ℝ) + (k + 1 : ℕ)) / ζ ^ 2)
  let n := max (max n0 (k + 1)) m
  have hnm : m ≤ n := le_max_right _ _
  have hnq : k + 1 ≤ n := (le_max_right n0 (k + 1)).trans (le_max_left _ _)
  have hnn0 : n0 ≤ n := (le_max_left n0 (k + 1)).trans (le_max_left _ _)
  have hn : 0 < n := (Nat.succ_pos k).trans_le hnq
  have hsize : 2 * (2 * (Fintype.card C : ℝ) + (k + 1 : ℕ)) / ζ ^ 2 < (n : ℝ) :=
    hm.trans_le (by exact_mod_cast hnm)
  have hlarge : 2 * (2 * (Fintype.card C : ℝ) + (k + 1 : ℕ)) < ζ ^ 2 * (n : ℝ) := by
    have h := (div_lt_iff₀ hz2).mp hsize
    nlinarith
  obtain ⟨color, hsupport, hdisc⟩ := exists_supported_indicatorDiscrepancy_of_tail w hw hn hnq
    ζ hζ.le (discrepancy_union_bound_lt_one (Fintype.card C) k n hn ζ hlarge)
  exact ⟨n, hnn0, color, hsupport, hdisc⟩

/-- The full `[0,1]`-valued version of the omission-face discrepancy. -/
def WeightedDiscrepancy (w : C → ℝ) (color : Finset (Fin n) → C)
    (k : ℕ) (ζ : ℝ) : Prop :=
  ∀ c : C, ∀ g : Fin (k + 1) → (Fin k → Fin n) → ℝ,
    (∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1) →
      |∑ e : RSubset (k + 1) n,
        ((if color e.val = c then (1 : ℝ) else 0) - w c) *
          ∏ i : Fin (k + 1), g i (faceRestriction e i)| ≤ ζ * (n : ℝ) ^ (k + 1)

omit [Fintype C] [Nonempty C] in
/-- Finite Bernoulli rounding upgrades indicator tests to arbitrary bounded
factors with no loss in the discrepancy constant. -/
theorem IndicatorDiscrepancy.weighted {w : C → ℝ} {color : Finset (Fin n) → C}
    {ζ : ℝ} (h : IndicatorDiscrepancy w color k ζ) : WeightedDiscrepancy w color k ζ := by
  intro c g hg
  apply GeneralUniformTuran.WeightedTests.abs_sum_product_le_of_indicator
    (J := Fin (k + 1)) (X := fun _ => Fin k → Fin n)
    Finset.univ (fun e : RSubset (k + 1) n => (if color e.val = c then (1 : ℝ) else 0) - w c)
    (fun i e => faceRestriction e i) ?_ g hg
  intro R
  convert h c R using 1
  unfold discrepancySum
  congr 2
  funext e
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> rfl

omit [Nonempty C] in
/-- Arbitrarily large, supported colorings satisfy the full weighted
discrepancy in `ps-eq:discrepancy`, simultaneously for all colors and tests. -/
theorem exists_supported_weightedDiscrepancy (w : C → ℝ) (hw : IsProbabilityWeight w)
    (k : ℕ) (ζ : ℝ) (hζ : 0 < ζ) (n0 : ℕ) :
    ∃ n ≥ n0, ∃ color : Finset (Fin n) → C,
      (∀ e, 0 < w (color e)) ∧ WeightedDiscrepancy w color k ζ := by
  obtain ⟨n, hn, color, hsupport, hdisc⟩ :=
    exists_supported_indicatorDiscrepancy w hw k ζ hζ n0
  exact ⟨n, hn, color, hsupport, hdisc.weighted⟩

/-- A factor ignores one position when its value is unchanged by modifying
only that position. The input need not be an increasing tuple. -/
def IgnoresPosition {X : Type*} (i : Fin (k + 1))
    (f : (Fin (k + 1) → X) → ℝ) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y

theorem IgnoresPosition.insertNth_eq {X : Type*} {i : Fin (k + 1)}
    {f : (Fin (k + 1) → X) → ℝ} (h : IgnoresPosition i f)
    (v : X) (x : Fin (k + 1) → X) :
    f (Fin.insertNth i v (fun j => x (i.succAbove j))) = f x := by
  apply h
  intro j hj
  obtain hji | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
  · exact (hj hji).elim
  · simp

omit [Fintype C] [Nonempty C] in
/-- Arbitrarily many bounded factors, each omitting at least one position,
can be grouped into the omission tests. This gives the single-factor
replacement bound needed after fixing the vertices outside a face. -/
theorem WeightedDiscrepancy.sum_mul_prod_le {J : Type*} [Fintype J]
    {w : C → ℝ} {color : Finset (Fin n) → C} {ζ : ℝ}
    (h : WeightedDiscrepancy w color k ζ) (c : C) (v : Fin n)
    (omission : J → Fin (k + 1)) (f : J → (Fin (k + 1) → Fin n) → ℝ)
    (hf : ∀ j x, f j x ∈ Set.Icc (0 : ℝ) 1)
    (hdep : ∀ j, IgnoresPosition (omission j) (f j)) :
    |∑ e : RSubset (k + 1) n,
      ((if color e.val = c then (1 : ℝ) else 0) - w c) *
        ∏ j, f j (e.val.orderEmbOfFin e.property)| ≤ ζ * (n : ℝ) ^ (k + 1) := by
  let g (i : Fin (k + 1)) (x : Fin k → Fin n) : ℝ :=
    ∏ j ∈ Finset.univ.filter (fun j => omission j = i), f j (Fin.insertNth i v x)
  have hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1 := by
    intro i x
    constructor
    · exact Finset.prod_nonneg (fun j _ => (hf j _).1)
    · exact Finset.prod_le_one₀ (fun j _ => (hf j _).1) (fun j _ => (hf j _).2)
  have heq (e : RSubset (k + 1) n) :
      (∏ i, g i (faceRestriction e i)) = ∏ j, f j (e.val.orderEmbOfFin e.property) := by
    calc
      _ = ∏ i : Fin (k + 1),
          ∏ j ∈ Finset.univ.filter (fun j => omission j = i),
            f j (e.val.orderEmbOfFin e.property) := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have hd : IgnoresPosition i (f j) := hj' ▸ hdep j
        exact hd.insertNth_eq v (e.val.orderEmbOfFin e.property)
      _ = _ := Finset.prod_fiberwise Finset.univ omission _
  simpa only [heq] using h c g hg

end
end GeneralUniformTuran.FinitePalette.FaceDiscrepancy
