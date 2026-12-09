/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.Weights
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Conditional capacities of finite palettes

For a nonempty finite family of prescribed coordinate sets, the objective is
the least completion probability over assignments supported by the color
weight. Assignments are represented by total functions; only their restrictions
to the prescribed set are used, so this representation only repeats identical
candidates in the finite minimum. Repeated colors are allowed.

The support condition is removed by multiplying each lower-bound inequality by
the product of its prescribed color weights. This gives a compact feasible set
including boundary weights, without asserting continuity of the minimum.
The argument extends `SingletonTransfer.Palette.CoordinateDegreeCapacity`,
commit `eb5aa7f860634f80ce1423f0cb63e97fb1649d19`, from single coordinates to
arbitrary prescribed subsets. No realization theorem is assumed.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable {ι C D : Type*} [Fintype ι]
variable [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]

/-- At a prescribed position the color is fixed; other positions use `w`. -/
def conditionalCoordinateWeight (I : Finset ι) (a : ι → C) (w : C → ℝ)
    (i : ι) (c : C) : ℝ :=
  if i ∈ I then if c = a i then 1 else 0 else w c

/-- The completion probability with the colors `a` prescribed on `I`. -/
def conditionalValue (P : FinitePalette ι C) (w : C → ℝ)
    (I : Finset ι) (a : ι → C) : ℝ :=
  ∑ t ∈ P.tuples, ∏ i, conditionalCoordinateWeight I a w i (t i)

/-- The colors prescribed on `I` have strictly positive weight. -/
def SupportedOn (w : C → ℝ) (I : Finset ι) (a : ι → C) : Prop :=
  ∀ i ∈ I, 0 < w (a i)

/-- The probability of the prescribed assignment. -/
def prescribedWeight (w : C → ℝ) (I : Finset ι) (a : ι → C) : ℝ :=
  ∏ i ∈ I, w (a i)

omit [Fintype ι] [Fintype C] in
/-- Every assignment on the prescribed set is represented by a total
assignment, so total functions do not omit any candidates in the minimum. -/
theorem exists_assignment_extension (I : Finset ι) (a : I → C) :
    ∃ b : ι → C, ∀ i : I, b i = a i := by
  refine ⟨(fun i => if hi : i ∈ I then a ⟨i, hi⟩ else Classical.choice inferInstance), ?_⟩
  intro i
  simp [i.property]

theorem conditionalValue_eq (P : FinitePalette ι C) (w : C → ℝ)
    (I : Finset ι) (a : ι → C) :
    conditionalValue P w I a =
      ∑ t ∈ P.tuples, if ∀ i ∈ I, t i = a i then
        ∏ i ∈ Finset.univ \ I, w (t i) else 0 := by
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : ∀ i ∈ I, t i = a i
  · simp only [conditionalCoordinateWeight]
    rw [Finset.prod_ite]
    have hleft : (∏ i ∈ Finset.univ.filter (fun i => i ∈ I),
        if t i = a i then (1 : ℝ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp [ht i (Finset.mem_filter.mp hi).2]
    rw [hleft, one_mul]
    have hsets : Finset.univ.filter (fun i => i ∉ I) = Finset.univ \ I := by
      ext i
      simp
    rw [hsets]
    exact (ite_eq_left ht).symm
  · simp only [ht, ↓reduceIte]
    obtain ⟨i, hi, hneq⟩ : ∃ i ∈ I, t i ≠ a i := by
      simpa only [not_forall, exists_prop] using ht
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [conditionalCoordinateWeight, hi, hneq])

theorem conditionalValue_congr (P : FinitePalette ι C) (w : C → ℝ)
    (I : Finset ι) {a b : ι → C} (hab : ∀ i ∈ I, a i = b i) :
    conditionalValue P w I a = conditionalValue P w I b := by
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ I
  · simp [conditionalCoordinateWeight, hi, hab i hi]
  · simp [conditionalCoordinateWeight, hi]

theorem conditionalValue_nonneg (P : FinitePalette ι C) {w : C → ℝ}
    (hw : ∀ c, 0 ≤ w c) (I : Finset ι) (a : ι → C) :
    0 ≤ conditionalValue P w I a := by
  apply Finset.sum_nonneg
  intro t _
  apply Finset.prod_nonneg
  intro i _
  by_cases hi : i ∈ I <;> by_cases hc : t i = a i <;>
    simp [conditionalCoordinateWeight, hi, hc, hw]

theorem conditionalValue_le_one (P : FinitePalette ι C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (I : Finset ι) (a : ι → C) :
    conditionalValue P w I a ≤ 1 := by
  have hnonneg (t : ι → C) : 0 ≤ ∏ i, conditionalCoordinateWeight I a w i (t i) := by
    apply Finset.prod_nonneg
    intro i _
    by_cases hi : i ∈ I <;> by_cases hc : t i = a i <;>
      simp [conditionalCoordinateWeight, hi, hc, hw.1]
  calc
    conditionalValue P w I a ≤
        ∑ t : ι → C, ∏ i, conditionalCoordinateWeight I a w i (t i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => hnonneg t)
    _ = ∏ i, ∑ c, conditionalCoordinateWeight I a w i c :=
      (Fintype.prod_sum (conditionalCoordinateWeight I a w)).symm
    _ = 1 := by
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i ∈ I <;> simp [conditionalCoordinateWeight, hi, hw.2]

@[simp] theorem conditionalValue_empty (P : FinitePalette ι C) (w : C → ℝ)
    (a : ι → C) : conditionalValue P w ∅ a = weightedValue P w := by
  simp [conditionalValue, conditionalCoordinateWeight, weightedValue]

@[simp] theorem conditionalValue_univ (P : FinitePalette ι C) (w : C → ℝ)
    (a : ι → C) : conditionalValue P w Finset.univ a = if a ∈ P.tuples then 1 else 0 := by
  rw [conditionalValue_eq]
  have hEq (t : ι → C) : (∀ i ∈ Finset.univ, t i = a i) ↔ t = a :=
    ⟨fun h => funext (fun i => h i (Finset.mem_univ i)), fun h _ _ => congrFun h _⟩
  simp only [hEq, Finset.sdiff_self, Finset.prod_empty]
  simp

/-- Averaging prescribed colors with the probability weight recovers the
ordinary palette polynomial. The unused coordinates of `a` average to one. -/
theorem average_conditionalValue (P : FinitePalette ι C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (I : Finset ι) :
    (∑ a : ι → C, (∏ i, w (a i)) * conditionalValue P w I a) = weightedValue P w := by
  simp only [conditionalValue, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [← Finset.prod_mul_distrib]
  have hfactor (i : ι) : (∑ c, w c *
      (if i ∈ I then if t i = c then (1 : ℝ) else 0 else w (t i))) = w (t i) := by
    by_cases hi : i ∈ I
    · simp [hi]
    · simp only [hi, ↓reduceIte, ← Finset.sum_mul, hw.2, one_mul]
  change (∑ a : ι → C, ∏ i, w (a i) *
    (if i ∈ I then if t i = a i then (1 : ℝ) else 0 else w (t i))) = ∏ i, w (t i)
  rw [← Fintype.prod_sum (fun i c => w c *
    (if i ∈ I then if t i = c then (1 : ℝ) else 0 else w (t i)))]
  exact Finset.prod_congr rfl (fun i _ => hfactor i)

theorem continuous_conditionalValue (P : FinitePalette ι C)
    (I : Finset ι) (a : ι → C) : Continuous (fun w => conditionalValue P w I a) := by
  apply continuous_finsetSum
  intro t _
  apply continuous_finsetProd
  intro i _
  by_cases hi : i ∈ I
  · simp only [conditionalCoordinateWeight, hi, ↓reduceIte]
    exact continuous_const
  · simpa only [conditionalCoordinateWeight, hi, ↓reduceIte] using continuous_apply (t i)

omit [Fintype ι] [Fintype C] [Nonempty C] in
theorem prescribedWeight_nonneg {w : C → ℝ} (hw : ∀ c, 0 ≤ w c)
    (I : Finset ι) (a : ι → C) : 0 ≤ prescribedWeight w I a :=
  Finset.prod_nonneg fun i _ => hw (a i)

omit [Fintype ι] [Fintype C] [Nonempty C] in
theorem prescribedWeight_pos_iff {w : C → ℝ} (hw : ∀ c, 0 ≤ w c)
    (I : Finset ι) (a : ι → C) :
    0 < prescribedWeight w I a ↔ SupportedOn w I a := by
  constructor
  · intro h i hi
    by_contra hpos
    have hz : w (a i) = 0 := (le_of_not_gt hpos).antisymm (hw (a i))
    have hprod : prescribedWeight w I a = 0 := Finset.prod_eq_zero hi hz
    exact (ne_of_gt h) hprod
  · exact fun h => Finset.prod_pos h

omit [Fintype ι] [Fintype C] [Nonempty C] in
theorem continuous_prescribedWeight (I : Finset ι) (a : ι → C) :
    Continuous (fun w => prescribedWeight w I a) :=
  continuous_finsetProd _ (fun i _ => continuous_apply (a i))

omit [Nonempty C] in
theorem IsProbabilityWeight.exists_pos {w : C → ℝ} (hw : IsProbabilityWeight w) :
    ∃ c, 0 < w c := by
  by_contra h
  have hz : ∀ c, w c = 0 := fun c =>
    (le_of_not_gt (fun hc => h ⟨c, hc⟩)).antisymm (hw.1 c)
  have : (0 : ℝ) = 1 := by simpa [hz] using hw.2
  exact zero_ne_one this

/-- The finite set of all supported completion probabilities. -/
def conditionalValues (P : FinitePalette ι C) (tests : Finset (Finset ι))
    (w : C → ℝ) : Finset ℝ :=
  (Finset.univ.filter fun z : Finset ι × (ι → C) =>
    z.1 ∈ tests ∧ SupportedOn w z.1 z.2).image
      (fun z => conditionalValue P w z.1 z.2)

theorem mem_conditionalValues (P : FinitePalette ι C) (tests : Finset (Finset ι))
    (w : C → ℝ) (d : ℝ) :
    d ∈ conditionalValues P tests w ↔
      ∃ I ∈ tests, ∃ a, SupportedOn w I a ∧ conditionalValue P w I a = d := by
  simp only [conditionalValues, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨I, a, ⟨hI, ha⟩, hd⟩
    exact ⟨I, hI, a, ha, hd⟩
  · rintro ⟨I, hI, a, ha, hd⟩
    exact ⟨I, a, ⟨hI, ha⟩, hd⟩

theorem conditionalValues_nonempty (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty)
    {w : C → ℝ} (hw : IsProbabilityWeight w) :
    (conditionalValues P tests w).Nonempty := by
  obtain ⟨I, hI⟩ := htests
  obtain ⟨c, hc⟩ := hw.exists_pos
  refine ⟨conditionalValue P w I (fun _ => c), ?_⟩
  exact (mem_conditionalValues P tests w _).mpr ⟨I, hI, (fun _ => c), (fun _ _ => hc), rfl⟩

/-- The actual minimum of the supported completion probabilities. -/
def conditionalMinimum (P : FinitePalette ι C) (tests : Finset (Finset ι))
    (w : C → ℝ) : ℝ := sInf (conditionalValues P tests w : Set ℝ)

theorem conditionalMinimum_mem (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty)
    {w : C → ℝ} (hw : IsProbabilityWeight w) :
    conditionalMinimum P tests w ∈ conditionalValues P tests w :=
  (conditionalValues_nonempty P htests hw).csInf_mem

theorem conditionalMinimum_le (P : FinitePalette ι C) (tests : Finset (Finset ι))
    (w : C → ℝ) {I : Finset ι} (hI : I ∈ tests) {a : ι → C}
    (ha : SupportedOn w I a) : conditionalMinimum P tests w ≤ conditionalValue P w I a :=
  csInf_le (conditionalValues P tests w).bddBelow
    ((mem_conditionalValues P tests w _).mpr ⟨I, hI, a, ha, rfl⟩)

theorem conditionalMinimum_mem_Icc (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty)
    {w : C → ℝ} (hw : IsProbabilityWeight w) :
    conditionalMinimum P tests w ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨I, _, a, _, hEq⟩ := (mem_conditionalValues P tests w _).mp
    (conditionalMinimum_mem P htests hw)
  rw [← hEq]
  exact ⟨conditionalValue_nonneg P hw.1 I a, conditionalValue_le_one P hw I a⟩

/-- All supported assignments in every prescribed set have completion
probability at least `d`. -/
def ConditionalAtLeast (P : FinitePalette ι C) (tests : Finset (Finset ι))
    (w : C → ℝ) (d : ℝ) : Prop :=
  ∀ I ∈ tests, ∀ a, SupportedOn w I a → d ≤ conditionalValue P w I a

theorem le_conditionalMinimum_iff (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty)
    {w : C → ℝ} (hw : IsProbabilityWeight w) (d : ℝ) :
    d ≤ conditionalMinimum P tests w ↔ ConditionalAtLeast P tests w d := by
  constructor
  · intro h I hI a ha
    exact h.trans (conditionalMinimum_le P tests w hI ha)
  · intro h
    apply le_csInf (conditionalValues_nonempty P htests hw).to_set
    intro e he
    obtain ⟨I, hI, a, ha, rfl⟩ := (mem_conditionalValues P tests w e).mp he
    exact h I hI a ha

theorem conditionalAtLeast_zero (P : FinitePalette ι C) (tests : Finset (Finset ι))
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) : ConditionalAtLeast P tests w 0 :=
  fun I _ a _ => conditionalValue_nonneg P hw I a

theorem ConditionalAtLeast.le_weightedValue (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty)
    {w : C → ℝ} (hw : IsProbabilityWeight w) {d : ℝ}
    (hd : ConditionalAtLeast P tests w d) : d ≤ weightedValue P w := by
  obtain ⟨I, hI⟩ := htests
  have hmass : (∑ a : ι → C, ∏ i, w (a i)) = 1 := by
    simp [sum_tuple_weight, hw.2]
  calc
    d = ∑ a : ι → C, (∏ i, w (a i)) * d := by rw [← Finset.sum_mul, hmass, one_mul]
    _ ≤ ∑ a : ι → C, (∏ i, w (a i)) * conditionalValue P w I a := by
      apply Finset.sum_le_sum
      intro a _
      have hnonneg : 0 ≤ ∏ i, w (a i) := Finset.prod_nonneg (fun i _ => hw.1 (a i))
      by_cases hpos : 0 < ∏ i, w (a i)
      · have ha : SupportedOn w I a := by
          intro i _
          exact ((prescribedWeight_pos_iff hw.1 Finset.univ a).mp hpos) i (Finset.mem_univ i)
        exact mul_le_mul_of_nonneg_left (hd I hI a ha) hnonneg
      · have hz : (∏ i, w (a i)) = 0 := (le_of_not_gt hpos).antisymm hnonneg
        simp only [hz, zero_mul, le_refl]
    _ = weightedValue P w := average_conditionalValue P hw I

/-- Multiplying by the probability of the assignment removes exactly the
unsupported constraints, including every zero-weight boundary case. -/
theorem conditionalAtLeast_iff_mul (P : FinitePalette ι C) (tests : Finset (Finset ι))
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (d : ℝ) :
    ConditionalAtLeast P tests w d ↔
      ∀ I ∈ tests, ∀ a, prescribedWeight w I a * (d - conditionalValue P w I a) ≤ 0 := by
  constructor
  · intro h I hI a
    by_cases ha : SupportedOn w I a
    · exact mul_nonpos_of_nonneg_of_nonpos (prescribedWeight_nonneg hw I a)
        (sub_nonpos.mpr (h I hI a ha))
    · have hz : prescribedWeight w I a = 0 :=
        (le_of_not_gt (fun hp => ha ((prescribedWeight_pos_iff hw I a).mp hp))).antisymm
          (prescribedWeight_nonneg hw I a)
      simp only [hz, zero_mul, le_refl]
  · intro h I hI a ha
    have hp := (prescribedWeight_pos_iff hw I a).mpr ha
    have hmul : prescribedWeight w I a * (d - conditionalValue P w I a) ≤
        prescribedWeight w I a * 0 := by simpa only [mul_zero] using h I hI a
    exact sub_nonpos.mp ((mul_le_mul_iff_of_pos_left hp).mp hmul)

/-- Polynomially closed lower-bound constraints, with the objective in `[0,1]`. -/
def capacityFeasible (P : FinitePalette ι C) (tests : Finset (Finset ι)) :
    Set ((C → ℝ) × ℝ) :=
  {z | IsProbabilityWeight z.1 ∧ z.2 ∈ Set.Icc 0 1 ∧
    ∀ I ∈ tests, ∀ a,
      prescribedWeight z.1 I a * (z.2 - conditionalValue P z.1 I a) ≤ 0}

theorem mem_capacityFeasible_iff (P : FinitePalette ι C) (tests : Finset (Finset ι))
    (w : C → ℝ) (d : ℝ) :
    (w, d) ∈ capacityFeasible P tests ↔
      IsProbabilityWeight w ∧ d ∈ Set.Icc 0 1 ∧ ConditionalAtLeast P tests w d := by
  constructor
  · rintro ⟨hw, hd, hmul⟩
    exact ⟨hw, hd, (conditionalAtLeast_iff_mul P tests hw.1 d).mpr hmul⟩
  · rintro ⟨hw, hd, h⟩
    exact ⟨hw, hd, (conditionalAtLeast_iff_mul P tests hw.1 d).mp h⟩

theorem isClosed_capacityFeasible (P : FinitePalette ι C) (tests : Finset (Finset ι)) :
    IsClosed (capacityFeasible P tests) := by
  unfold capacityFeasible
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter (isClosed_probabilityWeights.preimage continuous_fst)
  apply IsClosed.inter (isClosed_Icc.preimage continuous_snd)
  apply isClosed_iInter
  intro I
  apply isClosed_iInter
  intro _hI
  apply isClosed_iInter
  intro a
  exact isClosed_le
    (((continuous_prescribedWeight I a).comp continuous_fst).mul
      (continuous_snd.sub ((continuous_conditionalValue P I a).comp continuous_fst)))
    continuous_const

theorem isCompact_capacityFeasible (P : FinitePalette ι C) (tests : Finset (Finset ι)) :
    IsCompact (capacityFeasible P tests) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_probabilityWeights.prod (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
    (isClosed_capacityFeasible P tests)
  intro z hz
  exact ⟨hz.1, hz.2.1⟩

theorem capacityFeasible_nonempty (P : FinitePalette ι C) (tests : Finset (Finset ι)) :
    (capacityFeasible P tests).Nonempty := by
  obtain ⟨w, hw⟩ := exists_probabilityWeight (C := C)
  exact ⟨(w, 0), (mem_capacityFeasible_iff P tests w 0).mpr
    ⟨hw, ⟨le_rfl, zero_le_one⟩, conditionalAtLeast_zero P tests hw.1⟩⟩

theorem conditionalMinimum_feasible (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty)
    {w : C → ℝ} (hw : IsProbabilityWeight w) :
    (w, conditionalMinimum P tests w) ∈ capacityFeasible P tests :=
  (mem_capacityFeasible_iff P tests w _).mpr
    ⟨hw, conditionalMinimum_mem_Icc P htests hw,
      (le_conditionalMinimum_iff P htests hw _).mp le_rfl⟩

/-- The supremum of the genuine support-sensitive minimum. Attainment is
proved below using the compact polynomial feasible set. -/
def genericCapacity (P : FinitePalette ι C) (tests : Finset (Finset ι)) : ℝ :=
  sSup (conditionalMinimum P tests '' {w : C → ℝ | IsProbabilityWeight w})

theorem genericCapacity_values_nonempty (P : FinitePalette ι C)
    (tests : Finset (Finset ι)) :
    (conditionalMinimum P tests '' {w : C → ℝ | IsProbabilityWeight w}).Nonempty := by
  obtain ⟨w, hw⟩ := exists_probabilityWeight (C := C)
  exact ⟨_, w, hw, rfl⟩

theorem genericCapacity_bddAbove (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty) :
    BddAbove (conditionalMinimum P tests '' {w : C → ℝ | IsProbabilityWeight w}) := by
  refine ⟨1, ?_⟩
  rintro d ⟨w, hw, rfl⟩
  exact (conditionalMinimum_mem_Icc P htests hw).2

theorem conditionalMinimum_le_genericCapacity (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty)
    {w : C → ℝ} (hw : IsProbabilityWeight w) :
    conditionalMinimum P tests w ≤ genericCapacity P tests :=
  le_csSup (genericCapacity_bddAbove P htests) ⟨w, hw, rfl⟩

theorem genericCapacity_le (P : FinitePalette ι C) (tests : Finset (Finset ι)) {b : ℝ}
    (h : ∀ w, IsProbabilityWeight w → conditionalMinimum P tests w ≤ b) :
    genericCapacity P tests ≤ b := by
  apply csSup_le (genericCapacity_values_nonempty P tests)
  rintro d ⟨w, hw, rfl⟩
  exact h w hw

theorem genericCapacity_mem_Icc (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty) :
    genericCapacity P tests ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨w, hw⟩ := exists_probabilityWeight (C := C)
  exact ⟨(conditionalMinimum_mem_Icc P htests hw).1.trans
      (conditionalMinimum_le_genericCapacity P htests hw),
    genericCapacity_le P tests (fun _ hw => (conditionalMinimum_mem_Icc P htests hw).2)⟩

theorem genericCapacity_le_lagrangian (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty) :
    genericCapacity P tests ≤ lagrangian P := by
  apply genericCapacity_le P tests
  intro w hw
  exact (ConditionalAtLeast.le_weightedValue P htests hw
    ((le_conditionalMinimum_iff P htests hw _).mp le_rfl)).trans
      (weightedValue_le_lagrangian P hw)

/-- A probability weight attains the actual finite minimum's optimal value,
even when some color weights vanish. -/
theorem exists_conditionalMinimum_eq_genericCapacity (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty) :
    ∃ w, IsProbabilityWeight w ∧ conditionalMinimum P tests w = genericCapacity P tests := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_capacityFeasible P tests).exists_isMaxOn
    (capacityFeasible_nonempty P tests) continuous_snd.continuousOn
  have hz' := (mem_capacityFeasible_iff P tests z.1 z.2).mp hz
  have hcap : genericCapacity P tests ≤ z.2 :=
    genericCapacity_le P tests (fun w hw => hmax (conditionalMinimum_feasible P htests hw))
  refine ⟨z.1, hz'.1, le_antisymm (conditionalMinimum_le_genericCapacity P htests hz'.1) ?_⟩
  exact hcap.trans ((le_conditionalMinimum_iff P htests hz'.1 z.2).mpr hz'.2.2)

/-- Optimizing lower-bound feasible pairs gives exactly the same capacity
as maximizing the finite supported minimum. -/
theorem genericCapacity_eq_sSup_feasible (P : FinitePalette ι C)
    {tests : Finset (Finset ι)} (htests : tests.Nonempty) :
    genericCapacity P tests = sSup (Prod.snd '' capacityFeasible P tests) := by
  have hbounded : BddAbove (Prod.snd '' capacityFeasible P tests) := by
    refine ⟨1, ?_⟩
    rintro d ⟨z, hz, rfl⟩
    exact hz.2.1.2
  apply le_antisymm
  · apply genericCapacity_le P tests
    intro w hw
    exact le_csSup hbounded ⟨(w, _), conditionalMinimum_feasible P htests hw, rfl⟩
  · apply csSup_le ((capacityFeasible_nonempty P tests).image Prod.snd)
    rintro d ⟨z, hz, rfl⟩
    have hz' := (mem_capacityFeasible_iff P tests z.1 z.2).mp hz
    exact ((le_conditionalMinimum_iff P htests hz'.1 _).mpr hz'.2.2).trans
      (conditionalMinimum_le_genericCapacity P htests hz'.1)

@[simp] theorem conditionalMinimum_singleton_empty (P : FinitePalette ι C)
    {w : C → ℝ} (hw : IsProbabilityWeight w) :
    conditionalMinimum P {∅} w = weightedValue P w := by
  have htests : ({∅} : Finset (Finset ι)).Nonempty := Finset.singleton_nonempty _
  apply le_antisymm
  · let a : ι → C := fun _ => Classical.choice inferInstance
    simpa using conditionalMinimum_le P {∅} w (Finset.mem_singleton_self ∅)
      (a := a) (by simp [SupportedOn])
  · apply (le_conditionalMinimum_iff P htests hw _).mpr
    intro I hI a _
    have hI' : I = ∅ := Finset.mem_singleton.mp hI
    simp [hI']

@[simp] theorem genericCapacity_singleton_empty (P : FinitePalette ι C) :
    genericCapacity P {∅} = lagrangian P := by
  unfold genericCapacity lagrangian
  congr 1
  apply Set.image_congr
  intro w hw
  exact conditionalMinimum_singleton_empty P hw

omit [Nonempty C] [Fintype D] [Nonempty D] in
/-- Independent position-dependent weights also admit finite fiber expansion. -/
theorem prod_pushKernel (f : C → D) (κ : ι → C → ℝ) (t : ι → D) :
    (∏ i, pushWeight f (κ i) (t i)) =
      ∑ s : ι → C, if f ∘ s = t then ∏ i, κ i (s i) else 0 := by
  simp only [pushWeight, Finset.sum_filter]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : f ∘ s = t
  · have hpoint : ∀ i, f (s i) = t i := fun i => congrFun h i
    simp [h, hpoint]
  · have hpoint : ∃ i, f (s i) ≠ t i := by
      by_contra hh
      apply h
      funext i
      exact not_not.mp (fun hi => hh ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hpoint
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

omit [Fintype ι] [Nonempty C] [Fintype D] [Nonempty D] in
theorem pushWeight_conditionalCoordinateWeight (f : C → D) (w : C → ℝ)
    (I : Finset ι) (a : ι → C) (i : ι) (d : D) :
    pushWeight f (conditionalCoordinateWeight I a w i) d =
      conditionalCoordinateWeight I (f ∘ a) (pushWeight f w) i d := by
  by_cases hi : i ∈ I
  · simp [pushWeight, conditionalCoordinateWeight, hi, eq_comm]
  · simp [pushWeight, conditionalCoordinateWeight, hi]

omit [Nonempty C] in
/-- Fixing source colors and then pushing all colors forward is the same
conditional experiment as fixing their images in the target. -/
theorem conditionalValue_pushWeight (Q : FinitePalette ι D)
    (f : C → D) (w : C → ℝ) (I : Finset ι) (a : ι → C) :
    conditionalValue Q (pushWeight f w) I (f ∘ a) =
      ∑ s : ι → C, if f ∘ s ∈ Q.tuples then
        ∏ i, conditionalCoordinateWeight I a w i (s i) else 0 := by
  unfold conditionalValue
  simp_rw [← pushWeight_conditionalCoordinateWeight, prod_pushKernel]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp

theorem Hom.conditionalValue_le {P : FinitePalette ι C} {Q : FinitePalette ι D}
    (f : Hom P Q) {w : C → ℝ} (hw : ∀ c, 0 ≤ w c)
    (I : Finset ι) (a : ι → C) :
    conditionalValue P w I a ≤ conditionalValue Q (pushWeight f w) I (f ∘ a) := by
  rw [conditionalValue_pushWeight]
  calc
    conditionalValue P w I a = ∑ s ∈ P.tuples,
        if f ∘ s ∈ Q.tuples then ∏ i, conditionalCoordinateWeight I a w i (s i) else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [ite_eq_left (show f ∘ s ∈ Q.tuples from f.map_tuple s hs)]
    _ ≤ ∑ s : ι → C, if f ∘ s ∈ Q.tuples then
        ∏ i, conditionalCoordinateWeight I a w i (s i) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro s _ _
      split
      · apply Finset.prod_nonneg
        intro i _
        by_cases hi : i ∈ I <;> by_cases hc : s i = a i <;>
          simp [conditionalCoordinateWeight, hi, hc, hw]
      · exact le_rfl

omit [Nonempty C] [Fintype D] [Nonempty D] in
theorem exists_pos_preimage_of_pushWeight_pos (f : C → D) {w : C → ℝ}
    (hw : ∀ c, 0 ≤ w c) {d : D} (hd : 0 < pushWeight f w d) :
    ∃ c, f c = d ∧ 0 < w c := by
  by_contra h
  have hz : pushWeight f w d = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    have hfc : f c = d := (Finset.mem_filter.mp hc).2
    exact (le_of_not_gt (fun hpos => h ⟨c, hfc, hpos⟩)).antisymm (hw c)
  exact (ne_of_gt hd) hz

omit [Fintype ι] [Fintype D] [Nonempty D] in
/-- Every assignment supported by the pushed weight has a supported lift
on its prescribed coordinates. -/
theorem SupportedOn.exists_lift {w : C → ℝ} (hw : ∀ c, 0 ≤ w c)
    (f : C → D) {I : Finset ι} {b : ι → D}
    (hb : SupportedOn (pushWeight f w) I b) :
    ∃ a : ι → C, SupportedOn w I a ∧ ∀ i ∈ I, f (a i) = b i := by
  have hlift : ∀ i ∈ I, ∃ c, f c = b i ∧ 0 < w c :=
    fun i hi => exists_pos_preimage_of_pushWeight_pos f hw (hb i hi)
  let a : ι → C := fun i => if hi : i ∈ I then Classical.choose (hlift i hi)
    else Classical.choice inferInstance
  refine ⟨a, ?_, ?_⟩
  · intro i hi
    simpa [a, hi] using (Classical.choose_spec (hlift i hi)).2
  · intro i hi
    simpa [a, hi] using (Classical.choose_spec (hlift i hi)).1

theorem Hom.conditionalAtLeast_pushWeight {P : FinitePalette ι C}
    {Q : FinitePalette ι D} (f : Hom P Q) {tests : Finset (Finset ι)}
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) {d : ℝ}
    (hd : ConditionalAtLeast P tests w d) :
    ConditionalAtLeast Q tests (pushWeight f w) d := by
  intro I hI b hb
  obtain ⟨a, ha, hab⟩ := hb.exists_lift hw f
  calc
    d ≤ conditionalValue P w I a := hd I hI a ha
    _ ≤ conditionalValue Q (pushWeight f w) I (f ∘ a) := f.conditionalValue_le hw I a
    _ = conditionalValue Q (pushWeight f w) I b := conditionalValue_congr Q _ I hab

theorem Hom.conditionalMinimum_le {P : FinitePalette ι C} {Q : FinitePalette ι D}
    (f : Hom P Q) {tests : Finset (Finset ι)} (htests : tests.Nonempty)
    {w : C → ℝ} (hw : IsProbabilityWeight w) :
    conditionalMinimum P tests w ≤ conditionalMinimum Q tests (pushWeight f w) := by
  apply (le_conditionalMinimum_iff Q htests (hw.pushWeight f) _).mpr
  exact f.conditionalAtLeast_pushWeight hw.1
    ((le_conditionalMinimum_iff P htests hw _).mp le_rfl)

theorem Hom.genericCapacity_le {P : FinitePalette ι C} {Q : FinitePalette ι D}
    (f : Hom P Q) {tests : Finset (Finset ι)} (htests : tests.Nonempty) :
    genericCapacity P tests ≤ genericCapacity Q tests := by
  apply GeneralUniformTuran.FinitePalette.genericCapacity_le P tests
  intro w hw
  exact (f.conditionalMinimum_le htests hw).trans
    (conditionalMinimum_le_genericCapacity Q htests (hw.pushWeight f))

section FaceOrbit

variable {r q : ℕ}

/-- Prescribed faces transformed by a permutation of the vertex positions. -/
def permuteFaces (σ : Equiv.Perm (Fin r)) (B : Finset (Face q (Fin r))) :
    Finset (Face q (Fin r)) := B.image (Face.map σ.toEmbedding)

/-- The orbit uses permutations of the `r` vertex positions, rather than
arbitrary permutations of the set of `q`-face coordinates. -/
def faceOrbit (B : Finset (Face q (Fin r))) : Finset (Finset (Face q (Fin r))) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin r) => permuteFaces σ B)

theorem faceOrbit_nonempty (B : Finset (Face q (Fin r))) : (faceOrbit B).Nonempty :=
  Finset.univ_nonempty.image _

@[simp] theorem faceOrbit_empty : faceOrbit (∅ : Finset (Face q (Fin r))) = {∅} := by
  ext I
  simp only [faceOrbit, Finset.mem_image, Finset.mem_univ, true_and, permuteFaces,
    Finset.image_empty, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    exact h.symm
  · intro h
    exact ⟨Equiv.refl _, h.symm⟩

/-- The paper's `m_B(P,w)`, with the actual face orbit. -/
def faceConditionalMinimum (P : FacePalette r q C)
    (B : Finset (Face q (Fin r))) (w : C → ℝ) : ℝ :=
  conditionalMinimum P (faceOrbit B) w

/-- The paper's `λ_B(P)`. -/
def conditionalCapacity (P : FacePalette r q C) (B : Finset (Face q (Fin r))) : ℝ :=
  genericCapacity P (faceOrbit B)

theorem exists_faceConditionalMinimum_eq_conditionalCapacity (P : FacePalette r q C)
    (B : Finset (Face q (Fin r))) :
    ∃ w, IsProbabilityWeight w ∧ faceConditionalMinimum P B w = conditionalCapacity P B :=
  exists_conditionalMinimum_eq_genericCapacity P (faceOrbit_nonempty B)

theorem conditionalCapacity_le_lagrangian (P : FacePalette r q C)
    (B : Finset (Face q (Fin r))) : conditionalCapacity P B ≤ lagrangian P :=
  genericCapacity_le_lagrangian P (faceOrbit_nonempty B)

@[simp] theorem conditionalCapacity_empty (P : FacePalette r q C) :
    conditionalCapacity P ∅ = lagrangian P := by
  simp [conditionalCapacity]

theorem Hom.conditionalCapacity_le {P : FacePalette r q C} {Q : FacePalette r q D}
    (f : Hom P Q) (B : Finset (Face q (Fin r))) :
    conditionalCapacity P B ≤ conditionalCapacity Q B :=
  f.genericCapacity_le (faceOrbit_nonempty B)

end FaceOrbit

end
end GeneralUniformTuran.FinitePalette
