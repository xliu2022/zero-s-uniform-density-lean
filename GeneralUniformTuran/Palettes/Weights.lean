/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.Finite
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

/-!
# Finite palette polynomials and Lagrangians

There is no factorial factor: the sum is over the palette's actual ordered
tuples. Repeated colors contribute repeated factors to a monomial. The coordinate
set is an arbitrary finite type, so actual `q`-faces may index it directly.

The finite fiber expansion and compact-simplex arguments are adapted from
`SingletonTransfer.Palette.Weight` and `SingletonTransfer.Palette.Lagrangian`,
commit `eb5aa7f860634f80ce1423f0cb63e97fb1649d19`, with finite position types
replacing `Fin k`. This is the unconditional `B = ∅` value, not a definition
of the conditional capacity for nonempty prescribed face sets.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable {ι C D : Type*} [Fintype ι]
variable [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]

/-- The exact ordered-tuple polynomial, without a factorial factor. -/
def weightedValue (P : FinitePalette ι C) (w : C → ℝ) : ℝ :=
  ∑ t ∈ P.tuples, ∏ a, w (t a)

/-- Nonnegative color weights of total mass one. -/
def IsProbabilityWeight (w : C → ℝ) : Prop :=
  (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1

omit [Nonempty C] in
theorem IsProbabilityWeight.le_one {w : C → ℝ}
    (hw : IsProbabilityWeight w) (c : C) : w c ≤ 1 := by
  rw [← hw.2]
  exact Finset.single_le_sum (fun x _ => hw.1 x) (Finset.mem_univ c)

theorem exists_probabilityWeight : ∃ w : C → ℝ, IsProbabilityWeight w := by
  classical
  let c : C := Classical.choice inferInstance
  refine ⟨(fun x => if x = c then 1 else 0), ?_, ?_⟩
  · intro x
    by_cases hx : x = c <;> simp [hx]
  · simp

theorem weightedValue_nonneg (P : FinitePalette ι C) {w : C → ℝ}
    (hw : ∀ c, 0 ≤ w c) : 0 ≤ weightedValue P w :=
  Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun a _ => hw (t a)

omit [Nonempty C] in
theorem sum_tuple_weight (w : C → ℝ) :
    (∑ t : ι → C, ∏ a, w (t a)) = (∑ c, w c) ^ Fintype.card ι := by
  simpa using (Fintype.prod_sum (fun _ : ι => fun c : C => w c)).symm

theorem weightedValue_le_mass_pow (P : FinitePalette ι C) {w : C → ℝ}
    (hw : ∀ c, 0 ≤ w c) : weightedValue P w ≤ (∑ c, w c) ^ Fintype.card ι := by
  classical
  rw [← sum_tuple_weight]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun t _ _ => Finset.prod_nonneg fun a _ => hw (t a))

theorem weightedValue_le_one (P : FinitePalette ι C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) : weightedValue P w ≤ 1 := by
  simpa [hw.2] using weightedValue_le_mass_pow P hw.1

/-- Push color mass along an arbitrary map, summing each finite fiber. -/
noncomputable def pushWeight (f : C → D) (w : C → ℝ) (d : D) : ℝ := by
  classical
  exact ∑ c ∈ Finset.univ.filter (fun c => f c = d), w c

omit [Nonempty C] [Fintype D] [Nonempty D] in
theorem pushWeight_nonneg (f : C → D) {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) :
    ∀ d, 0 ≤ pushWeight f w d :=
  fun _ => Finset.sum_nonneg fun c _ => hw c

omit [Nonempty C] [Nonempty D] in
theorem sum_pushWeight (f : C → D) (w : C → ℝ) :
    ∑ d, pushWeight f w d = ∑ c, w c := by
  classical
  simp only [pushWeight, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

omit [Nonempty C] [Nonempty D] in
theorem IsProbabilityWeight.pushWeight {w : C → ℝ} (hw : IsProbabilityWeight w)
    (f : C → D) : IsProbabilityWeight (pushWeight f w) :=
  ⟨pushWeight_nonneg f hw.1, (sum_pushWeight f w).trans hw.2⟩

omit [Nonempty C] [Fintype D] [Nonempty D] in
/-- A product of fiber masses enumerates every lifted source tuple once. -/
theorem prod_pushWeight (f : C → D) (w : C → ℝ) (t : ι → D) :
    (∏ a, pushWeight f w (t a)) =
      ∑ s : ι → C, if f ∘ s = t then ∏ a, w (s a) else 0 := by
  classical
  simp only [pushWeight, Finset.sum_filter]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : f ∘ s = t
  · have hpoint : ∀ a, f (s a) = t a := fun a => congrFun h a
    simp [h, hpoint]
  · have hpoint : ∃ a, f (s a) ≠ t a := by
      by_contra hh
      apply h
      funext a
      exact not_not.mp (fun ha => hh ⟨a, ha⟩)
    obtain ⟨a, ha⟩ := hpoint
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

omit [Nonempty C] in
theorem weightedValue_pushWeight (Q : FinitePalette ι D)
    (f : C → D) (w : C → ℝ) :
    weightedValue Q (pushWeight f w) =
      ∑ s : ι → C, if f ∘ s ∈ Q.tuples then ∏ a, w (s a) else 0 := by
  classical
  simp only [weightedValue, prod_pushWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp

theorem Hom.weightedValue_le {P : FinitePalette ι C} {Q : FinitePalette ι D}
    (f : Hom P Q) {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) :
    weightedValue P w ≤ weightedValue Q (pushWeight f w) := by
  classical
  rw [weightedValue_pushWeight]
  calc
    weightedValue P w = ∑ s ∈ P.tuples,
        if f ∘ s ∈ Q.tuples then ∏ a, w (s a) else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      simp only [ite_eq_left (show f ∘ s ∈ Q.tuples from f.map_tuple s hs)]
    _ ≤ ∑ s : ι → C, if f ∘ s ∈ Q.tuples then ∏ a, w (s a) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro s _ _
      split
      · exact Finset.prod_nonneg fun a _ => hw (s a)
      · exact le_rfl

theorem continuous_weightedValue (P : FinitePalette ι C) :
    Continuous (weightedValue P) := by
  apply continuous_finsetSum
  intro t _
  exact continuous_finsetProd _ (fun a _ => continuous_apply (t a))

omit [Nonempty C] in
theorem isClosed_probabilityWeights :
    IsClosed {w : C → ℝ | IsProbabilityWeight w} := by
  have heq : {w : C → ℝ | IsProbabilityWeight w} =
      (⋂ c : C, {w : C → ℝ | 0 ≤ w c}) ∩ {w : C → ℝ | ∑ c, w c = 1} := by
    ext w
    simp [IsProbabilityWeight]
  rw [heq]
  exact (isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)).inter
    (isClosed_eq (continuous_finsetSum _ (fun c _ => continuous_apply c)) continuous_const)

omit [Nonempty C] in
theorem isCompact_probabilityWeights :
    IsCompact {w : C → ℝ | IsProbabilityWeight w} := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc : IsCompact (Set.Icc (0 : C → ℝ) 1)) isClosed_probabilityWeights
  intro w hw
  exact ⟨hw.1, fun c => hw.le_one c⟩

/-- The supremum of the actual palette polynomial on the probability simplex. -/
noncomputable def lagrangian (P : FinitePalette ι C) : ℝ :=
  sSup (weightedValue P '' {w : C → ℝ | IsProbabilityWeight w})

theorem lagrangian_values_nonempty (P : FinitePalette ι C) :
    (weightedValue P '' {w : C → ℝ | IsProbabilityWeight w}).Nonempty := by
  obtain ⟨w, hw⟩ := exists_probabilityWeight (C := C)
  exact ⟨_, w, hw, rfl⟩

theorem lagrangian_bddAbove (P : FinitePalette ι C) :
    BddAbove (weightedValue P '' {w : C → ℝ | IsProbabilityWeight w}) := by
  refine ⟨1, ?_⟩
  rintro x ⟨w, hw, rfl⟩
  exact weightedValue_le_one P hw

theorem weightedValue_le_lagrangian (P : FinitePalette ι C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) : weightedValue P w ≤ lagrangian P :=
  le_csSup (lagrangian_bddAbove P) ⟨w, hw, rfl⟩

theorem lagrangian_nonneg (P : FinitePalette ι C) : 0 ≤ lagrangian P := by
  obtain ⟨w, hw⟩ := exists_probabilityWeight (C := C)
  exact (weightedValue_nonneg P hw.1).trans (weightedValue_le_lagrangian P hw)

theorem lagrangian_le (P : FinitePalette ι C) {a : ℝ}
    (h : ∀ w, IsProbabilityWeight w → weightedValue P w ≤ a) : lagrangian P ≤ a := by
  apply csSup_le (lagrangian_values_nonempty P)
  rintro x ⟨w, hw, rfl⟩
  exact h w hw

theorem lagrangian_le_one (P : FinitePalette ι C) : lagrangian P ≤ 1 :=
  lagrangian_le P (fun _ hw => weightedValue_le_one P hw)

/-- Every finite palette has an actual maximizing probability weighting. -/
theorem exists_weightedValue_eq_lagrangian (P : FinitePalette ι C) :
    ∃ w, IsProbabilityWeight w ∧ weightedValue P w = lagrangian P := by
  obtain ⟨w, hw, hmax⟩ := isCompact_probabilityWeights.exists_isMaxOn
    exists_probabilityWeight (continuous_weightedValue P).continuousOn
  exact ⟨w, hw, le_antisymm (weightedValue_le_lagrangian P hw) (lagrangian_le P hmax)⟩

theorem Hom.lagrangian_le {P : FinitePalette ι C} {Q : FinitePalette ι D}
    (f : Hom P Q) : lagrangian P ≤ lagrangian Q := by
  apply GeneralUniformTuran.FinitePalette.lagrangian_le P
  intro w hw
  exact (f.weightedValue_le hw.1).trans (weightedValue_le_lagrangian Q (hw.pushWeight f))

theorem lagrangian_eq_of_homs {P : FinitePalette ι C} {Q : FinitePalette ι D}
    (f : Hom P Q) (g : Hom Q P) : lagrangian P = lagrangian Q :=
  le_antisymm f.lagrangian_le g.lagrangian_le

end
end GeneralUniformTuran.FinitePalette
