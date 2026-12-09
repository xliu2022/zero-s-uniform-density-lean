module

public import GeneralUniformTuran.Palette
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Finite completion fractions

An input assigns a color only to the coordinates in its mask. Its completion
fraction is the number of allowed typed extensions divided by the number of all
typed extensions. For finite color alphabets, existence of an allowed completion
is equivalent to positivity of this fraction. If every type has an available
color, the existence condition in `Palette` is also equivalent to a single
positive lower bound valid for every input mask and every typed input.
-/

@[expose] public section

namespace GeneralUniformTuran

universe uC uK uT

variable {C : Type uC} {K : Type uK} {Θ : Type uT}

/-- A correctly typed assignment on the input coordinates alone. -/
structure TypedInput (coordType : C → Θ) (colorType : K → Θ) (I : Finset C) where
  color : I → K
  wellTyped : ∀ i, colorType (color i) = coordType i

namespace TypedInput

variable {coordType : C → Θ} {colorType : K → Θ} {I : Finset C}

/-- Restrict a complete typed tuple to the chosen input mask. -/
def ofTuple (I : Finset C) (a : C → K) (ha : WellTyped coordType colorType a) :
    TypedInput coordType colorType I where
  color := fun i => a i
  wellTyped := fun i => ha i

/-- Surjectivity of the color-type map supplies colors at the free coordinates. -/
theorem exists_extension (a : TypedInput coordType colorType I)
    (hcolors : Function.Surjective colorType) :
    ∃ b : C → K, WellTyped coordType colorType b ∧ ∀ i : I, b i = a.color i := by
  classical
  let b (i : C) : K :=
    if hi : i ∈ I then a.color ⟨i, hi⟩ else Classical.choose (hcolors (coordType i))
  refine ⟨b, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ I
    · simpa only [b, dite_eq_left hi] using a.wellTyped ⟨i, hi⟩
    · simpa only [b, dite_eq_right hi] using Classical.choose_spec (hcolors (coordType i))
  · intro i
    simp only [b, dite_eq_left i.property]

variable [Fintype C] [Fintype K]

/-- All complete typed tuples extending this partial input. -/
noncomputable def completions (a : TypedInput coordType colorType I) : Finset (C → K) := by
  classical
  exact Finset.univ.filter fun b =>
    WellTyped coordType colorType b ∧ ∀ i : I, b i = a.color i

@[simp] theorem mem_completions (a : TypedInput coordType colorType I) (b : C → K) :
    b ∈ a.completions ↔
      WellTyped coordType colorType b ∧ ∀ i : I, b i = a.color i := by
  classical
  simp only [completions, Finset.mem_filter, Finset.mem_univ, true_and]

theorem completions_nonempty (a : TypedInput coordType colorType I)
    (hcolors : Function.Surjective colorType) : a.completions.Nonempty := by
  obtain ⟨b, hb, heq⟩ := a.exists_extension hcolors
  exact ⟨b, (a.mem_completions b).mpr ⟨hb, heq⟩⟩

/-- There are at most as many typed completions as arbitrary complete tuples. -/
theorem card_completions_le (a : TypedInput coordType colorType I) :
    a.completions.card ≤ Fintype.card K ^ Fintype.card C := by
  classical
  simpa only [Fintype.card_fun] using Finset.card_le_univ a.completions

end TypedInput

namespace TypedPalette

variable {coordType : C → Θ} {colorType : K → Θ}
variable [Fintype C] [Fintype K]

/-- The typed completions which also belong to the palette. -/
noncomputable def allowedCompletions (P : TypedPalette coordType colorType)
    {I : Finset C} (a : TypedInput coordType colorType I) : Finset (C → K) := by
  classical
  exact a.completions.filter fun b => b ∈ P.allowed

@[simp] theorem mem_allowedCompletions (P : TypedPalette coordType colorType)
    {I : Finset C} (a : TypedInput coordType colorType I) (b : C → K) :
    b ∈ P.allowedCompletions a ↔ b ∈ P.allowed ∧ ∀ i : I, b i = a.color i := by
  classical
  simp only [allowedCompletions, Finset.mem_filter, TypedInput.mem_completions]
  constructor
  · exact fun h => ⟨h.2, h.1.2⟩
  · exact fun h => ⟨⟨P.wellTyped b h.1, h.2⟩, h.1⟩

theorem allowedCompletions_subset (P : TypedPalette coordType colorType)
    {I : Finset C} (a : TypedInput coordType colorType I) :
    P.allowedCompletions a ⊆ a.completions := by
  classical
  exact Finset.filter_subset _ _

/-- The conditional fraction of allowed completions at a fixed typed input. -/
noncomputable def completionFraction (P : TypedPalette coordType colorType)
    {I : Finset C} (a : TypedInput coordType colorType I) : ℝ :=
  (P.allowedCompletions a).card / (a.completions.card : ℝ)

theorem completionFraction_nonneg (P : TypedPalette coordType colorType)
    {I : Finset C} (a : TypedInput coordType colorType I) :
    0 ≤ P.completionFraction a := by
  unfold completionFraction
  positivity

theorem completionFraction_le_one (P : TypedPalette coordType colorType)
    {I : Finset C} (a : TypedInput coordType colorType I)
    (hcolors : Function.Surjective colorType) : P.completionFraction a ≤ 1 := by
  have hden : (0 : ℝ) < a.completions.card := by
    exact_mod_cast Finset.card_pos.mpr (a.completions_nonempty hcolors)
  apply (div_le_one hden).mpr
  exact_mod_cast Finset.card_le_card (P.allowedCompletions_subset a)

/-- A positive completion fraction means exactly that an allowed extension exists.
This statement also handles empty color alphabets or empty completion sets. -/
theorem completionFraction_pos_iff (P : TypedPalette coordType colorType)
    {I : Finset C} (a : TypedInput coordType colorType I) :
    0 < P.completionFraction a ↔
      ∃ b ∈ P.allowed, ∀ i : I, b i = a.color i := by
  constructor
  · intro h
    have hcard : (P.allowedCompletions a).card ≠ 0 := by
      intro hz
      simp only [completionFraction, hz, Nat.cast_zero, zero_div, lt_self_iff_false] at h
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
    exact ⟨b, (P.mem_allowedCompletions a b).mp hb⟩
  · rintro ⟨b, hb, heq⟩
    have hmem : b ∈ P.allowedCompletions a :=
      (P.mem_allowedCompletions a b).mpr ⟨hb, heq⟩
    have hnum : (0 : ℝ) < (P.allowedCompletions a).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨b, hmem⟩
    have hden : (0 : ℝ) < a.completions.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨b, P.allowedCompletions_subset a hmem⟩
    exact div_pos hnum hden

/-- A nonzero completion fraction is uniformly bounded below by the reciprocal
of the total number of complete color tuples. -/
theorem completionFraction_lower_bound (P : TypedPalette coordType colorType)
    {I : Finset C} (a : TypedInput coordType colorType I)
    (h : ∃ b ∈ P.allowed, ∀ i : I, b i = a.color i) :
    (1 : ℝ) / (Fintype.card K ^ Fintype.card C : ℕ) ≤ P.completionFraction a := by
  obtain ⟨b, hb, heq⟩ := h
  have hmem : b ∈ P.allowedCompletions a :=
    (P.mem_allowedCompletions a b).mpr ⟨hb, heq⟩
  have hnum : (1 : ℝ) ≤ (P.allowedCompletions a).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨b, hmem⟩
  have hden : (0 : ℝ) < a.completions.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨b, P.allowedCompletions_subset a hmem⟩
  have hbound : (a.completions.card : ℝ) ≤ (Fintype.card K ^ Fintype.card C : ℕ) := by
    exact_mod_cast a.card_completions_le
  calc
    (1 : ℝ) / (Fintype.card K ^ Fintype.card C : ℕ) ≤ 1 / (a.completions.card : ℝ) :=
      one_div_le_one_div_of_le hden hbound
    _ ≤ P.completionFraction a := div_le_div_of_nonneg_right hnum hden.le

omit [Fintype C] [Fintype K] in
/-- The full-tuple formulation and the partial-input formulation agree when all
types have available colors. -/
theorem hasPositiveCompletion_iff_partial (P : TypedPalette coordType colorType)
    (masks : Set (Finset C)) (hcolors : Function.Surjective colorType) :
    P.HasPositiveCompletion masks ↔
      ∀ I ∈ masks, ∀ a : TypedInput coordType colorType I,
        ∃ b ∈ P.allowed, ∀ i : I, b i = a.color i := by
  constructor
  · intro hP I hI a
    obtain ⟨b, hb, heq⟩ := a.exists_extension hcolors
    obtain ⟨c, hc, hcb⟩ := hP I hI b hb
    exact ⟨c, hc, fun i => (hcb i i.property).trans (heq i)⟩
  · intro hP I hI a ha
    obtain ⟨b, hb, heq⟩ := hP I hI (TypedInput.ofTuple I a ha)
    exact ⟨b, hb, fun i hi => heq ⟨i, hi⟩⟩

/-- This is the quantitative interpretation of positive completion used for
finite palettes: one positive bound works simultaneously for every mask and
every typed input. No compactness or minimum convention is needed. -/
theorem hasPositiveCompletion_iff_uniform_fraction
    (P : TypedPalette coordType colorType) (masks : Set (Finset C))
    (hcolors : Function.Surjective colorType) :
    P.HasPositiveCompletion masks ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ I ∈ masks,
        ∀ a : TypedInput coordType colorType I, δ ≤ P.completionFraction a := by
  constructor
  · intro hP
    classical
    let : Nonempty (C → K) :=
      ⟨fun i => Classical.choose (hcolors (coordType i))⟩
    have hcount : 0 < Fintype.card K ^ Fintype.card C := by
      simpa only [Fintype.card_fun] using (Fintype.card_pos : 0 < Fintype.card (C → K))
    have hcount' : (0 : ℝ) < (Fintype.card K ^ Fintype.card C : ℕ) := by
      exact_mod_cast hcount
    refine ⟨1 / (Fintype.card K ^ Fintype.card C : ℕ), one_div_pos.mpr hcount', ?_⟩
    intro I hI a
    exact P.completionFraction_lower_bound a
      ((P.hasPositiveCompletion_iff_partial masks hcolors).mp hP I hI a)
  · rintro ⟨δ, hδ, hbound⟩
    apply (P.hasPositiveCompletion_iff_partial masks hcolors).mpr
    intro I hI a
    exact (P.completionFraction_pos_iff a).mp (hδ.trans_le (hbound I hI a))

end TypedPalette

end GeneralUniformTuran
