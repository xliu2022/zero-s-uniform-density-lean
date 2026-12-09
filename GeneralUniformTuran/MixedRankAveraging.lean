module

public import GeneralUniformTuran.Palettes.ConditionalCompletion
public import GeneralUniformTuran.MixedRankAlphabet

/-!
# A fixed positive conditional probability from finite completion

The coordinate carrier is arbitrary, so all proper face ranks may occur
together. An actual completion matching the prescribed colors contributes
at least `|C|⁻¹` at each coordinate under the uniform color law. Thus one
fixed strictly positive number works simultaneously for every prescribed
mask and every input assignment. The existing exact conditional averaging
and telescoping results are imported unchanged from the uploaded survey.
-/

@[expose] public section

namespace GeneralUniformTuran.MixedRankAveraging

open GeneralUniformTuran.FinitePalette
open scoped BigOperators

noncomputable section

variable {ι C : Type*} [Fintype ι] [Fintype C] [Nonempty C]

/-- The common alphabet is sampled uniformly at every actual physical face. -/
def uniformWeight (C : Type*) [Fintype C] (_ : C) : ℝ :=
  (Fintype.card C : ℝ)⁻¹

theorem uniformWeight_pos (c : C) : 0 < uniformWeight C c := by
  unfold uniformWeight
  exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

theorem uniformWeight_probability : IsProbabilityWeight (uniformWeight C) := by
  refine ⟨fun c => (uniformWeight_pos c).le, ?_⟩
  simp only [uniformWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem uniformWeight_le_one (c : C) : uniformWeight C c ≤ 1 :=
  uniformWeight_probability.le_one c

/-- A conservative lower bound, independent of the mask and the input. -/
def uniformDensity (ι C : Type*) [Fintype ι] [Fintype C] : ℝ :=
  ((Fintype.card C : ℝ)⁻¹) ^ Fintype.card ι

theorem uniformDensity_pos : 0 < uniformDensity ι C := by
  unfold uniformDensity
  exact pow_pos (inv_pos.mpr (by exact_mod_cast Fintype.card_pos)) _

theorem uniformDensity_le_one : uniformDensity ι C ≤ 1 := by
  unfold uniformDensity
  apply pow_le_one₀
  · positivity
  · exact uniformWeight_le_one (Classical.choice (inferInstance : Nonempty C))

/-- One genuine allowed extension supplies a uniformly positive summand in
the conditional expectation. No host or realization statement is assumed. -/
theorem conditionalValue_uniform_lower_of_extension (P : FinitePalette ι C)
    (I : Finset ι) (a : ι → C)
    (hext : ∃ b ∈ P.tuples, ∀ i ∈ I, b i = a i) :
    uniformDensity ι C ≤ conditionalValue P (uniformWeight C) I a := by
  classical
  obtain ⟨b, hb, hba⟩ := hext
  have hcoord (i : ι) :
      (Fintype.card C : ℝ)⁻¹ ≤
        conditionalCoordinateWeight I a (uniformWeight C) i (b i) := by
    by_cases hi : i ∈ I
    · simpa only [conditionalCoordinateWeight, ite_eq_left hi, hba i hi,
        ite_true, uniformWeight] using uniformWeight_le_one (b i)
    · simp only [conditionalCoordinateWeight, ite_eq_right hi, uniformWeight, le_refl]
  have hprod : uniformDensity ι C ≤
      ∏ i, conditionalCoordinateWeight I a (uniformWeight C) i (b i) := by
    calc
      uniformDensity ι C = ∏ _i : ι, (Fintype.card C : ℝ)⁻¹ := by
        simp only [uniformDensity, Finset.prod_const, Finset.card_univ]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hcoord i)
  apply hprod.trans
  apply Finset.single_le_sum _ hb
  intro t _
  apply Finset.prod_nonneg
  intro i _
  unfold conditionalCoordinateWeight
  split_ifs <;> first | positivity | exact (uniformWeight_pos _).le

/-- Completion existence on an arbitrary family of masks gives one positive
density chosen before every mask and every actual input assignment. -/
theorem exists_positive_uniform_bound (P : FinitePalette ι C)
    (masks : Set (Finset ι))
    (hext : ∀ I ∈ masks, ∀ a : ι → C,
      ∃ b ∈ P.tuples, ∀ i ∈ I, b i = a i) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ I ∈ masks, ∀ a : ι → C, d ≤ conditionalValue P (uniformWeight C) I a := by
  refine ⟨uniformDensity ι C, uniformDensity_pos, uniformDensity_le_one, ?_⟩
  intro I hI a
  exact conditionalValue_uniform_lower_of_extension P I a (hext I hI a)

/-- The actual finite typed face palette has a fixed positive conditional
lower bound after the common-alphabet encoding. Different face ranks are
handled by that encoding, not identified with one another. -/
theorem facePalette_uniform_bound {r : ℕ} (P : FiniteFacePalette r)
    (masks : Set (Finset (ProperCoordinate r)))
    (hP : P.palette.HasPositiveCompletion masks) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ I ∈ masks, ∀ a : ProperCoordinate r → MixedRankAlphabet.Alphabet P,
        d ≤ conditionalValue (MixedRankAlphabet.finitePalette P)
          (uniformWeight (MixedRankAlphabet.Alphabet P)) I a := by
  exact exists_positive_uniform_bound (MixedRankAlphabet.finitePalette P) masks
    (MixedRankAlphabet.finitePalette_completion P masks hP)

end

end GeneralUniformTuran.MixedRankAveraging
