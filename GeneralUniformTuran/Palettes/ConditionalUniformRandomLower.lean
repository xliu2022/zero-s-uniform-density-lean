/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.RandomDiscrepancy

/-!
# Color-independent concentration after freezing an environment

A finite set of independent coordinates is split into an active block and
its complement. A bounded function of each active color may depend on the
entire complementary environment. Conditioning on that environment and then
averaging gives a concentration bound with no factor for the number of
colors, environments, or possible values of the bounded function.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette.ConditionalUniform

open UniformTuran.Probability
open scoped BigOperators

noncomputable section

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]

/-- The complementary coordinates that are frozen during one replacement. -/
abbrev Environment (S : Finset I) := {i : I // i ∉ S} → C

/-- Reassemble an active assignment and its complementary environment. -/
def assemble (S : Finset I) (active : S → C) (env : Environment (C := C) S) : I → C :=
  fun i => if hi : i ∈ S then active ⟨i, hi⟩ else env ⟨i, hi⟩

omit [Fintype I] [Fintype C] in
@[simp] theorem assemble_active (S : Finset I) (active : S → C)
    (env : Environment (C := C) S) (i : S) :
    assemble S active env i.val = active i := by simp [assemble, i.property]

omit [Fintype I] [Fintype C] in
@[simp] theorem assemble_environment (S : Finset I) (active : S → C)
    (env : Environment (C := C) S) (i : {i : I // i ∉ S}) :
    assemble S active env i.val = env i := by simp [assemble, i.property]

/-- Finite Fubini for the actual active/complement split of one product law. -/
theorem expect_pi_split (μ : FinLaw C) (S : Finset I) (f : (I → C) → ℝ) :
    (FinLaw.pi (fun _ : I => μ)).expect f =
      (FinLaw.pi (fun _ : {i : I // i ∉ S} => μ)).expect (fun env =>
        (FinLaw.pi (fun _ : S => μ)).expect (fun active => f (assemble S active env))) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : I => i ∈ S) (fun _ => C)
  have hw (x : I → C) :
      (∏ i : S, μ.weight (x i.val)) *
        (∏ i : {i : I // i ∉ S}, μ.weight (x i.val)) = ∏ i, μ.weight (x i) := by
    convert Fintype.prod_subtype_mul_prod_subtype (fun i : I => i ∈ S)
      (fun i => μ.weight (x i)) using 1
    congr 1
    exact Finset.prod_congr (by ext i; simp) (fun _ _ => rfl)
  calc
    _ = (FinLaw.pi (fun _ : S => μ)).expect (fun active =>
        (FinLaw.pi (fun _ : {i : I // i ∉ S} => μ)).expect
          (fun env => f (assemble S active env))) := by
      simp only [FinLaw.expect, FinLaw.pi]
      rw [← e.symm.sum_comp]
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro active _
      apply Finset.sum_congr rfl
      intro env _
      have hh := hw (assemble S active env)
      simp only [assemble_active, assemble_environment] at hh
      change (∏ i, μ.weight (assemble S active env i)) * f (assemble S active env) = _
      rw [← hh]
      ring
    _ = _ := FinLaw.expect_comm _ _ _

/-- A sum of active-coordinate contributions depending on a frozen environment. -/
def activeSum (S : Finset I) (F : Environment (C := C) S → S → C → ℝ)
    (env : Environment (C := C) S) (active : S → C) : ℝ :=
  ∑ i : S, F env i (active i)

/-- The actual conditional mean of `activeSum` in the frozen environment. -/
def conditionalMean (μ : FinLaw C) (S : Finset I)
    (F : Environment (C := C) S → S → C → ℝ) (env : Environment (C := C) S) : ℝ :=
  ∑ i : S, μ.expect (F env i)

omit [Fintype I] in
theorem expect_activeSum (μ : FinLaw C) (S : Finset I)
    (F : Environment (C := C) S → S → C → ℝ) (env : Environment (C := C) S) :
    (FinLaw.pi (fun _ : S => μ)).expect (activeSum S F env) =
      conditionalMean μ S F env := by
  unfold activeSum conditionalMean
  rw [FinLaw.expect_sum]
  exact Finset.sum_congr rfl (fun i _ => FinLaw.expect_pi_eval (fun _ : S => μ) i (F env i))

/-- The centered statistic is evaluated on the original complete coloring. -/
def centeredSum (μ : FinLaw C) (S : Finset I)
    (F : Environment (C := C) S → S → C → ℝ) (color : I → C) : ℝ :=
  activeSum S F (fun i => color i.val) (fun i => color i.val) -
    conditionalMean μ S F (fun i => color i.val)

omit [Fintype I] in
@[simp] theorem centeredSum_assemble (μ : FinLaw C) (S : Finset I)
    (F : Environment (C := C) S → S → C → ℝ)
    (env : Environment (C := C) S) (active : S → C) :
    centeredSum μ S F (assemble S active env) =
      activeSum S F env active - conditionalMean μ S F env := by
  simp [centeredSum]

omit [Fintype I] [DecidableEq I] [Fintype C] in
/-- The bounded difference is one, independently of the range of the color type. -/
theorem activeSum_boundedDifferences (S : Finset I)
    (F : Environment (C := C) S → S → C → ℝ)
    (hF : ∀ env i c, F env i c ∈ Set.Icc (0 : ℝ) 1)
    (env : Environment (C := C) S) :
    FinLaw.BoundedDifferences (activeSum S F env) (fun _ => 1) := by
  intro i x y hxy
  have hsum : activeSum S F env x - activeSum S F env y =
      F env i (x i) - F env i (y i) := by
    unfold activeSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single i
    · intro j _ hji
      rw [hxy j hji, sub_self]
    · simp
  rw [hsum, abs_le]
  constructor <;> linarith [(hF env i (x i)).1, (hF env i (x i)).2,
    (hF env i (y i)).1, (hF env i (y i)).2]

omit [Fintype I] in
/-- The two-sided tail for one actual frozen-environment sum. The variance
budget `N` can be any positive bound for the number of active coordinates. -/
theorem activeSum_abs_tail (μ : FinLaw C) (S : Finset I)
    (F : Environment (C := C) S → S → C → ℝ)
    (hF : ∀ env i c, F env i c ∈ Set.Icc (0 : ℝ) 1)
    (env : Environment (C := C) S) (N t : ℝ)
    (_hN : 0 < N) (hcard : (S.card : ℝ) ≤ N) (ht : 0 ≤ t) :
    (FinLaw.pi (fun _ : S => μ)).prob (fun active =>
      t < |activeSum S F env active - conditionalMean μ S F env|) ≤
        2 * Real.exp (-t ^ 2 / (2 * N)) := by
  classical
  by_cases hs : S.Nonempty
  · have hc : 0 < (S.card : ℝ) := by exact_mod_cast hs.card_pos
    have hv : 0 < ∑ _i : S, (1 : ℝ) ^ 2 := by simpa using hc
    let ν := FinLaw.pi (fun _ : S => μ)
    let f := activeSum S F env
    let m := conditionalMean μ S F env
    let bad : Bool → (S → C) → Prop := fun b x =>
      if b then t ≤ m - f x else t ≤ f x - m
    have hbd := activeSum_boundedDifferences S F hF env
    have hneg : FinLaw.BoundedDifferences (fun x => -f x) (fun _ : S => 1) := by
      intro i x y hxy
      simpa only [neg_sub_neg, abs_sub_comm] using hbd i x y hxy
    have hmean : ν.expect f = m := expect_activeSum μ S F env
    have hexp : Real.exp (-t ^ 2 / (2 * ∑ _i : S, (1 : ℝ) ^ 2)) ≤
        Real.exp (-t ^ 2 / (2 * N)) := by
      apply Real.exp_le_exp.mpr
      simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, mul_one]
      rw [neg_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
        (mul_le_mul_of_nonneg_left hcard (by norm_num)))
    have hbad (b : Bool) : ν.prob (bad b) ≤ Real.exp (-t ^ 2 / (2 * N)) := by
      cases b
      · have h := FinLaw.prob_lower_tail_boundedDifferences (fun _ : S => μ)
          (fun x => -f x) (fun _ => 1) (fun _ => by norm_num) hneg hv t ht
        have h' : ν.expect (fun x => -f x) = -m := by rw [FinLaw.expect_neg, hmean]
        change ν.prob (fun x => t ≤ ν.expect (fun x => -f x) - -f x) ≤ _ at h
        rw [h'] at h
        have hsame : ν.prob (bad false) = ν.prob (fun x => t ≤ -m - -f x) := by
          apply ν.prob_congr
          intro x
          simp only [bad, Bool.false_eq_true, ↓reduceIte, neg_sub_neg]
        rw [hsame]
        exact h.trans hexp
      · have h := FinLaw.prob_lower_tail_boundedDifferences (fun _ : S => μ)
          f (fun _ => 1) (fun _ => by norm_num) hbd hv t ht
        change ν.prob (fun x => t ≤ ν.expect f - f x) ≤ _ at h
        rw [hmean] at h
        exact h.trans hexp
    calc
      _ ≤ ν.prob (fun x => ∃ b, bad b x) := by
        apply ν.prob_mono
        intro x hx
        rcases lt_abs.mp hx with h | h
        · exact ⟨false, by simpa [bad] using h.le⟩
        · exact ⟨true, by dsimp [bad]; linarith⟩
      _ ≤ ∑ b, ν.prob (bad b) := ν.prob_exists_le_sum bad
      _ ≤ ∑ _b : Bool, Real.exp (-t ^ 2 / (2 * N)) :=
        Finset.sum_le_sum (fun b _ => hbad b)
      _ = _ := by simp
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    have hz (x : (∅ : Finset I) → C) :
        activeSum ∅ F env x - conditionalMean μ ∅ F env = 0 := by
      simp [activeSum, conditionalMean]
    have hfalse : (FinLaw.pi (fun _ : (∅ : Finset I) => μ)).prob
        (fun x => t < |activeSum ∅ F env x - conditionalMean μ ∅ F env|) = 0 := by
      have hevent : (fun x : (∅ : Finset I) → C =>
          t < |activeSum ∅ F env x - conditionalMean μ ∅ F env|) = fun _ => False := by
        funext x
        simp [hz x, not_lt_of_ge ht]
      rw [hevent, FinLaw.prob_false]
    rw [hfalse]
    positivity

/-- Conditioning costs no union factor for the possible environments. -/
theorem centeredSum_abs_tail (μ : FinLaw C) (S : Finset I)
    (F : Environment (C := C) S → S → C → ℝ)
    (hF : ∀ env i c, F env i c ∈ Set.Icc (0 : ℝ) 1)
    (N t : ℝ) (hN : 0 < N) (hcard : (S.card : ℝ) ≤ N) (ht : 0 ≤ t) :
    (FinLaw.pi (fun _ : I => μ)).prob (fun color => t < |centeredSum μ S F color|) ≤
      2 * Real.exp (-t ^ 2 / (2 * N)) := by
  classical
  rw [FinLaw.prob_eq_expect, expect_pi_split μ S]
  apply FinLaw.expect_le_const
  intro env
  have h := activeSum_abs_tail μ S F hF env N t hN hcard ht
  simpa only [FinLaw.prob_eq_expect, centeredSum_assemble] using h

/-- One actual coloring works for a finite family of different active blocks
and bounded environment-dependent functions. No colors or environments are
enumerated in the displayed probability budget. -/
theorem exists_supported_centeredSums {J : Type*} [Fintype J]
    (μ : FinLaw C) (S : J → Finset I)
    (F : (j : J) → Environment (C := C) (S j) → S j → C → ℝ)
    (hF : ∀ j env i c, F j env i c ∈ Set.Icc (0 : ℝ) 1)
    (N t : ℝ) (hN : 0 < N) (hcard : ∀ j, ((S j).card : ℝ) ≤ N) (ht : 0 ≤ t)
    (hsmall : (Fintype.card J : ℝ) * (2 * Real.exp (-t ^ 2 / (2 * N))) < 1) :
    ∃ color : I → C,
      0 < (FinLaw.pi (fun _ : I => μ)).weight color ∧
        ∀ j, |centeredSum μ (S j) (F j) color| ≤ t := by
  classical
  let ν := FinLaw.pi (fun _ : I => μ)
  let bad : J → (I → C) → Prop := fun j color => t < |centeredSum μ (S j) (F j) color|
  have hsum : (∑ j, ν.prob (bad j)) < 1 := by
    calc
      _ ≤ ∑ _j : J, 2 * Real.exp (-t ^ 2 / (2 * N)) :=
        Finset.sum_le_sum (fun j _ => centeredSum_abs_tail μ (S j) (F j)
          (hF j) N t hN (hcard j) ht)
      _ = (Fintype.card J : ℝ) * (2 * Real.exp (-t ^ 2 / (2 * N))) := by simp
      _ < 1 := hsmall
  obtain ⟨color, hpos, hcolor⟩ :=
    FaceDiscrepancy.exists_pos_forall_of_sum_prob_lt_one ν bad hsum
  exact ⟨color, hpos, fun j => le_of_not_gt (hcolor j)⟩

/-- Positive mass in a product law means every actual coordinate has positive
marginal mass, including weights on the boundary of the probability simplex. -/
theorem coordinate_weight_pos (μ : FinLaw C) {color : I → C}
    (hpos : 0 < (FinLaw.pi (fun _ : I => μ)).weight color) (i : I) :
    0 < μ.weight (color i) := by
  classical
  have hne : μ.weight (color i) ≠ 0 := by
    intro hz
    exact (ne_of_gt hpos) (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  exact lt_of_le_of_ne (μ.weight_nonneg _) (Ne.symm hne)

/-- A convenient form giving positive weight at every actual coordinate. -/
theorem exists_coordinate_supported_centeredSums {J : Type*} [Fintype J]
    (μ : FinLaw C) (S : J → Finset I)
    (F : (j : J) → Environment (C := C) (S j) → S j → C → ℝ)
    (hF : ∀ j env i c, F j env i c ∈ Set.Icc (0 : ℝ) 1)
    (N t : ℝ) (hN : 0 < N) (hcard : ∀ j, ((S j).card : ℝ) ≤ N) (ht : 0 ≤ t)
    (hsmall : (Fintype.card J : ℝ) * (2 * Real.exp (-t ^ 2 / (2 * N))) < 1) :
    ∃ color : I → C, (∀ i, 0 < μ.weight (color i)) ∧
      ∀ j, |centeredSum μ (S j) (F j) color| ≤ t := by
  obtain ⟨color, hpos, hgood⟩ :=
    exists_supported_centeredSums μ S F hF N t hN hcard ht hsmall
  exact ⟨color, coordinate_weight_pos μ hpos, hgood⟩

end
end GeneralUniformTuran.FinitePalette.ConditionalUniform
