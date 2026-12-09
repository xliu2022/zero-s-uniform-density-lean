module

public import UniformTuran.Probability.DisjointCoordinates
public import UniformTuran.Probability.Collisions

/-!
# Adaptive exposure in heterogeneous finite product spaces

Each actual face may have its own finite space and probability law. Splitting
the index set gives an exact finite Fubini identity for these original laws.
Consequently an old successful witness can be selected after seeing the old
coordinates, and a uniform continuation bound multiplies the old success
probability. The continuation law is proved to be the original product law;
no independence or conditional-law certificate is assumed.
-/

@[expose] public section

namespace GeneralUniformTuran.ProductExposure

open UniformTuran.Probability
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {β : ι → Type*} [∀ i, Fintype (β i)]

/-- Assignments to the coordinates already exposed. -/
abbrev Old (S : Finset ι) := (i : S) → β i.val

/-- Assignments to the coordinates that have not yet been exposed. -/
abbrev Future (S : Finset ι) := (i : {i : ι // i ∉ S}) → β i.val

/-- Reassemble two dependent coordinate blocks into a full assignment. -/
def assemble (S : Finset ι) (old : Old (β := β) S)
    (future : Future (β := β) S) : (i : ι) → β i :=
  fun i => if hi : i ∈ S then old ⟨i, hi⟩ else future ⟨i, hi⟩

omit [Fintype ι] [∀ i, Fintype (β i)] in
@[simp] theorem assemble_old (S : Finset ι) (old : Old (β := β) S)
    (future : Future (β := β) S) (i : S) :
    assemble S old future i.val = old i := by
  simp [assemble, i.property]

omit [Fintype ι] [∀ i, Fintype (β i)] in
@[simp] theorem assemble_future (S : Finset ι) (old : Old (β := β) S)
    (future : Future (β := β) S) (i : {i : ι // i ∉ S}) :
    assemble S old future i.val = future i := by
  simp [assemble, i.property]

omit [Fintype ι] [∀ i, Fintype (β i)] in
@[simp] theorem assemble_restrict (S : Finset ι) (x : (i : ι) → β i) :
    assemble S (fun i : S => x i.val) (fun i : {i : ι // i ∉ S} => x i.val) = x := by
  funext i
  simp [assemble]

/-- The original product law restricted to old coordinates. -/
abbrev oldLaw (μ : (i : ι) → FinLaw (β i)) (S : Finset ι) :
    FinLaw (Old (β := β) S) := FinLaw.pi (fun i : S => μ i.val)

/-- The original product law on the unexposed coordinates. -/
abbrev futureLaw (μ : (i : ι) → FinLaw (β i)) (S : Finset ι) :
    FinLaw (Future (β := β) S) :=
  FinLaw.pi (fun i : {i : ι // i ∉ S} => μ i.val)

/-- Finite Fubini for an arbitrary block of heterogeneous independent variables. -/
theorem expect_pi_split (μ : (i : ι) → FinLaw (β i)) (S : Finset ι)
    (f : ((i : ι) → β i) → ℝ) :
    (FinLaw.pi μ).expect f =
      (oldLaw μ S).expect (fun old =>
        (futureLaw μ S).expect (fun future => f (assemble S old future))) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) β
  have hw (x : (i : ι) → β i) :
      (∏ i : S, (μ i.val).weight (x i.val)) *
        (∏ i : {i : ι // i ∉ S}, (μ i.val).weight (x i.val)) =
          ∏ i, (μ i).weight (x i) := by
    convert Fintype.prod_subtype_mul_prod_subtype (fun i : ι => i ∈ S)
      (fun i => (μ i).weight (x i)) using 1
    congr 1
    exact Finset.prod_congr (by ext i; simp) (fun _ _ => rfl)
  simp only [FinLaw.expect, FinLaw.pi]
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro old _
  apply Finset.sum_congr rfl
  intro future _
  have hh := hw (assemble S old future)
  simp only [assemble_old, assemble_future] at hh
  change (∏ i, (μ i).weight (assemble S old future i)) *
    f (assemble S old future) = _
  rw [← hh]
  ring

/-- Exposure of an old block leaves the original product law in each future fiber. -/
theorem prob_pi_split (μ : (i : ι) → FinLaw (β i)) (S : Finset ι)
    (p : ((i : ι) → β i) → Prop) :
    (FinLaw.pi μ).prob p =
      (oldLaw μ S).expect (fun old =>
        (futureLaw μ S).prob (fun future => p (assemble S old future))) := by
  classical
  rw [FinLaw.prob_eq_expect, expect_pi_split]
  rfl

/-- The joint mass of a fixed old atom and a future event factors exactly. -/
theorem prob_old_atom_and_future (μ : (i : ι) → FinLaw (β i)) (S : Finset ι)
    (a : Old (β := β) S) (p : Future (β := β) S → Prop) :
    (FinLaw.pi μ).prob (fun x =>
      (fun i : S => x i.val) = a ∧ p (fun i : {i : ι // i ∉ S} => x i.val)) =
      (oldLaw μ S).weight a * (futureLaw μ S).prob p := by
  classical
  rw [prob_pi_split μ S]
  simp only [assemble_old, assemble_future]
  have h (old : Old (β := β) S) :
      (futureLaw μ S).prob (fun future => old = a ∧ p future) =
        if old = a then (futureLaw μ S).prob p else 0 := by
    by_cases h : old = a <;> simp [h, FinLaw.prob_false]
  simp_rw [h]
  simp [FinLaw.expect, mul_ite]

/-- Positive mass of a product atom forces positive mass in each coordinate. -/
theorem coordinate_weight_pos_of_pi_weight_pos (μ : (i : ι) → FinLaw (β i))
    (x : (i : ι) → β i) (hx : 0 < (FinLaw.pi μ).weight x) (i : ι) :
    0 < (μ i).weight (x i) := by
  have hne : (∏ j, (μ j).weight (x j)) ≠ 0 := ne_of_gt hx
  have hi := Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
  exact lt_of_le_of_ne ((μ i).weight_nonneg (x i)) (Ne.symm hi)

/-- Restricting a supported product atom produces a supported input assignment. -/
theorem restrict_weight_pos (μ : (i : ι) → FinLaw (β i)) (S : Finset ι)
    (x : (i : ι) → β i) (hx : 0 < (FinLaw.pi μ).weight x) :
    0 < (oldLaw μ S).weight (fun i : S => x i.val) := by
  change 0 < ∏ i : S, (μ i.val).weight (x i.val)
  exact Finset.prod_pos (fun i _ => coordinate_weight_pos_of_pi_weight_pos μ x hx i.val)

section LocalKernel

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The input coordinates of a local kernel map into the exposed block. -/
def inputEmbedding (S : Finset ι) (D : Finset κ) (f : κ ↪ ι)
    (hinput : ∀ j, j ∈ D ↔ f j ∈ S) : D ↪ S where
  toFun j := ⟨f j.val, (hinput j.val).mp j.property⟩
  inj' := by
    intro j k hjk
    exact Subtype.ext (f.injective (congrArg Subtype.val hjk))

/-- The head coordinates of a local kernel map into the unexposed block. -/
def headEmbedding (S : Finset ι) (D : Finset κ) (f : κ ↪ ι)
    (hinput : ∀ j, j ∈ D ↔ f j ∈ S) :
    {j : κ // j ∉ D} ↪ {i : ι // i ∉ S} where
  toFun j := ⟨f j.val, fun h => j.property ((hinput j.val).mpr h)⟩
  inj' := by
    intro j k hjk
    exact Subtype.ext (f.injective (congrArg Subtype.val hjk))

omit [Fintype ι] [Fintype κ] in
/-- The exposed local input has positive mass whenever the ambient old atom
has positive mass. This justifies the supported-input completion hypothesis. -/
theorem frozen_input_weight_pos (μ : (i : ι) → FinLaw (β i))
    (S : Finset ι) (D : Finset κ) (f : κ ↪ ι)
    (hinput : ∀ j, j ∈ D ↔ f j ∈ S)
    (old : Old (β := β) S) (hold : 0 < (oldLaw μ S).weight old) :
    0 < (oldLaw (fun j => μ (f j)) D).weight
      (fun j => old (inputEmbedding S D f hinput j)) := by
  change 0 < ∏ j : D, (μ (f j.val)).weight (old (inputEmbedding S D f hinput j))
  apply Finset.prod_pos
  intro j _
  exact coordinate_weight_pos_of_pi_weight_pos (fun i : S => μ i.val)
    old hold (inputEmbedding S D f hinput j)

/-- An indexed kernel, after freezing the old block, is averaged over exactly
its original head-coordinate laws. Unused future coordinates integrate out. -/
theorem prob_frozen_kernel_eq (μ : (i : ι) → FinLaw (β i))
    (S : Finset ι) (D : Finset κ) (f : κ ↪ ι)
    (hinput : ∀ j, j ∈ D ↔ f j ∈ S)
    (old : Old (β := β) S) (kernel : ((j : κ) → β (f j)) → Prop) :
    (futureLaw μ S).prob (fun future => kernel (fun j => assemble S old future (f j))) =
      (futureLaw (fun j => μ (f j)) D).prob (fun heads =>
        kernel (assemble D (fun j => old (inputEmbedding S D f hinput j)) heads)) := by
  classical
  have hv (future : Future (β := β) S) :
      (fun j => assemble S old future (f j)) =
        assemble D (fun j => old (inputEmbedding S D f hinput j))
          (fun j => future (headEmbedding S D f hinput j)) := by
    funext j
    by_cases hj : j ∈ D
    · have hf : f j ∈ S := (hinput j).mp hj
      simp [assemble, hj, hf, inputEmbedding]
    · have hf : f j ∉ S := fun h => hj ((hinput j).mpr h)
      simp [assemble, hj, hf, headEmbedding]
  rw [FinLaw.prob_eq_expect, FinLaw.prob_eq_expect]
  calc
    _ = (futureLaw μ S).expect (fun future =>
        if kernel (assemble D (fun j => old (inputEmbedding S D f hinput j))
          (fun j => future (headEmbedding S D f hinput j))) then 1 else 0) :=
      (futureLaw μ S).expect_congr (fun future => by rw [hv future])
    _ = _ := FinLaw.expect_pi_reindex_injective
      (fun i : {i : ι // i ∉ S} => μ i.val) (headEmbedding S D f hinput)
        (fun heads => if kernel
          (assemble D (fun j => old (inputEmbedding S D f hinput j)) heads)
          then (1 : ℝ) else 0)

/-- Product completion transfers to the actual conditional marginal on every
supported old atom, with possibly different laws for every actual variable. -/
theorem prob_frozen_kernel_ge (μ : (i : ι) → FinLaw (β i))
    (S : Finset ι) (D : Finset κ) (f : κ ↪ ι)
    (hinput : ∀ j, j ∈ D ↔ f j ∈ S)
    (old : Old (β := β) S) (hold : 0 < (oldLaw μ S).weight old)
    (kernel : ((j : κ) → β (f j)) → Prop) (ρ : ℝ)
    (hcomplete : ∀ input, 0 < (oldLaw (fun j => μ (f j)) D).weight input →
      ρ ≤ (futureLaw (fun j => μ (f j)) D).prob (fun heads =>
        kernel (assemble D input heads))) :
    ρ ≤ (futureLaw μ S).prob (fun future => kernel (fun j => assemble S old future (f j))) := by
  rw [prob_frozen_kernel_eq μ S D f hinput old kernel]
  exact hcomplete _ (frozen_input_weight_pos μ S D f hinput old hold)

end LocalKernel

/-- Once old coordinates are fixed, functions on disjoint head blocks are
mutually independent under the actual remaining product law. -/
theorem frozen_disjoint_functions_independent {η : Type*} [Fintype η]
    {γ : η → Type*} (μ : (i : ι) → FinLaw (β i)) (S : Finset ι)
    (blocks : η → Finset {i : ι // i ∉ S})
    (hblocks : ∀ j k, j ≠ k → Disjoint (blocks j) (blocks k))
    (f : (j : η) → Old (β := β) S →
      ((i : blocks j) → β i.val.val) → γ j) (old : Old (β := β) S) :
    (futureLaw μ S).Independent (fun j future => f j old (fun i => future i.val)) :=
  FinLaw.independent_pi_disjoint_functions (fun i : {i : ι // i ∉ S} => μ i.val)
    blocks hblocks (fun j => f j old)

/-- Inequalities need only hold on positive-mass atoms when averaging. -/
theorem expect_mono_on_support {Ω : Type*} [Fintype Ω] (μ : FinLaw Ω)
    {f g : Ω → ℝ} (h : ∀ x, 0 < μ.weight x → f x ≤ g x) :
    μ.expect f ≤ μ.expect g := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : μ.weight x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left
      (h x (lt_of_le_of_ne (μ.weight_nonneg x) (Ne.symm hx))) (μ.weight_nonneg x)

private theorem event_mono {Ω : Type*} [Fintype Ω] (μ : FinLaw Ω)
    {p q : Ω → Prop} (hpq : ∀ x, p x → q x) : μ.prob p ≤ μ.prob q := by
  classical
  rw [FinLaw.prob_eq_expect, FinLaw.prob_eq_expect]
  apply μ.expect_mono
  intro x
  by_cases h : p x
  · simp [h, hpq x h]
  · simp only [h, ite_false]
    split_ifs <;> norm_num

/-- A continuation bound on successful supported old atoms multiplies the old
success probability. Atoms of mass zero impose no hypothesis. -/
theorem prob_ge_of_continuation (μ : (i : ι) → FinLaw (β i)) (S : Finset ι)
    (oldSuccess : Old (β := β) S → Prop) (success : ((i : ι) → β i) → Prop)
    (δ : ℝ)
    (hcontinue : ∀ old, 0 < (oldLaw μ S).weight old → oldSuccess old →
      δ ≤ (futureLaw μ S).prob (fun future => success (assemble S old future))) :
    δ * (oldLaw μ S).prob oldSuccess ≤ (FinLaw.pi μ).prob success := by
  classical
  rw [prob_pi_split μ S success, (oldLaw μ S).prob_eq_expect oldSuccess,
    ← FinLaw.expect_const_mul]
  apply expect_mono_on_support
  intro old hold
  by_cases h : oldSuccess old
  · simpa [h] using hcontinue old hold h
  · simpa [h] using
      (futureLaw μ S).prob_nonneg (fun future => success (assemble S old future))

/-- Select a successful witness using only the already exposed assignment. -/
def chosenWitness {W : Type*} (good : W → Old (β := β) S → Prop)
    (old : {old : Old (β := β) S // ∃ w, good w old}) : W :=
  Classical.choose old.property

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)] in
theorem chosenWitness_good {W : Type*} (good : W → Old (β := β) S → Prop)
    (old : {old : Old (β := β) S // ∃ w, good w old}) :
    good (chosenWitness good old) old.val := Classical.choose_spec old.property

/-- Adaptive selection is allowed: only the witness selected on each supported
old atom must satisfy the continuation estimate. The final event remains an
existence event, so the selected witness can vary between old atoms. -/
theorem prob_adaptive_selection_ge {W : Type*}
    (μ : (i : ι) → FinLaw (β i)) (S : Finset ι)
    (good : W → Old (β := β) S → Prop)
    (continues : W → Old (β := β) S → Future (β := β) S → Prop) (δ : ℝ)
    (hcontinue : ∀ old, 0 < (oldLaw μ S).weight old →
      ∀ hgood : ∃ w, good w old,
        δ ≤ (futureLaw μ S).prob (continues (chosenWitness good ⟨old, hgood⟩) old)) :
    δ * (oldLaw μ S).prob (fun old => ∃ w, good w old) ≤
      (FinLaw.pi μ).prob (fun x => ∃ w,
        good w (fun i : S => x i.val) ∧
          continues w (fun i : S => x i.val) (fun i : {i : ι // i ∉ S} => x i.val)) := by
  apply prob_ge_of_continuation
  intro old hold hgood
  simp only [assemble_old, assemble_future]
  refine (hcontinue old hold hgood).trans (event_mono (futureLaw μ S) ?_)
  intro future hf
  exact ⟨chosenWitness good ⟨old, hgood⟩, chosenWitness_good good ⟨old, hgood⟩, hf⟩

/-- The usual all-witness hypothesis implies the adaptive selection bound. -/
theorem prob_exists_continuation_ge {W : Type*}
    (μ : (i : ι) → FinLaw (β i)) (S : Finset ι)
    (good : W → Old (β := β) S → Prop)
    (continues : W → Old (β := β) S → Future (β := β) S → Prop) (δ : ℝ)
    (hcontinue : ∀ old, 0 < (oldLaw μ S).weight old → ∀ w, good w old →
      δ ≤ (futureLaw μ S).prob (continues w old)) :
    δ * (oldLaw μ S).prob (fun old => ∃ w, good w old) ≤
      (FinLaw.pi μ).prob (fun x => ∃ w,
        good w (fun i : S => x i.val) ∧
          continues w (fun i : S => x i.val) (fun i : {i : ι // i ∉ S} => x i.val)) := by
  apply prob_adaptive_selection_ge
  intro old hold hgood
  exact hcontinue old hold _ (chosenWitness_good good ⟨old, hgood⟩)

/-- The multiplicative induction step `αᵢ = αᵢ₋₁ δᵢ`, with the actual old and
future laws obtained from the ambient dependent product. -/
theorem prob_exists_continuation_ge_mul {W : Type*}
    (μ : (i : ι) → FinLaw (β i)) (S : Finset ι)
    (good : W → Old (β := β) S → Prop)
    (continues : W → Old (β := β) S → Future (β := β) S → Prop)
    (α δ : ℝ) (hδ : 0 ≤ δ)
    (hold : α ≤ (oldLaw μ S).prob (fun old => ∃ w, good w old))
    (hcontinue : ∀ old, 0 < (oldLaw μ S).weight old → ∀ w, good w old →
      δ ≤ (futureLaw μ S).prob (continues w old)) :
    α * δ ≤ (FinLaw.pi μ).prob (fun x => ∃ w,
      good w (fun i : S => x i.val) ∧
        continues w (fun i : S => x i.val) (fun i : {i : ι // i ∉ S} => x i.val)) := by
  calc
    α * δ ≤ (oldLaw μ S).prob (fun old => ∃ w, good w old) * δ :=
      mul_le_mul_of_nonneg_right hold hδ
    _ = δ * (oldLaw μ S).prob (fun old => ∃ w, good w old) := mul_comm _ _
    _ ≤ _ := prob_exists_continuation_ge μ S good continues δ hcontinue

end
end GeneralUniformTuran.ProductExposure
