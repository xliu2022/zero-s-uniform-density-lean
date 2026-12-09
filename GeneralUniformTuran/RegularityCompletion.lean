module

public import GeneralUniformTuran.Foundations.Density
public import GeneralUniformTuran.TestSystem
public import GeneralUniformTuran.HostCompletionRepair
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Actual input cylinders for arbitrary test systems

The accepted tuples depend only on covered positions. Splitting an injective
tuple into its covered restriction and an injection into the unused vertices
gives the exact raw-cylinder count, including empty covered sets and empty
complements. No geometric counting estimate is an input to this identity.
-/

@[expose] public section

namespace GeneralUniformTuran.RegularityCompletion

open scoped BigOperators Classical

noncomputable section

variable {r : ℕ} {V : Type*}

/-- Positions seen by at least one of the native tests. -/
def coveredPositions (S : TestSystem r) : Finset (Fin r) := S.biUnion id

@[simp] theorem mem_coveredPositions (S : TestSystem r) (i : Fin r) :
    i ∈ coveredPositions S ↔ ∃ U ∈ S, i ∈ U := by
  simp [coveredPositions]

theorem subset_coveredPositions (S : TestSystem r) (U : S) :
    U.val ⊆ coveredPositions S := by
  intro i hi
  exact (mem_coveredPositions S i).mpr ⟨U.val, U.property, hi⟩

/-- Restrict an actual distinct tuple to covered positions. -/
def restrictTuple (C : Finset (Fin r)) (x : Fin r ↪ V) : C ↪ V :=
  (Function.Embedding.subtype (· ∈ C)).trans x

@[simp] theorem restrictTuple_apply (C : Finset (Fin r)) (x : Fin r ↪ V) (i : C) :
    restrictTuple C x i = x i.val := rfl

/-- Splitting an injection records the covered vertices first and then
embeds uncovered positions into their complement. -/
def splitTuple (C : Finset (Fin r)) :
    (Fin r ↪ V) ≃ Σ u : C ↪ V, {i : Fin r // i ∉ C} ↪ ↥(Set.range u)ᶜ :=
  (Equiv.embeddingCongr (Equiv.sumCompl fun i : Fin r => i ∈ C).symm
    (Equiv.refl V)).trans Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted

@[simp] theorem splitTuple_fst (C : Finset (Fin r)) (x : Fin r ↪ V) :
    (splitTuple C x).1 = restrictTuple C x := rfl

@[simp] theorem splitTuple_symm_covered (C : Finset (Fin r))
    (u : C ↪ V) (v : {i : Fin r // i ∉ C} ↪ ↥(Set.range u)ᶜ) (i : C) :
    (splitTuple C).symm ⟨u, v⟩ i.val = u i := by
  exact congrArg (fun z => z.1 i) ((splitTuple C).apply_symm_apply ⟨u, v⟩)

@[simp] theorem splitTuple_symm_uncovered (C : Finset (Fin r))
    (u : C ↪ V) (v : {i : Fin r // i ∉ C} ↪ ↥(Set.range u)ᶜ)
    (i : {i : Fin r // i ∉ C}) :
    (splitTuple C).symm ⟨u, v⟩ i.val = (v i).val := by
  exact congrArg (fun z => (z.2 i).val) ((splitTuple C).apply_symm_apply ⟨u, v⟩)

/-- The native test relations evaluated on just the covered vertices. -/
def inputAccepted (S : TestSystem r) (Q : TestSystem.Relations S V)
    (u : coveredPositions S ↪ V) : Prop :=
  ∀ U : S, (fun i : U.val => u ⟨i.val, subset_coveredPositions S U i.property⟩) ∈ Q U

section Finite

variable [Fintype V] [DecidableEq V]

theorem mem_domain_iff_inputAccepted (S : TestSystem r) (Q : TestSystem.Relations S V)
    (x : Fin r ↪ V) :
    x ∈ TestSystem.domain S Q ↔ inputAccepted S Q (restrictTuple (coveredPositions S) x) := by
  rw [TestSystem.mem_domain]
  rfl

/-- The complete cylinder is the dependent union of its genuine input fibers.
Each fiber is all injective choices from the vertices not already used. -/
def cylinderEquiv (S : TestSystem r) (Q : TestSystem.Relations S V) :
    ↥(TestSystem.domain S Q) ≃
      Σ u : {u : coveredPositions S ↪ V // inputAccepted S Q u},
        {i : Fin r // i ∉ coveredPositions S} ↪ ↥(Set.range u.val)ᶜ :=
  (Equiv.subtypeEquiv (splitTuple (coveredPositions S))
    (fun x => by rw [splitTuple_fst]; exact mem_domain_iff_inputAccepted S Q x)).trans
      (Equiv.subtypeSigmaEquiv _ (inputAccepted S Q))

/-- Every accepted covered tuple has the same number of raw completions. -/
theorem raw_completion_card (S : TestSystem r) (u : coveredPositions S ↪ V) :
    Fintype.card ({i : Fin r // i ∉ coveredPositions S} ↪ ↥(Set.range u)ᶜ) =
      (Fintype.card V - (coveredPositions S).card).descFactorial
        (r - (coveredPositions S).card) := by
  simp only [Fintype.card_embedding_eq, Fintype.card_compl_set, Fintype.card_range,
    Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin]

/-- Exact raw-cylinder size for every test system. In particular, uncovered
positions are not accidentally frozen by the relations. -/
theorem raw_cylinder_card (S : TestSystem r) (Q : TestSystem.Relations S V) :
    (TestSystem.domain S Q).card =
      Fintype.card {u : coveredPositions S ↪ V // inputAccepted S Q u} *
        (Fintype.card V - (coveredPositions S).card).descFactorial
          (r - (coveredPositions S).card) := by
  calc
    _ = Fintype.card ↥(TestSystem.domain S Q) := (Fintype.card_coe _).symm
    _ = _ := by
      rw [Fintype.card_congr (cylinderEquiv S Q), Fintype.card_sigma]
      simp only [raw_completion_card, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

/-- Impose prescribed cluster roles only where a native test can see them.
The additional face-cell constraints are retained in `Q`. -/
def withClusterRoles {K : Type*} (S : TestSystem r) (Q : TestSystem.Relations S V)
    (cluster : V → K) (κ : coveredPositions S → K) : TestSystem.Relations S V :=
  fun U => (Q U).filter fun t =>
    ∀ i : U.val, cluster (t i) = κ ⟨i.val, subset_coveredPositions S U i.property⟩

omit [Fintype V] [DecidableEq V] in
theorem inputAccepted_withClusterRoles {K : Type*}
    (S : TestSystem r) (Q : TestSystem.Relations S V)
    (cluster : V → K) (κ : coveredPositions S → K) (u : coveredPositions S ↪ V) :
    inputAccepted S (withClusterRoles S Q cluster κ) u ↔
      inputAccepted S Q u ∧ ∀ i, cluster (u i) = κ i := by
  constructor
  · intro h
    constructor
    · intro U
      exact (Finset.mem_filter.mp (h U)).1
    · intro i
      obtain ⟨U, hU, hi⟩ := (mem_coveredPositions S i.val).mp i.property
      exact (Finset.mem_filter.mp (h ⟨U, hU⟩)).2 ⟨i.val, hi⟩
  · rintro ⟨hQ, hroles⟩ U
    exact Finset.mem_filter.mpr ⟨hQ U, fun i => hroles _⟩

/-- The role-constrained cylinder imposes the prescribed clusters on exactly
the covered positions and adds no condition on uncovered positions. -/
theorem mem_domain_withClusterRoles {K : Type*}
    (S : TestSystem r) (Q : TestSystem.Relations S V)
    (cluster : V → K) (κ : coveredPositions S → K) (x : Fin r ↪ V) :
    x ∈ TestSystem.domain S (withClusterRoles S Q cluster κ) ↔
      x ∈ TestSystem.domain S Q ∧ ∀ i : coveredPositions S, cluster (x i.val) = κ i := by
  rw [mem_domain_iff_inputAccepted, inputAccepted_withClusterRoles,
    mem_domain_iff_inputAccepted]
  rfl

end Finite

/-- At one uncovered position, avoiding all previously used clusters costs
at most an `r/t` fraction of the injective vertex choices. -/
theorem completion_factor_comparison {t c k R : ℕ} (m : ℕ)
    (ht : 0 < t) (hRt : R ≤ t) (hck : c + k ≤ R) :
    (1 - (R : ℝ) / t) * ((t * m - c - k : ℕ) : ℝ) ≤
      ((t - c - k : ℕ) : ℝ) * m := by
  have htReal : 0 < (t : ℝ) := by exact_mod_cast ht
  have hp : 0 ≤ 1 - (R : ℝ) / t := by
    have hdiv : (R : ℝ) / t ≤ 1 :=
      (div_le_one htReal).mpr (by exact_mod_cast hRt)
    linarith
  have hraw : ((t * m - c - k : ℕ) : ℝ) ≤ (t : ℝ) * m := by
    exact_mod_cast (Nat.sub_le (t * m - c) k).trans (Nat.sub_le (t * m) c)
  have hfree : ((t - R : ℕ) : ℝ) ≤ ((t - c - k : ℕ) : ℝ) := by
    exact_mod_cast (show t - R ≤ t - c - k by omega)
  calc
    _ ≤ (1 - (R : ℝ) / t) * ((t : ℝ) * m) := mul_le_mul_of_nonneg_left hraw hp
    _ = ((t - R : ℕ) : ℝ) * m := by
      rw [Nat.cast_sub hRt]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hfree (Nat.cast_nonneg m)

/-- The one-step comparison multiplies over all uncovered coordinates. -/
theorem completion_product_comparison {t c q R : ℕ} (m : ℕ)
    (ht : 0 < t) (hRt : R ≤ t) (hcq : c + q ≤ R) :
    (1 - (R : ℝ) / t)^q * ((t * m - c).descFactorial q : ℝ) ≤
      ((t - c).descFactorial q : ℝ) * (m : ℝ)^q := by
  have hp : 0 ≤ 1 - (R : ℝ) / t := by
    have hdiv : (R : ℝ) / t ≤ 1 :=
      (div_le_one (by exact_mod_cast ht : (0 : ℝ) < t)).mpr (by exact_mod_cast hRt)
    linarith
  induction q with
  | zero => simp
  | succ q ih =>
    have hprior := ih (by omega)
    have hstep := completion_factor_comparison m ht hRt (show c + q ≤ R by omega)
    have hproduct := mul_le_mul hstep hprior
      (mul_nonneg (pow_nonneg hp q) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg m))
    simp only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    convert hproduct using 1 <;> ring

/-- The relative crossing loss is at most `r²/t`, independently of how many
covered inputs satisfy the lower-face constraints. -/
theorem completion_ratio_lower {t c q R : ℕ} (m : ℕ)
    (ht : 0 < t) (hRt : R ≤ t) (hcq : c + q ≤ R) :
    (1 - (R : ℝ)^2 / t) * ((t * m - c).descFactorial q : ℝ) ≤
      ((t - c).descFactorial q : ℝ) * (m : ℝ)^q := by
  have htReal : 0 < (t : ℝ) := by exact_mod_cast ht
  have hdiv : (R : ℝ) / t ≤ 1 := (div_le_one htReal).mpr (by exact_mod_cast hRt)
  have hbern := one_add_mul_le_pow (by linarith : -2 ≤ -((R : ℝ) / t)) q
  have hq : (q : ℝ) ≤ R := by exact_mod_cast (show q ≤ R by omega)
  have hqr := mul_le_mul_of_nonneg_right hq (div_nonneg (Nat.cast_nonneg R) htReal.le)
  have hcoeff : 1 - (R : ℝ)^2 / t ≤ (1 - (R : ℝ) / t)^q := by
    have heq : (R : ℝ)^2 / t = (R : ℝ) * ((R : ℝ) / t) := by ring
    rw [heq]
    simpa only [sub_eq_add_neg, mul_neg] using le_trans
      (by linarith : 1 + (R : ℝ) * (-((R : ℝ) / t)) ≤
        1 + (q : ℝ) * (-((R : ℝ) / t))) hbern
  exact (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)).trans
    (completion_product_comparison m ht hRt hcq)

section EqualClusters

variable {K W : Type*} [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]

/-- The part of a genuine test cylinder with pairwise distinct cluster labels. -/
def crossingCylinder (S : TestSystem r) (Q : TestSystem.Relations S (K × W)) :
    Finset (Fin r ↪ K × W) :=
  (TestSystem.domain S Q).filter fun x => Function.Injective (fun i => (x i).1)

@[simp] theorem mem_crossingCylinder (S : TestSystem r)
    (Q : TestSystem.Relations S (K × W)) (x : Fin r ↪ K × W) :
    x ∈ crossingCylinder S Q ↔
      x ∈ TestSystem.domain S Q ∧ Function.Injective (fun i => (x i).1) := by
  simp [crossingCylinder]

/-- Admissible covered vertices, with their distinct fixed cluster roles. -/
abbrev InputData (S : TestSystem r) (Q : TestSystem.Relations S (K × W))
    (κ : coveredPositions S ↪ K) :=
  {u : coveredPositions S ↪ K × W //
    inputAccepted S (withClusterRoles S Q Prod.fst κ) u}

/-- The free choices are distinct clusters outside the fixed cluster set,
and one vertex of the common cluster type at every uncovered position. -/
abbrev CrossingData (S : TestSystem r) (Q : TestSystem.Relations S (K × W))
    (κ : coveredPositions S ↪ K) :=
  InputData S Q κ ×
    ({i : Fin r // i ∉ coveredPositions S} ↪ ↥(Set.range κ)ᶜ) ×
      ({i : Fin r // i ∉ coveredPositions S} → W)

omit [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W] in
theorem inputData_roles (S : TestSystem r) (Q : TestSystem.Relations S (K × W))
    (κ : coveredPositions S ↪ K) (u : InputData S Q κ) (i : coveredPositions S) :
    (u.val i).1 = κ i :=
  ((inputAccepted_withClusterRoles S Q Prod.fst κ u.val).mp u.property).2 i

/-- Reconstruct a real crossing tuple from covered vertices and free choices. -/
def assembleCrossing (S : TestSystem r) (Q : TestSystem.Relations S (K × W))
    (κ : coveredPositions S ↪ K) (data : CrossingData S Q κ) : Fin r ↪ K × W where
  toFun i := ((splitTuple (coveredPositions S)).symm ⟨κ, data.2.1⟩ i,
    if hi : i ∈ coveredPositions S then (data.1.val ⟨i, hi⟩).2 else data.2.2 ⟨i, hi⟩)
  inj' _i _j hij := ((splitTuple (coveredPositions S)).symm ⟨κ, data.2.1⟩).injective
    (congrArg Prod.fst hij)

omit [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W] in
theorem restrict_assembleCrossing (S : TestSystem r)
    (Q : TestSystem.Relations S (K × W)) (κ : coveredPositions S ↪ K)
    (data : CrossingData S Q κ) :
    restrictTuple (coveredPositions S) (assembleCrossing S Q κ data) = data.1.val := by
  apply Function.Embedding.ext
  intro i
  apply Prod.ext
  · change (splitTuple (coveredPositions S)).symm ⟨κ, data.2.1⟩ i.val = _
    rw [splitTuple_symm_covered]
    exact (inputData_roles S Q κ data.1 i).symm
  · change (if hi : i.val ∈ coveredPositions S then (data.1.val ⟨i.val, hi⟩).2
      else data.2.2 ⟨i.val, hi⟩) = (data.1.val i).2
    simp only [dite_eq_left i.property]

theorem assembleCrossing_mem (S : TestSystem r)
    (Q : TestSystem.Relations S (K × W)) (κ : coveredPositions S ↪ K)
    (data : CrossingData S Q κ) :
    assembleCrossing S Q κ data ∈
      crossingCylinder S (withClusterRoles S Q Prod.fst κ) := by
  rw [mem_crossingCylinder, mem_domain_iff_inputAccepted, restrict_assembleCrossing]
  exact ⟨data.1.property, ((splitTuple (coveredPositions S)).symm ⟨κ, data.2.1⟩).injective⟩

/-- Read the free cluster and vertex choices from an actual crossing tuple. -/
def splitCrossing (S : TestSystem r) (Q : TestSystem.Relations S (K × W))
    (κ : coveredPositions S ↪ K)
    (x : ↥(crossingCylinder S (withClusterRoles S Q Prod.fst κ))) : CrossingData S Q κ := by
  let u : InputData S Q κ := ⟨restrictTuple (coveredPositions S) x.val,
    (mem_domain_iff_inputAccepted S _ x.val).mp
      ((mem_crossingCylinder S _ x.val).mp x.property).1⟩
  have hinj := ((mem_crossingCylinder S _ x.val).mp x.property).2
  let free : {i : Fin r // i ∉ coveredPositions S} ↪ ↥(Set.range κ)ᶜ :=
    { toFun := fun i => ⟨(x.val i.val).1, by
        rintro ⟨j, hj⟩
        have heq : j.val = i.val := hinj ((inputData_roles S Q κ u j).trans hj)
        exact i.property (heq ▸ j.property)⟩
      inj' := fun i j hij => Subtype.ext (hinj (congrArg Subtype.val hij)) }
  exact ⟨u, free, fun i => (x.val i.val).2⟩

theorem assemble_splitCrossing (S : TestSystem r)
    (Q : TestSystem.Relations S (K × W)) (κ : coveredPositions S ↪ K)
    (x : ↥(crossingCylinder S (withClusterRoles S Q Prod.fst κ))) :
    assembleCrossing S Q κ (splitCrossing S Q κ x) = x.val := by
  apply Function.Embedding.ext
  intro i
  apply Prod.ext
  · by_cases hi : i ∈ coveredPositions S
    · change (splitTuple (coveredPositions S)).symm
        ⟨κ, (splitCrossing S Q κ x).2.1⟩ (⟨i, hi⟩ : coveredPositions S).val = _
      rw [splitTuple_symm_covered]
      exact (inputData_roles S Q κ (splitCrossing S Q κ x).1 ⟨i, hi⟩).symm
    · change (splitTuple (coveredPositions S)).symm
        ⟨κ, (splitCrossing S Q κ x).2.1⟩
          (⟨i, hi⟩ : {i : Fin r // i ∉ coveredPositions S}).val = _
      rw [splitTuple_symm_uncovered]
      rfl
  · change (if _ : i ∈ coveredPositions S then (x.val i).2 else (x.val i).2) = _
    split_ifs <;> rfl

theorem split_assembleCrossing (S : TestSystem r)
    (Q : TestSystem.Relations S (K × W)) (κ : coveredPositions S ↪ K)
    (data : CrossingData S Q κ) :
    splitCrossing S Q κ ⟨assembleCrossing S Q κ data, assembleCrossing_mem S Q κ data⟩ =
      data := by
  apply Prod.ext
  · apply Subtype.ext
    exact restrict_assembleCrossing S Q κ data
  · apply Prod.ext
    · apply Function.Embedding.ext
      intro i
      apply Subtype.ext
      change (splitTuple (coveredPositions S)).symm ⟨κ, data.2.1⟩ i.val = (data.2.1 i).val
      exact splitTuple_symm_uncovered _ _ _ i
    · funext i
      change (if hi : i.val ∈ coveredPositions S then (data.1.val ⟨i.val, hi⟩).2
        else data.2.2 ⟨i.val, hi⟩) = data.2.2 i
      simp only [dite_eq_right i.property]

/-- The exact crossing-cylinder decomposition into an accepted input, free
distinct clusters, and free vertices inside those clusters. -/
def crossingCylinderEquiv (S : TestSystem r) (Q : TestSystem.Relations S (K × W))
    (κ : coveredPositions S ↪ K) :
    ↥(crossingCylinder S (withClusterRoles S Q Prod.fst κ)) ≃ CrossingData S Q κ where
  toFun := splitCrossing S Q κ
  invFun data := ⟨assembleCrossing S Q κ data, assembleCrossing_mem S Q κ data⟩
  left_inv x := Subtype.ext (assemble_splitCrossing S Q κ x)
  right_inv := split_assembleCrossing S Q κ

/-- Exact crossing-cylinder size, with no factorial overcount. The formula
also includes the cases with no covered or no uncovered positions. -/
theorem crossing_cylinder_card (S : TestSystem r) (Q : TestSystem.Relations S (K × W))
    (κ : coveredPositions S ↪ K) :
    (crossingCylinder S (withClusterRoles S Q Prod.fst κ)).card =
      Fintype.card (InputData S Q κ) *
        (Fintype.card K - (coveredPositions S).card).descFactorial
          (r - (coveredPositions S).card) *
        Fintype.card W ^ (r - (coveredPositions S).card) := by
  calc
    _ = Fintype.card ↥(crossingCylinder S (withClusterRoles S Q Prod.fst κ)) :=
      (Fintype.card_coe _).symm
    _ = _ := by
      rw [Fintype.card_congr (crossingCylinderEquiv S Q κ)]
      simp only [CrossingData, Fintype.card_prod, Fintype.card_embedding_eq,
        Fintype.card_compl_set, Fintype.card_range, Fintype.card_subtype_compl,
        Fintype.card_coe, Fintype.card_fin, Fintype.card_fun, Nat.mul_assoc]

/-- The actual native cylinder satisfies the relative crossing-volume bound
used by the host-completion argument. No cylinder-count premise remains. -/
theorem crossing_cylinder_relative_lower (S : TestSystem r)
    (Q : TestSystem.Relations S (K × W)) (κ : coveredPositions S ↪ K)
    (hK : 0 < Fintype.card K) (hrK : r ≤ Fintype.card K) :
    (1 - (r : ℝ)^2 / Fintype.card K) *
        (TestSystem.domain S (withClusterRoles S Q Prod.fst κ)).card ≤
      ((crossingCylinder S (withClusterRoles S Q Prod.fst κ)).card : ℝ) := by
  have hc : (coveredPositions S).card ≤ r := by
    simpa using Finset.card_le_univ (coveredPositions S)
  have hratio := completion_ratio_lower (Fintype.card W) hK hrK
    (show (coveredPositions S).card + (r - (coveredPositions S).card) ≤ r by omega)
  rw [raw_cylinder_card, crossing_cylinder_card]
  simp only [Fintype.card_prod, Nat.cast_mul, Nat.cast_pow]
  convert mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg (Fintype.card (InputData S Q κ)))
    using 1 <;> ring

/-- Native density and a counted partition of the genuine crossing cylinder
give the host-completion bound. The relative crossing estimate is proved
above, including any uncovered positions; it is not a hypothesis here. -/
theorem good_completion_probability_from_counted_cylinder
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {S : TestSystem r} {H : UniformTuran.UHypergraph r (K × W)}
    {d η b ε c : ℝ} (hH : Dense S d η H) (Q : TestSystem.Relations S (K × W))
    (κ : coveredPositions S ↪ K) (cells : Ω → Finset (Fin r ↪ K × W))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (cells i) (cells j))
    (hcover : Finset.univ.biUnion cells =
      crossingCylinder S (withClusterRoles S Q Prod.fst κ))
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hK : 0 < Fintype.card K) (hrK : r ≤ Fintype.card K)
    (hlarge : (r : ℝ)^2 / Fintype.card K ≤ d / 32)
    (hsize : c * (Fintype.card (K × W) : ℝ)^r ≤
      (crossingCylinder S (withClusterRoles S Q Prod.fst κ)).card)
    (hη : η ≤ d * c / 16)
    (hb : 0 < b) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hlo : ∀ i, (1 - ε) * b ≤ (cells i).card)
    (hhi : ∀ i, ((cells i).card : ℝ) ≤ (1 + ε) * b) :
    d / 4 ≤ (UniformTuran.Probability.FinLaw.uniform Ω).prob (fun i =>
      d / 2 ≤ HostCompletionRepair.cellDensity
        (fun x => UniformTuran.tupleImage x ∈ H.edges) (cells i)) := by
  apply HostCompletionRepair.good_completion_probability_of_dense_partition hH
    (withClusterRoles S Q Prod.fst κ) (crossingCylinder S _) cells
    (Finset.filter_subset _ _) hdisjoint hcover hd.1
    (by positivity : 0 ≤ (r : ℝ)^2 / Fintype.card K)
    (by linarith [hd.2] : (r : ℝ)^2 / Fintype.card K ≤ 1 / 2)
    hlarge (crossing_cylinder_relative_lower S Q κ hK hrK) _ hb hε hεsmall hlo hhi
  calc
    η * (Fintype.card (K × W) : ℝ)^r ≤
        (d * c / 16) * (Fintype.card (K × W) : ℝ)^r :=
      mul_le_mul_of_nonneg_right hη (by positivity)
    _ = (d / 16) * (c * (Fintype.card (K × W) : ℝ)^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsize (div_nonneg hd.1 (by norm_num))

end EqualClusters

end

end GeneralUniformTuran.RegularityCompletion
