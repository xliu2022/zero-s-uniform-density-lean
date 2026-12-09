module

public import GeneralUniformTuran.PositionAddresses
public import GeneralUniformTuran.InputCylinder
public import GeneralUniformTuran.RegularityCompletion
public import UniformTuran.Regularity.AddressDensityBounds

/-!
# Native address cells for an arbitrary input downset

A local input condition reads the actual partition label of its vertex
set. Numerical coordinates start at size two; prescribed cluster roles
are imposed separately on exactly the covered positions. Compatible full
cluster assignments and full numerical labels index the native address
cells. Their disjoint union is proved to be the genuine crossing cylinder.
-/

@[expose] public section

namespace GeneralUniformTuran.AddressInputCells

open UniformTuran UniformTuran.Regularity PositionAddresses
open RegularityCompletion

noncomputable section

attribute [local instance] Classical.propDecidable

variable {r height : ℕ} {a : ℕ → ℕ} {K W : Type*}

/-- Full cluster assignments and full numerical labels extending the fixed
input. The values of `β` outside the input mask play no role. -/
abbrev Completion (S : TestFamily r) (κ : coveredPositions S ↪ K) (β : Labels r a) :=
  {z : (Fin r ↪ K) × Labels r a //
    (∀ i : coveredPositions S, z.1 i.val = κ i) ∧
      ∀ A ∈ inputNumericMask S, z.2 A = β A}

section NativeCells

variable [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
variable (P : LabelSystem (fun _ : K => W) a height) (hh : r - 1 ≤ height)

/-- Read the native address in position coordinates. -/
def readLabels (φ : Fin r ↪ K)
    (x : CrossingTuple (fun _ : K => W) (clusterSet φ)) : Labels r a :=
  (pushLabels φ).symm (P.realizedAddress (clusterSet φ) (r - 1) hh x)

/-- A genuine native full-address class in the ordered host tuple model. -/
def nativeCell (φ : Fin r ↪ K) (β : Labels r a) : Finset (Fin r ↪ K × W) :=
  (P.addressClass hh (pushLabels φ β)).image (PositionAddresses.orderedTuple φ)

@[simp] theorem nativeCell_card (φ : Fin r ↪ K) (β : Labels r a) :
    (nativeCell P hh φ β).card = (P.addressClass hh (pushLabels φ β)).card := by
  exact Finset.card_image_of_injective _ (PositionAddresses.orderedTuple_injective φ)

@[simp] theorem orderedTuple_mem_nativeCell (φ : Fin r ↪ K) (β : Labels r a)
    (x : CrossingTuple (fun _ : K => W) (clusterSet φ)) :
    PositionAddresses.orderedTuple φ x ∈ nativeCell P hh φ β ↔ readLabels P hh φ x = β := by
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    have hyx' := PositionAddresses.orderedTuple_injective φ hyx
    subst y
    rw [readLabels, (P.mem_addressClass).mp hy]
    exact (pushLabels φ).symm_apply_apply β
  · intro hx
    refine Finset.mem_image.mpr ⟨x, (P.mem_addressClass).mpr ?_, rfl⟩
    exact (Equiv.symm_apply_eq (pushLabels φ)).mp hx

theorem nativeCell_roles {φ : Fin r ↪ K} {β : Labels r a} {x : Fin r ↪ K × W}
    (hx : x ∈ nativeCell P hh φ β) (i : Fin r) : (x i).1 = φ i := by
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  rfl

/-- Distinct complete cluster/label records give disjoint actual cells. -/
theorem nativeCell_disjoint (z z' : (Fin r ↪ K) × Labels r a) (hne : z ≠ z') :
    Disjoint (nativeCell P hh z.1 z.2) (nativeCell P hh z'.1 z'.2) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  have hφ : z.1 = z'.1 := by
    apply Function.Embedding.ext
    intro i
    exact (nativeCell_roles P hh hx i).symm.trans (nativeCell_roles P hh hx' i)
  rcases z with ⟨φ, β⟩
  rcases z' with ⟨ψ, γ⟩
  dsimp at hφ
  subst ψ
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hβ : readLabels P hh φ y = β := by
    rw [readLabels, (P.mem_addressClass).mp hy]
    exact (pushLabels φ).symm_apply_apply β
  have hγ := (orderedTuple_mem_nativeCell P hh φ γ y).mp hx'
  exact hne (Prod.ext rfl (hβ.symm.trans hγ))

/-- A local vertex set has the given numerical partition label. Both the
cluster face and the native crossing tuple are read from that set. -/
def localLabelCondition (s : Finset (Σ _ : K, W)) (label : ℕ) : Prop :=
  ∃ (B : LayerFace K height) (y : CrossingTuple (fun _ : K => W) B.val),
    tupleVertices y = s ∧ (P.label B y).val = label

omit [Fintype K] [Fintype W] [DecidableEq W] in
/-- The existential description of the local cell reads exactly its own
label; neither the cluster face nor its tuple can be changed. -/
theorem localLabelCondition_tuple (B : LayerFace K height)
    (y : CrossingTuple (fun _ : K => W) B.val) (label : ℕ) :
    localLabelCondition P (tupleVertices y) label ↔ (P.label B y).val = label := by
  constructor
  · rintro ⟨C, z, hzy, hlabel⟩
    have hCB : C = B := by
      apply Subtype.ext
      simpa only [image_fst_tupleVertices] using congrArg (fun s => s.image Sigma.fst) hzy
    subst C
    have hzy' := tupleVertices_injective hzy
    subst z
    exact hlabel
  · intro h
    exact ⟨B, y, rfl, h⟩

/-- Actual local constraints used by `InputCylinder`. At singleton faces
this is vacuous; cluster roles are supplied by `withClusterRoles`. -/
def conditions (β : Labels r a) : InputCylinder.Conditions r (K × W) :=
  fun A x => ∀ hA : 2 ≤ A.val.card,
    localLabelCondition P (localVertices x) (β (ofProper A hA)).val

omit [Fintype K] [Fintype W] [DecidableEq W] in
theorem conditions_orderedTuple_numeric (φ : Fin r ↪ K)
    (x : CrossingTuple (fun _ : K => W) (clusterSet φ)) (β : Labels r a)
    (A : NumericFace r) :
    conditions P β (asProper A) (fun i => PositionAddresses.orderedTuple φ x i.val) ↔
      readLabels P hh φ x A = β A := by
  let B : LayerFace K height :=
    ⟨(mapFace φ A).val, (mapFace φ A).property.2.1,
      (mapFace φ A).property.2.2.trans hh⟩
  constructor
  · intro h
    have hc := h A.property.2.1
    change localLabelCondition P
      (localVertices (fun i : A.val => PositionAddresses.orderedTuple φ x i.val))
      (β A).val at hc
    rw [localVertices_orderedTuple] at hc
    have hl := (localLabelCondition_tuple P B (tupleRestrict (mapFace φ A).property.1 x)
      (β A).val).mp hc
    exact Fin.ext hl
  · intro h hA
    change localLabelCondition P
      (localVertices (fun i : A.val => PositionAddresses.orderedTuple φ x i.val)) (β A).val
    rw [localVertices_orderedTuple]
    apply (localLabelCondition_tuple P B (tupleRestrict (mapFace φ A).property.1 x)
      (β A).val).mpr
    exact congrArg Fin.val h

omit [DecidableEq W] in
/-- The original input cylinder fixes exactly the numerical input mask on
every genuine crossing tuple, for arbitrary mixtures of face sizes. -/
theorem orderedTuple_mem_inputCylinder (S : TestFamily r) (φ : Fin r ↪ K)
    (x : CrossingTuple (fun _ : K => W) (clusterSet φ)) (β : Labels r a) :
    PositionAddresses.orderedTuple φ x ∈ InputCylinder.cylinder S (conditions P β) ↔
      ∀ A ∈ inputNumericMask S, readLabels P hh φ x A = β A := by
  rw [InputCylinder.mem_cylinder]
  constructor
  · intro h A hA
    exact (conditions_orderedTuple_numeric P hh φ x β A).mp
      (h (asProper A) ((mem_inputNumericMask S A).mp hA))
  · intro h A hA hcard
    let B := ofProper A hcard
    have hB : B ∈ inputNumericMask S := by
      rw [mem_inputNumericMask, asProper_ofProper]
      exact hA
    have hc := (conditions_orderedTuple_numeric P hh φ x β B).mpr (h B hB)
    exact hc hcard

/-- Native cells indexed by all completions of the fixed input. -/
def cells (S : TestFamily r) (κ : coveredPositions S ↪ K) (β : Labels r a)
    (z : Completion S κ β) : Finset (Fin r ↪ K × W) := nativeCell P hh z.val.1 z.val.2

theorem cells_disjoint (S : TestFamily r) (κ : coveredPositions S ↪ K) (β : Labels r a)
    (z z' : Completion S κ β) (hne : z ≠ z') :
    Disjoint (cells P hh S κ β z) (cells P hh S κ β z') := by
  exact nativeCell_disjoint P hh z.val z'.val (fun h => hne (Subtype.ext h))

/-- The native full-address cells partition exactly the crossing part of
the original input cylinder, with no constraints on uncovered positions. -/
theorem cells_cover (S : TestFamily r) (κ : coveredPositions S ↪ K) (β : Labels r a) :
    Finset.univ.biUnion (cells P hh S κ β) =
      crossingCylinder S (withClusterRoles S
        (InputCylinder.relations S (conditions P β)) Prod.fst κ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, _, hxz⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxz
    have hread : readLabels P hh z.val.1 y = z.val.2 := by
      rw [readLabels, (P.mem_addressClass).mp hy]
      exact (pushLabels z.val.1).symm_apply_apply z.val.2
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_domain_withClusterRoles S _ Prod.fst κ _).mpr
      constructor
      · rw [InputCylinder.domain_relations]
        apply (orderedTuple_mem_inputCylinder P hh S z.val.1 y β).mpr
        intro A hA
        exact (congrFun hread A).trans (z.property.2 A hA)
      · exact z.property.1
    · exact z.val.1.injective
  · intro hx
    obtain ⟨hraw, hcross⟩ := Finset.mem_filter.mp hx
    obtain ⟨hin, hroles⟩ := (mem_domain_withClusterRoles S _ Prod.fst κ x).mp hraw
    rw [InputCylinder.domain_relations] at hin
    let φ : Fin r ↪ K := ⟨fun i => (x i).1, hcross⟩
    obtain ⟨y, hy⟩ := PositionAddresses.exists_orderedTuple_of_roles φ x (fun _ => rfl)
    have hlabels : ∀ A ∈ inputNumericMask S, readLabels P hh φ y A = β A := by
      apply (orderedTuple_mem_inputCylinder P hh S φ y β).mp
      simpa only [hy] using hin
    let z : Completion S κ β := ⟨(φ, readLabels P hh φ y), hroles, hlabels⟩
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, ?_⟩
    change x ∈ nativeCell P hh φ (readLabels P hh φ y)
    rw [← hy, orderedTuple_mem_nativeCell]

theorem cells_subset_crossingCylinder (S : TestFamily r) (κ : coveredPositions S ↪ K)
    (β : Labels r a) (z : Completion S κ β) :
    cells P hh S κ β z ⊆ crossingCylinder S (withClusterRoles S
      (InputCylinder.relations S (conditions P β)) Prod.fst κ) := by
  rw [← cells_cover P hh S κ β]
  exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ z)

omit [DecidableEq K] [Fintype W] [DecidableEq W] in
/-- Enough clusters suffice to complete every injective input assignment.
The numerical completion is the supplied full assignment itself. -/
theorem completion_nonempty (S : TestFamily r) (κ : coveredPositions S ↪ K)
    (β : Labels r a) (hrK : r ≤ Fintype.card K) : Nonempty (Completion S κ β) := by
  classical
  have hc : Fintype.card {i : Fin r // i ∉ coveredPositions S} ≤
      Fintype.card ↥(Set.range κ)ᶜ := by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_compl_set, Fintype.card_range, Fintype.card_coe]
    exact Nat.sub_le_sub_right hrK _
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le hc
  let φ := (splitTuple (coveredPositions S)).symm ⟨κ, v⟩
  exact ⟨⟨(φ, β), (fun i => splitTuple_symm_covered _ κ v i), fun _ _ => rfl⟩⟩

variable [Nonempty W]

/-- The common central size of every native full-address cell. -/
def cellCenter (r : ℕ) (a : ℕ → ℕ) (W : Type*) [Fintype W] : ℝ :=
  (Fintype.card W : ℝ)^r *
    DenseCounting.densityProduct r (AddressCounting.labelDensity a) (r - 1)

omit [Fintype K] [DecidableEq K] [DecidableEq W] in
theorem cellCenter_pos (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) :
    0 < cellCenter r a W := by
  exact mul_pos (pow_pos (by exact_mod_cast Fintype.card_pos) r)
    (AddressCounting.densityProduct_pos r (r - 1) ha)

/-- Equal-cluster counting gives the same multiplicative bounds for every
ordered cell, with no factorial normalization. -/
theorem nativeCell_card_bounds {ε μ : ℝ} {M : ℕ}
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ < 1)
    (ha : ∀ k, 2 ≤ k → k ≤ height → 0 < a k)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M height μ)
    (hrM : r ≤ M) (hr : 2 ≤ r) (φ : Fin r ↪ K) (β : Labels r a) :
    (1 - μ) * cellCenter r a W ≤ (nativeCell P hh φ β).card ∧
      (nativeCell P hh φ β).card ≤ (1 + μ) * cellCenter r a W := by
  have h := P.addressClass_card_bounds_equal hreg hε hμ ha
    (AddressCounting.uniformSmall_of_le hε hcount)
    (by simpa using hrM : (clusterSet φ).card ≤ M) (by omega : 1 ≤ r - 1)
    hh (pushLabels φ β) (Fintype.card W) (fun _ _ => rfl)
  simpa only [nativeCell_card, card_clusterSet, cellCenter, mul_assoc] using h

/-- Every actual native cell occupies the standard uniform positive
fraction of the full host tuple scale. -/
theorem nativeCell_fraction_bound {ε μ : ℝ} {M T : ℕ}
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ ≤ 1 / 100)
    (ha : ∀ k, 2 ≤ k → k ≤ height → 0 < a k)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M height μ)
    (hrM : r ≤ M) (hr : 2 ≤ r) (hT : 0 < T) (ht : Fintype.card K ≤ T)
    (hlabels : ∀ k, 2 ≤ k → k ≤ r - 1 → a k ≤ T)
    (φ : Fin r ↪ K) (β : Labels r a) :
    AddressDensityBounds.fraction T r (r - 1) * (Fintype.card (K × W) : ℝ)^r ≤
      (nativeCell P hh φ β).card := by
  have h := P.addressClass_fraction_bound hreg hε hμ ha hcount hrM
    (by omega : 1 ≤ r - 1) hh (card_clusterSet φ) (Fintype.card W) (fun _ => rfl)
    hT ht hlabels (pushLabels φ β)
  simpa only [nativeCell_card, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_prod] using h

include hh in
/-- One genuine compatible full cell already supplies a global lower
bound for the entire crossing input cylinder. -/
theorem crossingCylinder_fraction_bound {ε μ : ℝ} {M T : ℕ}
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ ≤ 1 / 100)
    (ha : ∀ k, 2 ≤ k → k ≤ height → 0 < a k)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M height μ)
    (hrM : r ≤ M) (hr : 2 ≤ r) (hT : 0 < T) (ht : Fintype.card K ≤ T)
    (hlabels : ∀ k, 2 ≤ k → k ≤ r - 1 → a k ≤ T)
    (S : TestFamily r) (κ : coveredPositions S ↪ K) (β : Labels r a)
    (hrK : r ≤ Fintype.card K) :
    AddressDensityBounds.fraction T r (r - 1) * (Fintype.card (K × W) : ℝ)^r ≤
      (crossingCylinder S (withClusterRoles S
        (InputCylinder.relations S (conditions P β)) Prod.fst κ)).card := by
  obtain ⟨z⟩ := completion_nonempty S κ β hrK
  exact (nativeCell_fraction_bound P hh hreg hε hμ ha hcount hrM hr hT ht hlabels
    z.val.1 z.val.2).trans (by
      exact_mod_cast Finset.card_le_card (cells_subset_crossingCylinder P hh S κ β z))

end NativeCells

end

end GeneralUniformTuran.AddressInputCells
