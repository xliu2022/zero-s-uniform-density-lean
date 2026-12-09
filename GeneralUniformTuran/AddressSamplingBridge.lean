module

public import GeneralUniformTuran.MaskCompletionSampling
public import GeneralUniformTuran.AddressInputCells

/-!
# Independent face labels and native address completions

The raw sampling experiment chooses the unused singleton clusters and the
unused numerical face labels independently. An explicit bijection identifies
the collision-free part of this experiment with the native completion indices
whose cells partition the actual input cylinder. Thus geometric bounds on the
uniform proportion of good cells apply to the original face-label kernel.
-/

@[expose] public section

namespace GeneralUniformTuran.AddressSamplingBridge

open UniformTuran UniformTuran.Probability PositionAddresses RegularityCompletion
open ProductExposure MaskCompletionSampling
open scoped BigOperators Classical

noncomputable section

variable {r : ℕ} {a : ℕ → ℕ} {K : Type*}

/-- The fixed numerical labels restricted to the actual input downset. -/
abbrev inputLabels (S : TestFamily r) (β : Labels r a) :
    Old (β := fun A : NumericFace r => Fin (a A.val.card)) (inputNumericMask S) :=
  fun A => β A.val

/-- The independent head variables before the no-collision condition. -/
abbrev Heads (S : TestFamily r) (K : Type*) (a : ℕ → ℕ) :=
  Future (β := fun _ : Fin r => K) (coveredPositions S) ×
    Future (β := fun A : NumericFace r => Fin (a A.val.card)) (inputNumericMask S)

/-- The explicit free cluster injection and the complete numerical labels. -/
abbrev RawCompletion (S : TestFamily r) (κ : coveredPositions S ↪ K) (β : Labels r a) :=
  ClusterCompletion (coveredPositions S) κ ×
    MaskCompletionSampling.Completion (inputNumericMask S) (inputLabels S β)

/-- The actual bijection from independently parametrized completions to
the full records indexing native regularity cells. -/
def completionEquiv (S : TestFamily r) (κ : coveredPositions S ↪ K) (β : Labels r a) :
    RawCompletion S κ β ≃ AddressInputCells.Completion S κ β where
  toFun z := ⟨(assembleCluster (coveredPositions S) κ z.1, z.2.val),
    assembleCluster_input (coveredPositions S) κ z.1,
    fun A hA => congrFun z.2.property ⟨A, hA⟩⟩
  invFun z :=
    (clusterRemainder (coveredPositions S) κ ⟨z.val.1, z.property.1⟩,
      ⟨z.val.2, by funext A; exact z.property.2 A.val A.property⟩)
  left_inv z := by
    apply Prod.ext
    · exact (clusterCompletionEquivExtension (coveredPositions S) κ).left_inv z.1
    · apply Subtype.ext
      rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val
        ((clusterCompletionEquivExtension (coveredPositions S) κ).right_inv
          ⟨z.val.1, z.property.1⟩)
    · rfl

@[simp] theorem completionEquiv_clusters (S : TestFamily r)
    (κ : coveredPositions S ↪ K) (β : Labels r a) (z : RawCompletion S κ β) :
    (completionEquiv S κ β z).val.1 = assembleCluster (coveredPositions S) κ z.1 := rfl

@[simp] theorem completionEquiv_labels (S : TestFamily r)
    (κ : coveredPositions S ↪ K) (β : Labels r a) (z : RawCompletion S κ β) :
    (completionEquiv S κ β z).val.2 = z.2.val := rfl

/-- The local kernel is one on collisions. On distinct clusters it is the
good-cell predicate for the corresponding actual cluster embedding. -/
def kernel (good : (Fin r ↪ K) → Labels r a → Prop)
    (clusters : Fin r → K) (labels : Labels r a) : Prop :=
  ¬Function.Injective clusters ∨ ∃ h : Function.Injective clusters, good ⟨clusters, h⟩ labels

@[simp] theorem kernel_embedding (good : (Fin r ↪ K) → Labels r a → Prop)
    (φ : Fin r ↪ K) (β : Labels r a) : kernel good φ β ↔ good φ β := by
  constructor
  · rintro (h | ⟨_, hg⟩)
    · exact False.elim (h φ.injective)
    · exact hg
  · intro hg
    exact Or.inr ⟨φ.injective, hg⟩

section Finite

variable [Fintype K] [DecidableEq K] [Nonempty K]
  [∀ A : NumericFace r, Nonempty (Fin (a A.val.card))]

/-- The genuine independent law of all unexposed local face variables. -/
abbrev headLaw (S : TestFamily r) : FinLaw (Heads S K a) :=
  jointFutureLaw (K := K) (β := fun A : NumericFace r => Fin (a A.val.card))
    (coveredPositions S) (inputNumericMask S)

/-- Exact equality of the collision-free sampling mass with its mass times
the uniform proportion of native completion records satisfying `good`. -/
theorem prob_heads_native_completion (S : TestFamily r)
    (κ : coveredPositions S ↪ K) (β : Labels r a)
    [Nonempty (AddressInputCells.Completion S κ β)]
    (good : (Fin r ↪ K) → Labels r a → Prop) :
    (headLaw (K := K) (a := a) S).prob (fun x =>
      Function.Injective (assemble (coveredPositions S) (fun i => κ i) x.1) ∧
      ∃ h : Function.Injective (assemble (coveredPositions S) (fun i => κ i) x.1),
        good ⟨assemble (coveredPositions S) (fun i => κ i) x.1, h⟩
          (assemble (inputNumericMask S) (inputLabels S β) x.2)) =
    (headLaw (K := K) (a := a) S).prob
      (fun x => Function.Injective (assemble (coveredPositions S) (fun i => κ i) x.1)) *
      (FinLaw.uniform (AddressInputCells.Completion S κ β)).prob
        (fun z => good z.val.1 z.val.2) := by
  let e := (jointCompletionEquiv (coveredPositions S) κ
    (inputNumericMask S) (inputLabels S β)).trans (completionEquiv S κ β)
  have hlaw : headLaw (K := K) (a := a) S = FinLaw.uniform (Heads S K a) := by
    unfold headLaw jointFutureLaw futureLaw
    rw [pi_uniform, pi_uniform, prod_uniform]
  rw [hlaw]
  rw [uniform_event_equiv _ _ e]
  congr 1
  apply FinLaw.prob_congr
  intro z
  have hc := congrArg (fun w : AddressInputCells.Completion S κ β =>
    (w.val.1 : Fin r → K)) (e.apply_symm_apply z)
  have hl := congrArg (fun w : AddressInputCells.Completion S κ β => w.val.2)
    (e.apply_symm_apply z)
  change assemble (coveredPositions S) (fun i => κ i) (e.symm z).val.1 =
    (z.val.1 : Fin r → K) at hc
  change assemble (inputNumericMask S) (inputLabels S β) (e.symm z).val.2 = z.val.2 at hl
  simp only [hc, hl]
  constructor
  · rintro ⟨_, hg⟩
    exact hg
  · intro hg
    exact ⟨z.val.1.injective, hg⟩

/-- A native uniform good-cell bound is a bound for the original local
kernel after arbitrary inputs have been exposed. -/
theorem kernel_lower_of_native_completion (S : TestFamily r)
    (κ : coveredPositions S ↪ K) (β : Labels r a)
    [Nonempty (AddressInputCells.Completion S κ β)]
    (good : (Fin r ↪ K) → Labels r a → Prop) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hgood : ρ ≤ (FinLaw.uniform (AddressInputCells.Completion S κ β)).prob
      (fun z => good z.val.1 z.val.2)) :
    ρ ≤ (headLaw (K := K) (a := a) S).prob (fun x =>
      kernel good (assemble (coveredPositions S) (fun i => κ i) x.1)
        (assemble (inputNumericMask S) (inputLabels S β) x.2)) := by
  apply HostCompletionRepair.collision_acceptance_lower _ _ _ hρ
  simpa only [not_not, prob_heads_native_completion, mul_comm ρ] using
    mul_le_mul_of_nonneg_left hgood
      ((headLaw (K := K) (a := a) S).prob_nonneg
        (fun x => Function.Injective (assemble (coveredPositions S) (fun i => κ i) x.1)))

omit [DecidableEq K] in
/-- Already colliding singleton inputs make the local kernel identically
one. No regularity or counting hypothesis is needed in this branch. -/
theorem kernel_colliding_input (S : TestFamily r)
    (κ : coveredPositions S → K) (hκ : ¬Function.Injective κ) (β : Labels r a)
    (good : (Fin r ↪ K) → Labels r a → Prop) :
    (headLaw (K := K) (a := a) S).prob (fun x =>
      kernel good (assemble (coveredPositions S) κ x.1)
        (assemble (inputNumericMask S) (inputLabels S β) x.2)) = 1 := by
  exact prob_accept_colliding_input (coveredPositions S) κ hκ (inputNumericMask S)
    (inputLabels S β) (fun φ labels => ∃ h : Function.Injective φ, good ⟨φ, h⟩ labels)

end Finite

section NativeDensity

variable {W : Type*} {height : ℕ}
  [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W] [Nonempty W]

/-- The good-cell event uses the edge density of the genuine native cell. -/
def nativeGood (P : Regularity.LabelSystem (fun _ : K => W) a height)
    (hh : r - 1 ≤ height) (H : UHypergraph r (K × W)) (d : ℝ)
    (φ : Fin r ↪ K) (β : Labels r a) : Prop :=
  d / 2 ≤ HostCompletionRepair.cellDensity
    (fun x => tupleImage x ∈ H.edges) (AddressInputCells.nativeCell P hh φ β)

omit [Nonempty W] in
/-- Native density and the actual regular-cell partition give a uniform
good-completion proportion. All partition and cylinder estimates are proved
from the given label system; none is supplied as a certificate. -/
theorem native_good_completion_lower
    (P : Regularity.LabelSystem (fun _ : K => W) a height) (hh : r - 1 ≤ height)
    {ε μ d η : ℝ} {M T : ℕ} {S : TestFamily r} {H : UHypergraph r (K × W)}
    [Nonempty W]
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hμsmall : μ ≤ 1 / 100)
    (ha : ∀ k, 2 ≤ k → k ≤ height → 0 < a k)
    (hcount : ε ≤ Regularity.AddressCounting.uniformTolerance a M height μ)
    (hrM : r ≤ M) (hr : 2 ≤ r) (hT : 0 < T) (ht : Fintype.card K ≤ T)
    (hlabels : ∀ k, 2 ≤ k → k ≤ r - 1 → a k ≤ T)
    (hH : Dense S d η H) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hrK : r ≤ Fintype.card K) (hlarge : (r : ℝ)^2 / Fintype.card K ≤ d / 32)
    (hη : η ≤ d * Regularity.AddressDensityBounds.fraction T r (r - 1) / 16)
    (κ : coveredPositions S ↪ K) (β : Labels r a)
    [Nonempty (AddressInputCells.Completion S κ β)] :
    d / 4 ≤ (FinLaw.uniform (AddressInputCells.Completion S κ β)).prob
      (fun z => nativeGood P hh H d z.val.1 z.val.2) := by
  apply good_completion_probability_from_counted_cylinder hH
    (InputCylinder.relations S (AddressInputCells.conditions P β)) κ
    (AddressInputCells.cells P hh S κ β)
    (AddressInputCells.cells_disjoint P hh S κ β)
    (AddressInputCells.cells_cover P hh S κ β) hd (by omega) hrK hlarge
    (AddressInputCells.crossingCylinder_fraction_bound P hh hreg hε hμsmall ha
      hcount hrM hr hT ht hlabels S κ β hrK) hη
    (AddressInputCells.cellCenter_pos (W := W) (fun k hk hk' => ha k hk (hk'.trans hh)))
    hμ hμsmall
  · intro z
    exact (AddressInputCells.nativeCell_card_bounds P hh hreg hε
      (by linarith : μ < 1) ha hcount hrM hr z.val.1 z.val.2).1
  · intro z
    exact (AddressInputCells.nativeCell_card_bounds P hh hreg hε
      (by linarith : μ < 1) ha hcount hrM hr z.val.1 z.val.2).2

/-- The native regularity/counting hypotheses imply the `d / 4` local
kernel bound in the original independent head experiment. -/
theorem native_kernel_lower [Nonempty K]
    [∀ A : NumericFace r, Nonempty (Fin (a A.val.card))]
    (P : Regularity.LabelSystem (fun _ : K => W) a height) (hh : r - 1 ≤ height)
    {ε μ d η : ℝ} {M T : ℕ} {S : TestFamily r} {H : UHypergraph r (K × W)}
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hμsmall : μ ≤ 1 / 100)
    (ha : ∀ k, 2 ≤ k → k ≤ height → 0 < a k)
    (hcount : ε ≤ Regularity.AddressCounting.uniformTolerance a M height μ)
    (hrM : r ≤ M) (hr : 2 ≤ r) (hT : 0 < T) (ht : Fintype.card K ≤ T)
    (hlabels : ∀ k, 2 ≤ k → k ≤ r - 1 → a k ≤ T)
    (hH : Dense S d η H) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hrK : r ≤ Fintype.card K) (hlarge : (r : ℝ)^2 / Fintype.card K ≤ d / 32)
    (hη : η ≤ d * Regularity.AddressDensityBounds.fraction T r (r - 1) / 16)
    (κ : coveredPositions S ↪ K) (β : Labels r a) :
    d / 4 ≤ (headLaw (K := K) (a := a) S).prob (fun x =>
      kernel (nativeGood P hh H d)
        (assemble (coveredPositions S) (fun i => κ i) x.1)
        (assemble (inputNumericMask S) (inputLabels S β) x.2)) := by
  have : Nonempty (AddressInputCells.Completion S κ β) :=
    AddressInputCells.completion_nonempty S κ β hrK
  apply kernel_lower_of_native_completion S κ β (nativeGood P hh H d)
    (by linarith [hd.2])
  exact native_good_completion_lower P hh hreg hε hμ hμsmall ha hcount hrM hr
    hT ht hlabels hH hd hrK hlarge hη κ β

end NativeDensity

end

end GeneralUniformTuran.AddressSamplingBridge
