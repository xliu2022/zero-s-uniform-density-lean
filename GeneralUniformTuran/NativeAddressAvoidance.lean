module

public import GeneralUniformTuran.AddressInputCells
public import GeneralUniformTuran.MaskCompletionSampling
public import UniformTuran.StrongRegularity.Statement

/-!
# Avoiding actual irregular top addresses

The exceptional sets are the native irregular top carrier supplied by a
strong regular partition. Exact finite counts convert its geometric volume
bound into a probability bound for uniform position addresses. Cluster
orders contribute the same factorial to both total and exceptional volume.
-/

@[expose] public section

namespace GeneralUniformTuran.NativeAddressAvoidance

open UniformTuran UniformTuran.Regularity UniformTuran.Probability
open UniformTuran.ClusterAveraging PositionAddresses AddressInputCells
open scoped BigOperators Classical

noncomputable section

attribute [local instance] Classical.propDecidable

variable {r t : ℕ} {a : ℕ → ℕ}

section ClusterOrders

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The unordered cluster face underlying an injective position assignment. -/
def clusterFace (φ : Fin r ↪ K) : Subsets (Finset.univ : Finset K) r :=
  ⟨clusterSet φ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_clusterSet φ⟩⟩

/-- A cluster ordering is just an enumeration of its exact cluster set. -/
def clusterFiberEquiv (e : Subsets (Finset.univ : Finset K) r) :
    {φ : Fin r ↪ K // clusterFace φ = e} ≃ (Fin r ≃ e.val) where
  toFun z := Equiv.ofBijective (fun i => ⟨z.val i, by
    have hi : z.val i ∈ clusterSet z.val := (mem_clusterSet z.val _).mpr ⟨i, rfl⟩
    have he : clusterSet z.val = e.val := congrArg Subtype.val z.property
    exact he ▸ hi⟩) (by
      constructor
      · intro i j hij
        exact z.val.injective (congrArg Subtype.val hij)
      · intro k
        have he : clusterSet z.val = e.val := congrArg Subtype.val z.property
        obtain ⟨i, hi⟩ := (mem_clusterSet z.val k.val).mp (he.symm ▸ k.property)
        exact ⟨i, Subtype.ext hi⟩)
  invFun E := ⟨AddressCoordinates.clusterEmbedding E, by
    apply Subtype.ext
    ext k
    constructor
    · intro hk
      obtain ⟨i, rfl⟩ := (mem_clusterSet _ k).mp hk
      exact (E i).property
    · intro hk
      exact (mem_clusterSet _ k).mpr
        ⟨E.symm ⟨k, hk⟩, congrArg Subtype.val (E.apply_symm_apply ⟨k, hk⟩)⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    rfl
  right_inv E := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    rfl

theorem card_clusterFiber (e : Subsets (Finset.univ : Finset K) r) :
    Fintype.card {φ : Fin r ↪ K // clusterFace φ = e} = r.factorial := by
  rw [Fintype.card_congr (clusterFiberEquiv e)]
  let E : Fin r ≃ e.val := (Fintype.equivFinOfCardEq
    (show Fintype.card e.val = r by
      rw [Fintype.card_coe, (Finset.mem_powersetCard.mp e.property).2])).symm
  simpa only [Fintype.card_fin] using Fintype.card_equiv E

/-- Summation over ordered cluster assignments repeats each native face
exactly `r!` times. -/
theorem sum_clusterFace (f : Subsets (Finset.univ : Finset K) r → ℝ) :
    (∑ φ : Fin r ↪ K, f (clusterFace φ)) = r.factorial * ∑ e, f e := by
  have hsum := Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Fin r ↪ K)))
    (t := (Finset.univ : Finset (Subsets (Finset.univ : Finset K) r)))
    (g := clusterFace) (fun _ _ => Finset.mem_univ _) f
  have hcard (e : Subsets (Finset.univ : Finset K) r) :
      (Finset.univ.filter fun φ : Fin r ↪ K => clusterFace φ = e).card = r.factorial := by
    rw [← Fintype.card_subtype]
    exact card_clusterFiber e
  simpa only [Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum] using hsum.symm

end ClusterOrders

/-- Positive numerical alphabets give an explicit full label assignment. -/
theorem labels_nonempty (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) :
    Nonempty (Labels r a) :=
  ⟨fun A => ⟨0, ha A.val.card A.property.2.1 A.property.2.2⟩⟩

/-- Uniform independent cluster injections and full position labels. -/
def orderedAddressLaw (hrt : r ≤ t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) :
    FinLaw ((Fin r ↪ Fin t) × Labels r a) := by
  letI := labels_nonempty ha
  letI : Nonempty (Fin r ↪ Fin t) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hrt)
  exact FinLaw.uniform _

section Counted

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (P : LabelSystem (fun _ : Fin t => W) a (r - 1))

/-- The weight is the actual cardinality of the corresponding native cell. -/
def addressWeight (z : (Fin r ↪ Fin t) × Labels r a) : ℝ :=
  (P.addressClass le_rfl (pushLabels z.1 z.2)).card

/-- Irregularity means failure of the actual native top-polyad test. -/
def irregular (H : UHypergraph r (Σ _ : Fin t, W)) (σ : ℝ) (R : ℕ)
    (z : (Fin r ↪ Fin t) × Labels r a) : Prop :=
  ¬ P.topAddressRegular H le_rfl σ R (clusterSet z.1) (pushLabels z.1 z.2)

theorem sum_addressWeight :
    (∑ z, addressWeight P z) = (r.factorial : ℝ) *
      (AddressSelection.crossingCarrier (Vertex := fun _ : Fin t => W) Finset.univ r).card := by
  rw [Fintype.sum_prod_type]
  have hlocal (φ : Fin r ↪ Fin t) :
      (∑ β : Labels r a, addressWeight P (φ, β)) =
        Fintype.card (CrossingTuple (fun _ : Fin t => W) (clusterSet φ)) := by
    calc
      _ = ∑ α : Address a (clusterSet φ) (r - 1), ((P.addressClass le_rfl α).card : ℝ) :=
        (pushLabels φ).sum_comp _
      _ = _ := AddressSelection.sum_addressClass_sizes P le_rfl
  simp_rw [hlocal]
  change (∑ φ : Fin r ↪ Fin t, (Fintype.card
    (CrossingTuple (fun _ : Fin t => W) (clusterFace φ).val) : ℝ)) = _
  rw [sum_clusterFace (fun e => (Fintype.card
    (CrossingTuple (fun _ : Fin t => W) e.val) : ℝ))]
  congr 1
  exact_mod_cast (AddressSelection.crossingCarrier_card
    (Vertex := fun _ : Fin t => W) (s := Finset.univ) (r := r)).symm

theorem sum_irregular_addressWeight (H : UHypergraph r (Σ _ : Fin t, W)) (σ : ℝ) (R : ℕ) :
    (∑ z, if irregular P H σ R z then addressWeight P z else 0) =
      (r.factorial : ℝ) * (StrongRegularity.irregularTopCarrier P H σ R).card := by
  let bad : (e : Subsets (Finset.univ : Finset (Fin t)) r) →
      Address a e.val (r - 1) → Prop :=
    fun e α => ¬ P.topAddressRegular H le_rfl σ R e.val α
  have hlocal (φ : Fin r ↪ Fin t) :
      (∑ β : Labels r a, if irregular P H σ R (φ, β) then addressWeight P (φ, β) else 0) =
        (AddressSelection.badTuples P le_rfl bad (clusterFace φ)).card := by
    have h := (pushLabels φ).sum_comp
      (fun α => ((P.addressClass le_rfl α).card : ℝ) *
        @ite ℝ (bad (clusterFace φ) α) (Classical.propDecidable _) 1 0)
    have hc := AddressSelection.sum_bad_addressClass_sizes P le_rfl bad (clusterFace φ)
    calc
      _ = ∑ β : Labels r a, ((P.addressClass le_rfl (pushLabels φ β)).card : ℝ) *
          @ite ℝ (bad (clusterFace φ) (pushLabels φ β)) (Classical.propDecidable _) 1 0 := by
        apply Finset.sum_congr rfl
        intro β _
        by_cases hb : P.topAddressRegular H le_rfl σ R (clusterSet φ) (pushLabels φ β) <;>
          simp [irregular, addressWeight, bad, clusterFace, hb]
      _ = _ := h.trans hc
  rw [Fintype.sum_prod_type]
  simp_rw [hlocal]
  rw [sum_clusterFace (fun e => (AddressSelection.badTuples P le_rfl bad e).card)]
  congr 1
  exact_mod_cast (AddressSelection.badCarrier_card P le_rfl bad).symm

variable [Nonempty W]

/-- Native regularity and its genuine irregular volume imply the uniform
`2σ` bound. There is no probabilistic exceptional-set hypothesis. -/
theorem irregular_probability_le_twice
    (H : UHypergraph r (Σ _ : Fin t, W)) {ε μ σ : ℝ} {M R : ℕ}
    (hr : 2 ≤ r) (hrt : r ≤ t) (hrM : r ≤ M)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ ≤ 1 / 100)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ)
    (hσ : 0 ≤ σ)
    (hvolume : ((StrongRegularity.irregularTopCarrier P H σ R).card : ℝ) ≤
      σ * (AddressSelection.crossingCarrier
        (Vertex := fun _ : Fin t => W) Finset.univ r).card) :
    (orderedAddressLaw hrt ha).prob (irregular P H σ R) ≤ 2 * σ := by
  let := labels_nonempty ha
  let : Nonempty (Fin r ↪ Fin t) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hrt)
  apply HostCompletionRepair.uniform_exceptional_probability_le_twice
    (w := addressWeight P) (b := cellCenter r a W) (ε := μ)
    (irregular P H σ R) (cellCenter_pos ha) hμ hσ
  · intro z
    simpa only [nativeCell_card, addressWeight] using
      (nativeCell_card_bounds P le_rfl hreg hε (by linarith) ha hcount hrM hr z.1 z.2).1
  · intro z
    simpa only [nativeCell_card, addressWeight] using
      (nativeCell_card_bounds P le_rfl hreg hε (by linarith) ha hcount hrM hr z.1 z.2).2
  · rw [sum_irregular_addressWeight, sum_addressWeight]
    calc
      _ ≤ (r.factorial : ℝ) * (σ * (AddressSelection.crossingCarrier
            (Vertex := fun _ : Fin t => W) Finset.univ r).card) :=
        mul_le_mul_of_nonneg_left hvolume (Nat.cast_nonneg _)
      _ = _ := by ring

end Counted

section ActualSampling

/-- Independent singleton cluster labels and numerical position labels. -/
def rawAddressLaw (ht : 0 < t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) :
    FinLaw ((Fin r → Fin t) × Labels r a) := by
  letI : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  letI := labels_nonempty ha
  exact (FinLaw.pi fun _ : Fin r => FinLaw.uniform (Fin t)).prod
    (FinLaw.uniform (Labels r a))

/-- The noncollision event is the concrete space of cluster injections. -/
def noCollisionEquiv :
    {z : (Fin r → Fin t) × Labels r a // Function.Injective z.1} ≃
      ((Fin r ↪ Fin t) × Labels r a) where
  toFun z := (⟨z.val.1, z.property⟩, z.val.2)
  invFun z := ⟨(z.1, z.2), z.1.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (P : LabelSystem (fun _ : Fin t => W) a (r - 1))

/-- A raw tuple is exceptional only when its clusters are distinct and its
actual completed native top address is irregular. -/
def rawIrregular (H : UHypergraph r (Σ _ : Fin t, W)) (σ : ℝ) (R : ℕ)
    (z : (Fin r → Fin t) × Labels r a) : Prop :=
  ∃ h : Function.Injective z.1, irregular P H σ R (⟨z.1, h⟩, z.2)

/-- The native ordered-address law is exactly the conditional law of the
actual independent draws. The equality remains multiplicative. -/
theorem raw_irregular_probability (H : UHypergraph r (Σ _ : Fin t, W))
    (σ : ℝ) (R : ℕ) (ht : 0 < t) (hrt : r ≤ t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) :
    (rawAddressLaw ht ha).prob (rawIrregular P H σ R) =
      (rawAddressLaw ht ha).prob (fun z => Function.Injective z.1) *
        (orderedAddressLaw hrt ha).prob (irregular P H σ R) := by
  let : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  let := labels_nonempty ha
  let : Nonempty (Fin r ↪ Fin t) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hrt)
  have hlaw : rawAddressLaw ht ha = FinLaw.uniform ((Fin r → Fin t) × Labels r a) := by
    change (FinLaw.pi fun _ : Fin r => FinLaw.uniform (Fin t)).prod
      (FinLaw.uniform (Labels r a)) = _
    rw [MaskCompletionSampling.pi_uniform, MaskCompletionSampling.prod_uniform]
  rw [hlaw]
  have h := MaskCompletionSampling.uniform_event_equiv
    (fun z : (Fin r → Fin t) × Labels r a => Function.Injective z.1)
    (rawIrregular P H σ R) (noCollisionEquiv (r := r) (t := t) (a := a))
  have hleft :
      (FinLaw.uniform ((Fin r → Fin t) × Labels r a)).prob
        (fun z => Function.Injective z.1 ∧ rawIrregular P H σ R z) =
      (FinLaw.uniform ((Fin r → Fin t) × Labels r a)).prob (rawIrregular P H σ R) := by
    apply FinLaw.prob_congr
    intro z
    exact ⟨And.right, fun h => ⟨h.choose, h⟩⟩
  rw [hleft] at h
  refine h.trans ?_
  congr 1
  apply FinLaw.prob_congr
  intro z
  exact ⟨fun h => h.choose_spec, fun h => ⟨z.1.injective, h⟩⟩

variable [Nonempty W]

/-- The unconditional exceptional probability is no larger than the
conditional native bound; colliding tuples add no irregular event. -/
theorem raw_irregular_probability_le_twice
    (H : UHypergraph r (Σ _ : Fin t, W)) {ε μ σ : ℝ} {M R : ℕ}
    (hr : 2 ≤ r) (ht : 0 < t) (hrt : r ≤ t) (hrM : r ≤ M)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ ≤ 1 / 100)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ)
    (hσ : 0 ≤ σ)
    (hvolume : ((StrongRegularity.irregularTopCarrier P H σ R).card : ℝ) ≤
      σ * (AddressSelection.crossingCarrier
        (Vertex := fun _ : Fin t => W) Finset.univ r).card) :
    (rawAddressLaw ht ha).prob (rawIrregular P H σ R) ≤ 2 * σ := by
  rw [raw_irregular_probability P H σ R ht hrt ha]
  calc
    _ ≤ (orderedAddressLaw hrt ha).prob (irregular P H σ R) := by
      exact mul_le_of_le_one_left ((orderedAddressLaw hrt ha).prob_nonneg _)
        ((rawAddressLaw ht ha).prob_le_one _)
    _ ≤ _ := irregular_probability_le_twice P H hr hrt hrM ha hreg hε hμ hcount hσ hvolume

end ActualSampling

section GlobalSampling

variable {N : ℕ}

/-- One label on each actual nonsingleton face of the whole candidate set. -/
abbrev GlobalLabels (N r : ℕ) (a : ℕ → ℕ) :=
  Address a (Finset.univ : Finset (Fin N)) (r - 1)

/-- Read the actual-face labels of an ordered candidate edge. Shared faces
are still the same single global coordinate. -/
def localLabels (e : Fin r ↪ Fin N) (α : GlobalLabels N r a) : Labels r a :=
  (pushLabels e).symm (addressRestrict (Finset.subset_univ (clusterSet e)) le_rfl α)

/-- Reindexing genuine independent actual-face labels gives uniform local
position labels; no independence of different candidate edges is asserted. -/
theorem expect_localLabels
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (e : Fin r ↪ Fin N) (f : Labels r a → ℝ) :
    (addressLaw a (Finset.univ : Finset (Fin N)) (r - 1) ha).expect
      (fun α => f (localLabels e α)) =
      (letI := labels_nonempty ha; FinLaw.uniform (Labels r a)).expect f := by
  let := labels_nonempty ha
  calc
    _ = (addressLaw a (clusterSet e) (r - 1) ha).expect
        (fun β => f ((pushLabels e).symm β)) :=
      expect_addressLaw_restrict (Finset.subset_univ (clusterSet e)) ha
        (fun β => f ((pushLabels e).symm β))
    _ = _ := by
      rw [expect_addressLaw, FinLaw.expect_uniform,
        Fintype.card_congr (pushLabels e).symm, (pushLabels e).symm.sum_comp]

/-- The full product experiment used before choosing any adaptive witness. -/
def globalAddressLaw (N : ℕ) (ht : 0 < t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) :
    FinLaw ((Fin N → Fin t) × GlobalLabels N r a) := by
  letI : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  exact (FinLaw.pi fun _ : Fin N => FinLaw.uniform (Fin t)).prod
    (addressLaw a (Finset.univ : Finset (Fin N)) (r - 1) ha)

def localOutcome (e : Fin r ↪ Fin N)
    (z : (Fin N → Fin t) × GlobalLabels N r a) : (Fin r → Fin t) × Labels r a :=
  (fun i => z.1 (e i), localLabels e z.2)

/-- Every fixed candidate edge has the exact independent local law. This
is proved by injective coordinate restriction in the two product factors. -/
theorem expect_localOutcome (ht : 0 < t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (e : Fin r ↪ Fin N) (f : ((Fin r → Fin t) × Labels r a) → ℝ) :
    (globalAddressLaw N ht ha).expect (fun z => f (localOutcome e z)) =
      (rawAddressLaw ht ha).expect f := by
  let : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  let := labels_nonempty ha
  change ((FinLaw.pi fun _ : Fin N => FinLaw.uniform (Fin t)).prod
    (addressLaw a (Finset.univ : Finset (Fin N)) (r - 1) ha)).expect _ =
    ((FinLaw.pi fun _ : Fin r => FinLaw.uniform (Fin t)).prod
      (FinLaw.uniform (Labels r a))).expect f
  rw [FinLaw.expect_prod, FinLaw.expect_prod]
  simp only [localOutcome]
  trans (FinLaw.pi fun _ : Fin N => FinLaw.uniform (Fin t)).expect
    (fun clusters => (FinLaw.uniform (Labels r a)).expect
      (fun β => f (fun i => clusters (e i), β)))
  · apply FinLaw.expect_congr
    intro clusters
    exact expect_localLabels ha e (fun β => f (fun i => clusters (e i), β))
  · exact FinLaw.expect_pi_reindex_injective (fun _ : Fin N => FinLaw.uniform (Fin t)) e
      (fun clusters => (FinLaw.uniform (Labels r a)).expect (fun β => f (clusters, β)))

/-- The increasing enumeration is used only for the candidate vertex set;
the assigned host cluster order is kept unchanged. -/
def edgeOrder (e : Subsets (Finset.univ : Finset (Fin N)) r) : Fin r ↪ Fin N :=
  (e.val.orderEmbOfFin (Finset.mem_powersetCard.mp e.property).2).toEmbedding

variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
variable (P : LabelSystem (fun _ : Fin t => W) a (r - 1))

theorem local_irregular_probability_le_twice
    (H : UHypergraph r (Σ _ : Fin t, W)) {ε μ σ : ℝ} {M R : ℕ}
    (hr : 2 ≤ r) (ht : 0 < t) (hrt : r ≤ t) (hrM : r ≤ M)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ ≤ 1 / 100)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ)
    (hσ : 0 ≤ σ)
    (hvolume : ((StrongRegularity.irregularTopCarrier P H σ R).card : ℝ) ≤
      σ * (AddressSelection.crossingCarrier
        (Vertex := fun _ : Fin t => W) Finset.univ r).card)
    (e : Fin r ↪ Fin N) :
    (globalAddressLaw N ht ha).prob (fun z => rawIrregular P H σ R (localOutcome e z)) ≤
      2 * σ := by
  have heq := expect_localOutcome ht ha e
    (fun z => if rawIrregular P H σ R z then (1 : ℝ) else 0)
  rw [FinLaw.prob_eq_expect]
  rw [heq]
  exact raw_irregular_probability_le_twice P H hr ht hrt hrM ha
    hreg hε hμ hcount hσ hvolume

/-- A single cleanup removes every collision and every native irregular
candidate face. The successful witness may depend on the whole outcome. -/
theorem exists_regular_adaptive_witness
    (H : UHypergraph r (Σ _ : Fin t, W)) {ε μ σ α : ℝ} {M R : ℕ}
    (hr : 2 ≤ r) (ht : 0 < t) (hrt : r ≤ t) (hrM : r ≤ M)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ ≤ 1 / 100)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ)
    (hσ : 0 ≤ σ)
    (hvolume : ((StrongRegularity.irregularTopCarrier P H σ R).card : ℝ) ≤
      σ * (AddressSelection.crossingCarrier
        (Vertex := fun _ : Fin t => W) Finset.univ r).card)
    {Witness : Type*} (works : (Fin N → Fin t) → GlobalLabels N r a → Witness → Prop)
    (hsuccess : α ≤ (globalAddressLaw N ht ha).prob
      (fun z => ∃ witness, works z.1 z.2 witness))
    (hbudget : (N : ℝ)^2 / t + (N.choose r : ℝ) * (2 * σ) < α) :
    ∃ (clusters : Fin N ↪ Fin t) (labels : GlobalLabels N r a) (witness : Witness),
      0 < (addressLaw a (Finset.univ : Finset (Fin N)) (r - 1) ha).weight labels ∧
      works clusters labels witness ∧
      ∀ e : Subsets (Finset.univ : Finset (Fin N)) r,
        P.topAddressRegular H le_rfl σ R (clusterSet ((edgeOrder e).trans clusters))
          (pushLabels ((edgeOrder e).trans clusters) (localLabels (edgeOrder e) labels)) := by
  let : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  let bad : Subsets (Finset.univ : Finset (Fin N)) r →
      (Fin N → Fin t) → GlobalLabels N r a → Prop :=
    fun e clusters labels => rawIrregular P H σ R (localOutcome (edgeOrder e) (clusters, labels))
  obtain ⟨clusters, labels, witness, hweight, hinj, hworks, hclean⟩ :=
    HostCompletionRepair.exists_collision_free_adaptive_witness
      (addressLaw a (Finset.univ : Finset (Fin N)) (r - 1) ha) works bad hsuccess
      (fun e => local_irregular_probability_le_twice P H hr ht hrt hrM ha
        hreg hε hμ hcount hσ hvolume (edgeOrder e))
      (by simpa only [Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ] using hbudget)
  refine ⟨⟨clusters, hinj⟩, labels, witness, hweight, hworks, ?_⟩
  intro e
  by_contra hbad
  exact hclean e ⟨hinj.comp (edgeOrder e).injective, hbad⟩

end GlobalSampling

end

end GeneralUniformTuran.NativeAddressAvoidance
