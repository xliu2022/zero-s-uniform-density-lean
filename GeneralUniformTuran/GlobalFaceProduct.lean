module

public import GeneralUniformTuran.AddressFaceProduct
public import GeneralUniformTuran.ActualFaceCoordinateSplit
public import GeneralUniformTuran.NativeAddressAvoidance

/-!
# One global face product for exposure and regularity cleanup

The actual-face product used by layered exposure and the singleton/numerical
product used for irregular-address avoidance are related by an explicit
dependent-product equivalence. The equality of their probability laws is
proved here, and local edge evaluations commute with this equivalence.
-/

@[expose] public section

namespace GeneralUniformTuran.GlobalFaceProduct

open UniformTuran UniformTuran.Regularity UniformTuran.Probability
open AddressFaceProduct FaceCoordinateSplit PositionAddresses MaskCompletionSampling
open scoped BigOperators Classical

noncomputable section

variable {r n t : ℕ} {a : ℕ → ℕ}

abbrev GlobalValues (r n t : ℕ) (a : ℕ → ℕ) :=
  (A : ActualFace r n) → ActualCell t a A

def singletonAlphabetEquiv (hr : 2 ≤ r) (i : Fin n) :
    ActualCell t a (actualSingletonFace hr i) ≃ Fin t :=
  finCongr (by simp [actualSingletonFace])

def numericAlphabetEquiv (A : ActualNumericFace r n) :
    ActualCell t a (actualAsFace A) ≃ Fin (a A.val.card) :=
  finCongr (by
    have h : A.val.card ≠ 1 := by have := A.property.2.1; omega
    simp [actualAsFace, h])

def clusters (hr : 2 ≤ r) (x : GlobalValues r n t a) : Fin n → Fin t :=
  fun i => singletonAlphabetEquiv hr i (x (actualSingletonFace hr i))

def labels (x : GlobalValues r n t a) : NativeAddressAvoidance.GlobalLabels n r a :=
  fun A => numericAlphabetEquiv A (x (actualAsFace A))

abbrev SplitAlphabet (r n t : ℕ) (a : ℕ → ℕ) :
    Fin n ⊕ ActualNumericFace r n → Type :=
  Sum.elim (fun _ => Fin t) (fun A => Fin (a A.val.card))

def alphabetEquiv (hr : 2 ≤ r) (i : Fin n ⊕ ActualNumericFace r n) :
    ActualCell t a (actualSumFaceEquiv hr i) ≃ SplitAlphabet r n t a i :=
  match i with
  | Sum.inl j => singletonAlphabetEquiv hr j
  | Sum.inr A => numericAlphabetEquiv A

/-- The global actual-face variables split into exactly one independent
cluster for each vertex and one numerical label for each larger face. -/
def valuesEquiv (hr : 2 ≤ r) : GlobalValues r n t a ≃
    (Fin n → Fin t) × NativeAddressAvoidance.GlobalLabels n r a :=
  ((actualSumFaceEquiv hr).piCongr (fun i => (alphabetEquiv hr i).symm)).symm.trans
    (Equiv.sumPiEquivProdPi (SplitAlphabet r n t a))

@[simp] theorem valuesEquiv_fst (hr : 2 ≤ r) (x : GlobalValues r n t a) :
    (valuesEquiv hr x).1 = clusters hr x := rfl

@[simp] theorem valuesEquiv_snd (hr : 2 ≤ r) (x : GlobalValues r n t a) :
    (valuesEquiv hr x).2 = labels x := rfl

/-- The actual global product law, with all alphabet nonemptiness proved
from the native numerical label bounds. -/
def productLaw (ht : 0 < t) (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) :
    FinLaw (GlobalValues r n t a) := by
  have : ∀ A : ActualFace r n, Nonempty (ActualCell t a A) :=
    actualCell_nonempty ht (fun k hk hk' => ha k hk (by omega))
  exact FinLaw.pi (actualLaw r n t a)

theorem productLaw_eq_pi (ht : 0 < t) (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    [∀ A : ActualFace r n, Nonempty (ActualCell t a A)] :
    productLaw (n := n) ht ha = FinLaw.pi (actualLaw r n t a) := rfl

/-- The two global experiments have exactly the same law under the
explicit coordinate equivalence, for every event. -/
theorem prob_valuesEquiv (hr : 2 ≤ r) (ht : 0 < t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (p : ((Fin n → Fin t) × NativeAddressAvoidance.GlobalLabels n r a) → Prop) :
    (productLaw ht ha).prob (fun x => p (valuesEquiv hr x)) =
      (NativeAddressAvoidance.globalAddressLaw n ht ha).prob p := by
  have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  have : ∀ A : ActualFace r n, Nonempty (ActualCell t a A) :=
    actualCell_nonempty ht (fun k hk hk' => ha k hk (by omega))
  have : ∀ A : ActualNumericFace r n, Nonempty (Fin (a A.val.card)) :=
    fun A => Fin.pos_iff_nonempty.mp (ha A.val.card A.property.2.1 A.property.2.2)
  have hlaw : NativeAddressAvoidance.globalAddressLaw n ht ha =
      FinLaw.uniform ((Fin n → Fin t) × NativeAddressAvoidance.GlobalLabels n r a) := by
    unfold NativeAddressAvoidance.globalAddressLaw addressLaw addressLabelLaws
    rw [pi_uniform, pi_uniform, prod_uniform]
  rw [hlaw, productLaw_eq_pi, pi_uniform]
  exact prob_uniform_equiv (valuesEquiv hr) p

variable (F : UHypergraph r (Fin n))

/-- The position order used by the original actual-edge model. -/
def edgeEnumeration (e : {e // e ∈ F.edges}) : Fin r ↪ Fin n :=
  (e.val.orderEmbOfFin (F.uniform e.val e.property)).toEmbedding

theorem ordered_singleton (hr : 2 ≤ r) (e : {e // e ∈ F.edges}) (i : Fin r) :
    orderedFace F e (FaceCoordinateSplit.singletonFace hr i) =
      actualSingletonFace hr (edgeEnumeration F e i) := by
  apply Subtype.ext
  simp [orderedFace, FaceCoordinateSplit.singletonFace, actualSingletonFace, edgeEnumeration]

/-- The local singleton vector is the restriction of the one global
cluster assignment, including across shared vertices. -/
theorem readClusters_row (hr : 2 ≤ r) (e : {e // e ∈ F.edges}) (x : GlobalValues r n t a) :
    readClusters hr (edgeValuesEquiv F e (LayeredProductModel.rowValues F e x)) =
      fun i => clusters hr x (edgeEnumeration F e i) := by
  funext i
  apply Fin.ext
  change (x (orderedFace F e (FaceCoordinateSplit.singletonFace hr i))).val =
    (x (actualSingletonFace hr (edgeEnumeration F e i))).val
  rw [ordered_singleton]

/-- The local numerical labels are restrictions of the one global address,
so every shared face retains its original single random coordinate. -/
theorem readNumeric_row (e : {e // e ∈ F.edges}) (x : GlobalValues r n t a) :
    readNumeric (edgeValuesEquiv F e (LayeredProductModel.rowValues F e x)) =
      NativeAddressAvoidance.localLabels (edgeEnumeration F e) (labels x) := by
  funext A
  apply Fin.ext
  rfl

/-- The complete local value vector agrees with the local outcome used in
global irregular-address avoidance, coordinate by coordinate. -/
theorem values_row_eq_localOutcome (hr : 2 ≤ r)
    (e : {e // e ∈ F.edges}) (x : GlobalValues r n t a) :
    AddressFaceProduct.valuesEquiv hr
      (edgeValuesEquiv F e (LayeredProductModel.rowValues F e x)) =
      NativeAddressAvoidance.localOutcome (edgeEnumeration F e) (valuesEquiv hr x) := by
  apply Prod.ext
  · exact readClusters_row F hr e x
  · exact readNumeric_row F e x

/-- Evaluating an actual edge kernel commutes with the global coordinate
equivalence used for regularity avoidance. -/
theorem edgeEvent_eq_localOutcome (hr : 2 ≤ r)
    (good : (Fin r ↪ Fin t) → Labels r a → Prop)
    (e : {e // e ∈ F.edges}) (x : GlobalValues r n t a) :
    LayeredProductModel.edgeEvent F (actualKernels F hr good) e x ↔
      AddressSamplingBridge.kernel good
        (NativeAddressAvoidance.localOutcome (edgeEnumeration F e) (valuesEquiv hr x)).1
        (NativeAddressAvoidance.localOutcome (edgeEnumeration F e) (valuesEquiv hr x)).2 := by
  simp only [LayeredProductModel.edgeEvent, actualKernels, localKernel,
    readClusters_row, readNumeric_row]
  rfl

section Cleanup

variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]

/-- Global regularity cleanup accepts the success probability proved in
the original actual-face product. The chosen witness remains adaptive to
all face labels; no independent-witness premise is introduced. -/
theorem exists_regular_actual_witness
    (P : LabelSystem (fun _ : Fin t => W) a (r - 1))
    (H : UHypergraph r (Σ _ : Fin t, W)) {ε μ σ α : ℝ} {M R : ℕ}
    (hr : 2 ≤ r) (ht : 0 < t) (hrt : r ≤ t) (hrM : r ≤ M)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ ≤ 1 / 100)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ)
    (hσ : 0 ≤ σ)
    (hvolume : ((StrongRegularity.irregularTopCarrier P H σ R).card : ℝ) ≤
      σ * (AddressSelection.crossingCarrier
        (Vertex := fun _ : Fin t => W) Finset.univ r).card)
    {Witness : Type*} (works : GlobalValues r n t a → Witness → Prop)
    (hsuccess : α ≤ (productLaw ht ha).prob (fun x => ∃ witness, works x witness))
    (hbudget : (n : ℝ)^2 / t + (n.choose r : ℝ) * (2 * σ) < α) :
    ∃ (clusters : Fin n ↪ Fin t) (labels : NativeAddressAvoidance.GlobalLabels n r a)
      (witness : Witness),
      0 < (addressLaw a (Finset.univ : Finset (Fin n)) (r - 1) ha).weight labels ∧
      works ((valuesEquiv hr).symm (clusters, labels)) witness ∧
      ∀ e : UniformTuran.ClusterAveraging.Subsets (Finset.univ : Finset (Fin n)) r,
        P.topAddressRegular H le_rfl σ R
          (clusterSet ((NativeAddressAvoidance.edgeOrder e).trans clusters))
          (pushLabels ((NativeAddressAvoidance.edgeOrder e).trans clusters)
            (NativeAddressAvoidance.localLabels (NativeAddressAvoidance.edgeOrder e) labels)) := by
  apply NativeAddressAvoidance.exists_regular_adaptive_witness P H hr ht hrt hrM ha
    hreg hε hμ hcount hσ hvolume
    (fun clusters labels witness => works ((valuesEquiv hr).symm (clusters, labels)) witness)
    _ hbudget
  have hp := prob_valuesEquiv hr ht ha
    (fun z => ∃ witness, works ((valuesEquiv hr).symm z) witness)
  simp only [Equiv.symm_apply_apply] at hp
  rw [← hp]
  exact hsuccess

end Cleanup

end

end GeneralUniformTuran.GlobalFaceProduct
