module

import GeneralUniformTuran.GlobalFaceProduct
import GeneralUniformTuran.AddressCellDensity
import GeneralUniformTuran.NativeSelectedEmbedding

/-!
# Expanded checks for the one actual-face sampling experiment

The source laws below are independent uniform laws on the actual faces.
The checks expose the original test family at permuted stages, the equality
of local shared-face evaluations, and the native global cleanup budget.
No distribution identity, partition, or exceptional probability is assumed.
-/

open GeneralUniformTuran UniformTuran UniformTuran.Regularity
open UniformTuran.Probability UniformTuran.ClusterAveraging
open PositionAddresses AddressInputCells AddressSamplingBridge AddressFaceProduct
open RegularityCompletion ProductExposure
open scoped BigOperators Classical

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The actual-face product is exactly the global singleton/address
product, via the explicit two-block coordinate equivalence. -/
example {r n t : ℕ} {a : ℕ → ℕ} [Nonempty (Fin t)]
    [∀ A : ActualFace r n, Nonempty (ActualCell t a A)]
    (hr : 2 ≤ r) (ht : 0 < t) (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (p : ((Fin n → Fin t) × NativeAddressAvoidance.GlobalLabels n r a) → Prop) :
    (FinLaw.pi (fun A : ActualFace r n =>
      FinLaw.uniform (Fin (if A.val.card = 1 then t else a A.val.card)))).prob
        (fun x => p (GlobalFaceProduct.clusters hr x, GlobalFaceProduct.labels x)) =
      ((FinLaw.pi fun _ : Fin n => FinLaw.uniform (Fin t)).prod
        (addressLaw a (Finset.univ : Finset (Fin n)) (r - 1) ha)).prob p := by
  change (FinLaw.pi (actualLaw r n t a)).prob
    (fun x => p (GlobalFaceProduct.valuesEquiv hr x)) =
    (NativeAddressAvoidance.globalAddressLaw n ht ha).prob p
  rw [← GlobalFaceProduct.productLaw_eq_pi ht ha]
  exact GlobalFaceProduct.prob_valuesEquiv hr ht ha p

/-- The local vector read by an actual edge is the local restriction of
the same global cluster assignment and numerical address. -/
example {r n t : ℕ} {a : ℕ → ℕ} (F : UHypergraph r (Fin n)) (hr : 2 ≤ r)
    (e : {e // e ∈ F.edges}) (x : (A : ActualFace r n) → ActualCell t a A) :
    let row : Values r t a := fun A => edgeAlphabetEquiv F e A (x (orderedFace F e A))
    (readClusters hr row, readNumeric row) =
      (fun i => GlobalFaceProduct.clusters hr x (GlobalFaceProduct.edgeEnumeration F e i),
        NativeAddressAvoidance.localLabels (GlobalFaceProduct.edgeEnumeration F e)
          (GlobalFaceProduct.labels x)) :=
  GlobalFaceProduct.values_row_eq_localOutcome F hr e x

/-- Two edge occurrences of one actual numerical face read the same
single global label, even when their coordinate positions differ. -/
example {r n t : ℕ} {a : ℕ → ℕ} (F : UHypergraph r (Fin n))
    (e f : {e // e ∈ F.edges}) (A B : NumericFace r)
    (hface : orderedFace F e (asProper A) = orderedFace F f (asProper B))
    (x : (C : ActualFace r n) → ActualCell t a C) :
    (readNumeric (edgeValuesEquiv F e (LayeredProductModel.rowValues F e x)) A).val =
      (readNumeric (edgeValuesEquiv F f (LayeredProductModel.rowValues F f x)) B).val := by
  change (x (orderedFace F e (asProper A))).val = (x (orderedFace F f (asProper B))).val
  rw [hface]

/-- A selected edge is enumerated in the ambient candidate order. This
is exactly the order used by its actual-face kernel, even when the selected
vertex injection itself does not preserve order. -/
example {r n N : ℕ} (F : UHypergraph r (Fin n)) (G : UHypergraph r (Fin N))
    (f : Fin n ↪ Fin N) (e : {e // e ∈ F.edges})
    (he : e.val.map f ∈ G.edges) :
    GlobalFaceProduct.edgeEnumeration G
      ⟨(NativeSelectedEmbedding.selectedEdge F f e).val, he⟩ =
      NativeAddressAvoidance.edgeOrder (NativeSelectedEmbedding.selectedEdge F f e) := rfl

/-- The original `S`-density hypothesis supplies `d / 4` for a permitted
permuted stage under the genuine global future product. -/
example {r n t height : ℕ} {a : ℕ → ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] [Nonempty W] [Nonempty (Fin t)]
    [∀ A : NumericFace r, Nonempty (Fin (a A.val.card))]
    [∀ A : ActualFace r n, Nonempty (ActualCell t a A)]
    (F : UHypergraph r (Fin n))
    (P : LabelSystem (fun _ : Fin t => W) a height) (hh : r - 1 ≤ height)
    {ε μ d η : ℝ} {M T : ℕ} {S : TestFamily r} {H : UHypergraph r (Fin t × W)}
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hμsmall : μ ≤ 1 / 100)
    (ha : ∀ k, 2 ≤ k → k ≤ height → 0 < a k)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M height μ)
    (hrM : r ≤ M) (hr : 2 ≤ r) (hT : 0 < T) (ht : t ≤ T)
    (hlabels : ∀ k, 2 ≤ k → k ≤ r - 1 → a k ≤ T)
    (hH : Dense S d η H) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hrt : r ≤ t)
    (hlarge : (r : ℝ)^2 / t ≤ d / 32)
    (hη : η ≤ d * AddressDensityBounds.fraction T r (r - 1) / 16)
    {L : Type*} {labelType : L → Fin r} {masks : Set (Finset (ProperCoordinate r))}
    (w : (faceArray F).Layering labelType masks) (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after)
    (hpattern : w.labeling.pattern e = s.pattern) (hmask : s.input ∈ permutedInputMasks S)
    (old : LayeredProductModel.OldValues (ActualCell t a) w before) :
    d / 4 ≤ (futureLaw (fun A : ActualFace r n =>
      FinLaw.uniform (Fin (if A.val.card = 1 then t else a A.val.card)))
        (LayeredProductModel.exposedFaces w before)).prob (fun future =>
          let allFaces := assemble (LayeredProductModel.exposedFaces w before) old future
          let row : Values r t a := fun A =>
            edgeAlphabetEquiv F e A (allFaces (orderedFace F e A))
          ¬Function.Injective (readClusters hr row) ∨
            ∃ hi : Function.Injective (readClusters hr row),
              d / 2 ≤ HostCompletionRepair.cellDensity (fun z => tupleImage z ∈ H.edges)
                (nativeCell P hh ⟨readClusters hr row, hi⟩ (readNumeric row))) :=
  current_native_edge_lower_permuted F P hh hreg hε hμ hμsmall ha hcount hrM hr
    hT ht hlabels hH hd hrt hlarge hη w e hstages hpattern hmask old

/-- After one global injective cluster assignment has been selected, the
actual-edge good event is the density of the very same native address and
the same sigma-model host used in the regularity cleanup. -/
example {r n t height : ℕ} {a : ℕ → ℕ} {W : Type*}
    [Fintype W] [DecidableEq W]
    (F : UHypergraph r (Fin n)) (hr : 2 ≤ r)
    (P : LabelSystem (fun _ : Fin t => W) a height) (hh : r - 1 ≤ height)
    (H : UHypergraph r (Σ _ : Fin t, W)) (d : ℝ)
    (c : Fin n ↪ Fin t) (α : NativeAddressAvoidance.GlobalLabels n r a)
    (e : {e // e ∈ F.edges}) :
    LayeredProductModel.edgeEvent F
      (actualKernels F hr
        (nativeGood P hh (H.map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding) d)) e
      ((GlobalFaceProduct.valuesEquiv hr).symm (c, α)) ↔
      d / 2 ≤ P.addressHostDensity H hh
        (pushLabels ((GlobalFaceProduct.edgeEnumeration F e).trans c)
          (NativeAddressAvoidance.localLabels (GlobalFaceProduct.edgeEnumeration F e) α)) := by
  rw [GlobalFaceProduct.edgeEvent_eq_localOutcome]
  simp only [Equiv.apply_symm_apply, NativeAddressAvoidance.localOutcome]
  change kernel
    (nativeGood P hh (H.map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding) d)
    ((GlobalFaceProduct.edgeEnumeration F e).trans c)
    (NativeAddressAvoidance.localLabels (GlobalFaceProduct.edgeEnumeration F e) α) ↔ _
  rw [kernel_embedding, AddressCellDensity.nativeGood_iff]

/-- A positive adaptive success event in the original actual-face product
survives the single global collision and irregularity cleanup. -/
example {r n t : ℕ} {a : ℕ → ℕ} {W Witness : Type*}
    [Fintype W] [DecidableEq W] [Nonempty W]
    [∀ A : ActualFace r n, Nonempty (ActualCell t a A)]
    (P : LabelSystem (fun _ : Fin t => W) a (r - 1))
    (H : UHypergraph r (Σ _ : Fin t, W)) {ε μ σ α : ℝ} {M R : ℕ}
    (hr : 2 ≤ r) (ht : 0 < t) (hrt : r ≤ t) (hrM : r ≤ M)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ ≤ 1 / 100)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ) (hσ : 0 ≤ σ)
    (hvolume : ((StrongRegularity.irregularTopCarrier P H σ R).card : ℝ) ≤
      σ * (AddressSelection.crossingCarrier
        (Vertex := fun _ : Fin t => W) Finset.univ r).card)
    (works : ((A : ActualFace r n) → ActualCell t a A) → Witness → Prop)
    (hsuccess : α ≤ (FinLaw.pi (fun A : ActualFace r n =>
      FinLaw.uniform (Fin (if A.val.card = 1 then t else a A.val.card)))).prob
        (fun x => ∃ witness, works x witness))
    (hbudget : (n : ℝ)^2 / t + (n.choose r : ℝ) * (2 * σ) < α) :
    ∃ (c : Fin n ↪ Fin t) (labels : NativeAddressAvoidance.GlobalLabels n r a)
      (witness : Witness),
      0 < (addressLaw a (Finset.univ : Finset (Fin n)) (r - 1) ha).weight labels ∧
      works ((GlobalFaceProduct.valuesEquiv hr).symm (c, labels)) witness ∧
      ∀ e : Subsets (Finset.univ : Finset (Fin n)) r,
        P.topAddressRegular H le_rfl σ R
          (clusterSet ((NativeAddressAvoidance.edgeOrder e).trans c))
          (pushLabels ((NativeAddressAvoidance.edgeOrder e).trans c)
            (NativeAddressAvoidance.localLabels (NativeAddressAvoidance.edgeOrder e) labels)) := by
  apply GlobalFaceProduct.exists_regular_actual_witness P H hr ht hrt hrM ha
    hreg hε hμ hcount hσ hvolume works _ hbudget
  rw [GlobalFaceProduct.productLaw_eq_pi ht ha]
  exact hsuccess

end
