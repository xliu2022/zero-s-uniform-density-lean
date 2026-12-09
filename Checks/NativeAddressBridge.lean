module

import GeneralUniformTuran.AddressCellDensity
import GeneralUniformTuran.AddressFaceProduct
import GeneralUniformTuran.NativeAddressAvoidance
import GeneralUniformTuran.GlobalFaceProduct
import GeneralUniformTuran.NativeSelectedEmbedding

/-!
# Expanded checks for the native regular-address bridge

These examples expose the original test family, genuine ordered vertex
cells, the actual head product, and the single global cleanup budget. Cell
partitions, cell counts, sampling identifications, and exceptional-address
probabilities are conclusions of the imported development, not hypotheses
of these checks.
-/

open GeneralUniformTuran UniformTuran UniformTuran.Regularity
open UniformTuran.Probability UniformTuran.ClusterAveraging
open PositionAddresses AddressInputCells AddressSamplingBridge AddressFaceProduct
open RegularityCompletion ProductExposure NativeAddressAvoidance
open NativeSelectedEmbedding
open scoped BigOperators Classical

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The original input cylinder, including uncovered positions, is covered
by precisely the compatible native full-address cells. -/
example {r height : ℕ} {a : ℕ → ℕ} {K W : Type*}
    [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
    (P : LabelSystem (fun _ : K => W) a height) (hh : r - 1 ≤ height)
    (S : TestFamily r) (κ : coveredPositions S ↪ K) (β : Labels r a) :
    Finset.univ.biUnion (cells P hh S κ β) =
      crossingCylinder S (withClusterRoles S
        (InputCylinder.relations S (conditions P β)) Prod.fst κ) :=
  cells_cover P hh S κ β

/-- Full address records are pairwise disjoint even before counting
regularity proves that each individual cell is nonempty. -/
example {r height : ℕ} {a : ℕ → ℕ} {K W : Type*}
    [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
    (P : LabelSystem (fun _ : K => W) a height) (hh : r - 1 ≤ height)
    (S : TestFamily r) (κ : coveredPositions S ↪ K) (β : Labels r a)
    (z z' : AddressInputCells.Completion S κ β) (hne : z ≠ z') :
    Disjoint (cells P hh S κ β z) (cells P hh S κ β z') :=
  cells_disjoint P hh S κ β z z' hne

/-- Native density alone supplies the host edge inequality; the other
assumptions are concrete regularity and numerical tolerances. -/
example {r height : ℕ} {a : ℕ → ℕ} {K W : Type*}
    [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W] [Nonempty W]
    (P : LabelSystem (fun _ : K => W) a height) (hh : r - 1 ≤ height)
    {ε μ d η : ℝ} {M T : ℕ} {S : TestFamily r} {H : UHypergraph r (K × W)}
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hμsmall : μ ≤ 1 / 100)
    (ha : ∀ k, 2 ≤ k → k ≤ height → 0 < a k)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M height μ)
    (hrM : r ≤ M) (hr : 2 ≤ r) (hT : 0 < T) (ht : Fintype.card K ≤ T)
    (hlabels : ∀ k, 2 ≤ k → k ≤ r - 1 → a k ≤ T)
    (hH : Dense S d η H) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hrK : r ≤ Fintype.card K) (hlarge : (r : ℝ)^2 / Fintype.card K ≤ d / 32)
    (hη : η ≤ d * AddressDensityBounds.fraction T r (r - 1) / 16)
    (κ : coveredPositions S ↪ K) (β : Labels r a) :
    letI := completion_nonempty S κ β hrK
    d / 4 ≤ (FinLaw.uniform (AddressInputCells.Completion S κ β)).prob
      (fun z => d / 2 ≤ HostCompletionRepair.cellDensity
        (fun x => tupleImage x ∈ H.edges) (nativeCell P hh z.val.1 z.val.2)) := by
  let := completion_nonempty S κ β hrK
  exact native_good_completion_lower P hh hreg hε hμ hμsmall ha hcount hrM hr
    hT ht hlabels hH hd hrK hlarge hη κ β

/-- The genuine native cell density equals the density of the same top
polyad in the sigma vertex model used by embedding. -/
example {r height : ℕ} {a : ℕ → ℕ} {K W : Type*}
    [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
    (P : LabelSystem (fun _ : K => W) a height) (hh : r - 1 ≤ height)
    (H : UHypergraph r (Σ _ : K, W)) (φ : Fin r ↪ K) (β : Labels r a) :
    HostCompletionRepair.cellDensity
      (fun x => tupleImage x ∈ (H.map (Equiv.sigmaEquivProd K W).toEmbedding).edges)
      (nativeCell P hh φ β) =
      polyadDensity (tupleHost (clusterSet φ))
        (H.castArity (card_clusterSet φ).symm)
        (boundaryGraph (P.addressCells hh (pushLabels φ β)) (clusterSet φ)) :=
  AddressCellDensity.nativeCell_polyadDensity P hh H φ β

/-- Reindexing the original proper-face head product preserves its exact
law, with singleton heads exactly at uncovered positions. -/
example {r t : ℕ} {a : ℕ → ℕ} [Nonempty (Fin t)]
    [∀ A : NumericFace r, Nonempty (Fin (a A.val.card))]
    (hr : 2 ≤ r) (S : TestFamily r) (input : Values r t a)
    (good : (Fin r ↪ Fin t) → Labels r a → Prop) :
    (futureLaw (fun A : ProperCoordinate r => FinLaw.uniform (CoordinateCell t a A))
      (faceInputMask S)).prob (fun heads => localKernel hr good
        (assemble (faceInputMask S) (fun A => input A.val) heads)) =
    (headLaw (K := Fin t) (a := a) S).prob (fun x =>
      kernel good (assemble (coveredPositions S) (fun i => readClusters hr input i.val) x.1)
        (assemble (inputNumericMask S) (inputLabels S (readNumeric input)) x.2)) :=
  prob_localKernel_split hr S input good

/-- Every input assignment works, including collisions. No conditional
sampling statement or input admissibility certificate is assumed. -/
example {r t height : ℕ} {a : ℕ → ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] [Nonempty W] [Nonempty (Fin t)]
    [∀ A : NumericFace r, Nonempty (Fin (a A.val.card))]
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
    (input : Old (β := CoordinateCell t a) (faceInputMask S)) :
    d / 4 ≤ (futureLaw (fun A : ProperCoordinate r => FinLaw.uniform (CoordinateCell t a A))
      (faceInputMask S)).prob (fun heads =>
        let x := assemble (faceInputMask S) input heads
        ¬Function.Injective (readClusters hr x) ∨
          ∃ hi : Function.Injective (readClusters hr x),
            d / 2 ≤ HostCompletionRepair.cellDensity (fun z => tupleImage z ∈ H.edges)
              (nativeCell P hh ⟨readClusters hr x, hi⟩ (readNumeric x))) :=
  native_proper_input_lower P hh hreg hε hμ hμsmall ha hcount hrM hr
    hT ht hlabels hH hd hrt hlarge hη input

/-- The current-edge bound is already on the original global actual-face
future law, after an arbitrary old assignment has been fixed. -/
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
    d / 4 ≤ (futureLaw (actualLaw r n t a) (LayeredProductModel.exposedFaces w before)).prob
      (fun future => LayeredProductModel.edgeEvent F
        (actualKernels F hr (nativeGood P hh H d)) e
        (assemble (LayeredProductModel.exposedFaces w before) old future)) :=
  current_native_edge_lower_permuted F P hh hreg hε hμ hμsmall ha hcount hrM hr
    hT ht hlabels hH hd hrt hlarge hη w e hstages hpattern hmask old

/-- The exceptional probability is derived from the strong partition's
actual irregular carrier, without assuming any probability bound. -/
example {r t N : ℕ} {a : ℕ → ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] [Nonempty W]
    (P : LabelSystem (fun _ : Fin t => W) a (r - 1))
    (H : UHypergraph r (Σ _ : Fin t, W)) {ε μ σ : ℝ} {M R : ℕ}
    (hr : 2 ≤ r) (ht : 0 < t) (hrt : r ≤ t) (hrM : r ≤ M)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ ≤ 1 / 100)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ) (hσ : 0 ≤ σ)
    (hvolume : ((StrongRegularity.irregularTopCarrier P H σ R).card : ℝ) ≤
      σ * (AddressSelection.crossingCarrier
        (Vertex := fun _ : Fin t => W) Finset.univ r).card)
    (e : Fin r ↪ Fin N) :
    (globalAddressLaw N ht ha).prob
      (fun z => rawIrregular P H σ R (localOutcome e z)) ≤ 2 * σ :=
  local_irregular_probability_le_twice P H hr ht hrt hrM ha hreg hε hμ hcount hσ hvolume e

/-- A witness selected after all random choices is still compatible with
one global collision and irregularity cleanup. -/
example {r t N : ℕ} {a : ℕ → ℕ} {W Witness : Type*}
    [Fintype W] [DecidableEq W] [Nonempty W]
    (P : LabelSystem (fun _ : Fin t => W) a (r - 1))
    (H : UHypergraph r (Σ _ : Fin t, W)) {ε μ σ α : ℝ} {M R : ℕ}
    (hr : 2 ≤ r) (ht : 0 < t) (hrt : r ≤ t) (hrM : r ≤ M)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ ≤ 1 / 100)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ) (hσ : 0 ≤ σ)
    (hvolume : ((StrongRegularity.irregularTopCarrier P H σ R).card : ℝ) ≤
      σ * (AddressSelection.crossingCarrier
        (Vertex := fun _ : Fin t => W) Finset.univ r).card)
    (works : (Fin N → Fin t) → GlobalLabels N r a → Witness → Prop)
    (hsuccess : α ≤ (globalAddressLaw N ht ha).prob
      (fun z => ∃ witness, works z.1 z.2 witness))
    (hbudget : (N : ℝ)^2 / t + (N.choose r : ℝ) * (2 * σ) < α) :
    ∃ (clusters : Fin N ↪ Fin t) (labels : GlobalLabels N r a) (witness : Witness),
      0 < (addressLaw a (Finset.univ : Finset (Fin N)) (r - 1) ha).weight labels ∧
      works clusters labels witness ∧
      ∀ e : Subsets (Finset.univ : Finset (Fin N)) r,
        P.topAddressRegular H le_rfl σ R (clusterSet ((edgeOrder e).trans clusters))
          (pushLabels ((edgeOrder e).trans clusters) (localLabels (edgeOrder e) labels)) :=
  exists_regular_adaptive_witness P H hr ht hrt hrM ha hreg hε hμ hcount hσ hvolume
    works hsuccess hbudget

/-- Cleanup starts from the very same product on actual proper faces used
by the layered exposure argument. -/
example {r t N : ℕ} {a : ℕ → ℕ} {W Witness : Type*}
    [Fintype W] [DecidableEq W] [Nonempty W]
    (P : LabelSystem (fun _ : Fin t => W) a (r - 1))
    (H : UHypergraph r (Σ _ : Fin t, W)) {ε μ σ α : ℝ} {M R : ℕ}
    (hr : 2 ≤ r) (ht : 0 < t) (hrt : r ≤ t) (hrM : r ≤ M)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : μ ≤ 1 / 100)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ) (hσ : 0 ≤ σ)
    (hvolume : ((StrongRegularity.irregularTopCarrier P H σ R).card : ℝ) ≤
      σ * (AddressSelection.crossingCarrier
        (Vertex := fun _ : Fin t => W) Finset.univ r).card)
    (works : GlobalFaceProduct.GlobalValues r N t a → Witness → Prop)
    (hsuccess : α ≤ (GlobalFaceProduct.productLaw ht ha).prob
      (fun x => ∃ witness, works x witness))
    (hbudget : (N : ℝ)^2 / t + (N.choose r : ℝ) * (2 * σ) < α) :
    ∃ (clusters : Fin N ↪ Fin t) (labels : GlobalLabels N r a) (witness : Witness),
      0 < (addressLaw a (Finset.univ : Finset (Fin N)) (r - 1) ha).weight labels ∧
      works ((GlobalFaceProduct.valuesEquiv hr).symm (clusters, labels)) witness ∧
      ∀ e : Subsets (Finset.univ : Finset (Fin N)) r,
        P.topAddressRegular H le_rfl σ R (clusterSet ((edgeOrder e).trans clusters))
          (pushLabels ((edgeOrder e).trans clusters) (localLabels (edgeOrder e) labels)) :=
  GlobalFaceProduct.exists_regular_actual_witness P H hr ht hrt hrM ha hreg hε hμ
    hcount hσ hvolume works hsuccess hbudget

/-- Local addresses on every selected edge are restrictions of one
genuine global native address, rather than separate compatibility data. -/
example {r N t : ℕ} {a : ℕ → ℕ} (clusters : Fin N ↪ Fin t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) (labels : GlobalLabels N r a)
    (e : Fin r ↪ Fin N) :
    addressRestrict (Finset.subset_univ (clusterSet (e.trans clusters))) le_rfl
      (extendLabels clusters ha labels) =
      pushLabels (e.trans clusters) (localLabels e labels) :=
  localAddress_extend clusters ha labels e

/-- The selected vertex map and its actual regular good cells give a copy
in the original host. No retained-copy or host-copy premise is present. -/
example {r n N t : ℕ} {a : ℕ → ℕ} {W V : Type*}
    [Fintype W] [DecidableEq W] [Nonempty W] [Fintype V] [DecidableEq V]
    (P : LabelSystem (fun _ : Fin t => W) a (r - 1))
    (F : UHypergraph r (Fin n)) (H : UHypergraph r V)
    (vertexMap : (Σ _ : Fin t, W) ↪ V)
    (clusters : Fin N ↪ Fin t) (labels : GlobalLabels N r a) (f : Fin n ↪ Fin N)
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    {ε σ d : ℝ} {R : ℕ} (hd : 0 < d) (hε₀ : 0 ≤ ε)
    (hlow : P.LowRegular ε)
    (hcount : ε ≤ AddressCounting.uniformTolerance a t (r - 1) (1 / 4))
    (hε : ε ≤ embeddingLowTolerance n r a)
    (hσ : σ ≤ embeddingSigma n r (d / 2))
    (hR : embeddingRequiredTests n r (d / 2) a ≤ R)
    (hregular : ∀ e : {e // e ∈ F.edges},
      P.topAddressRegular (H.induced vertexMap) le_rfl σ R
        (clusterSet ((edgeOrder (selectedEdge F f e)).trans clusters))
        (pushLabels ((edgeOrder (selectedEdge F f e)).trans clusters)
          (localLabels (edgeOrder (selectedEdge F f e)) labels)))
    (hgood : ∀ e : {e // e ∈ F.edges}, nativeGood P le_rfl
      ((H.induced vertexMap).map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding) d
      ((edgeOrder (selectedEdge F f e)).trans clusters)
      (localLabels (edgeOrder (selectedEdge F f e)) labels)) :
    ∃ g : Fin n ↪ V, ∀ e ∈ F.edges, e.map g ∈ H.edges :=
  containsCopy_original_of_selected P F H vertexMap clusters labels f hr hrn ha hd hε₀
    hlow hcount hε hσ hR hregular hgood

/-- This last check deliberately retains the positive product-selection
premise. All cleanup, address consistency, regular-complex lifting, and
transport back to the original host are then genuine conclusions. -/
example {r n N t : ℕ} {a : ℕ → ℕ} {W V : Type*}
    [Fintype W] [DecidableEq W] [Nonempty W] [Fintype V] [DecidableEq V]
    (P : LabelSystem (fun _ : Fin t => W) a (r - 1))
    (F : UHypergraph r (Fin n)) (H : UHypergraph r V)
    (vertexMap : (Σ _ : Fin t, W) ↪ V)
    (hr : 2 ≤ r) (hrn : r ≤ n) (ht : 0 < t) (hrt : r ≤ t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    {ε μ σ d α : ℝ} {M R : ℕ} (hd : 0 < d) (hε₀ : 0 ≤ ε)
    (hlow : P.LowRegular ε) (hrM : r ≤ M) (hμ : μ ≤ 1 / 100)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ)
    (hcountAll : ε ≤ AddressCounting.uniformTolerance a t (r - 1) (1 / 4))
    (hε : ε ≤ embeddingLowTolerance n r a) (hσ₀ : 0 ≤ σ)
    (hσ : σ ≤ embeddingSigma n r (d / 2))
    (hR : embeddingRequiredTests n r (d / 2) a ≤ R)
    (hvolume : ((StrongRegularity.irregularTopCarrier P (H.induced vertexMap) σ R).card : ℝ) ≤
      σ * (AddressSelection.crossingCarrier
        (Vertex := fun _ : Fin t => W) Finset.univ r).card)
    (hsuccess : α ≤ (GlobalFaceProduct.productLaw ht ha).prob
      (fun x : GlobalFaceProduct.GlobalValues r N t a =>
        ∃ f : Fin n ↪ Fin N, selectedKernelSuccess P F (H.induced vertexMap) hr d x f))
    (hbudget : (N : ℝ)^2 / t + (N.choose r : ℝ) * (2 * σ) < α) :
    ∃ g : Fin n ↪ V, ∀ e ∈ F.edges, e.map g ∈ H.edges :=
  containsCopy_original_of_positive_product_selection P F H vertexMap hr hrn ht hrt ha
    hd hε₀ hlow hrM hμ hcount hcountAll hε hσ₀ hσ hR hvolume hsuccess hbudget

end
