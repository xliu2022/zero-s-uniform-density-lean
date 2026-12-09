module

public import GeneralUniformTuran.NativeAddressAvoidance
public import GeneralUniformTuran.AddressCellDensity
public import GeneralUniformTuran.GlobalFaceProduct
public import UniformTuran.Regularity.RetainedModel

/-!
# Lifting a selected regular address pattern into the actual host

Global candidate-face labels are transported along one injective assignment
of clusters. Extending them to unused host faces produces one consistent
native lower complex. The selected vertex map gives a real copy in its
retained cluster configuration, whose already proved regular-complex
embedding theorem supplies an ordinary copy in the original host.
-/

@[expose] public section

namespace GeneralUniformTuran.NativeSelectedEmbedding

open UniformTuran UniformTuran.UHypergraph UniformTuran.Regularity
open UniformTuran.ClusterAveraging PositionAddresses NativeAddressAvoidance

noncomputable section

attribute [local instance] Classical.propDecidable

variable {r n N t : ℕ} {a : ℕ → ℕ}

/-- Map an actual numerical candidate face to its assigned host clusters. -/
def mapGlobalFace (clusters : Fin N ↪ Fin t)
    (A : AddressFace (Finset.univ : Finset (Fin N)) (r - 1)) :
    AddressFace (Finset.univ : Finset (Fin t)) (r - 1) :=
  ⟨A.val.map clusters, Finset.subset_univ _,
    by simpa using A.property.2.1, by simpa using A.property.2.2⟩

@[simp] theorem mapGlobalFace_card (clusters : Fin N ↪ Fin t)
    (A : AddressFace (Finset.univ : Finset (Fin N)) (r - 1)) :
    (mapGlobalFace clusters A).val.card = A.val.card := Finset.card_map _

theorem mapGlobalFace_injective (clusters : Fin N ↪ Fin t) :
    Function.Injective (mapGlobalFace (r := r) clusters) := by
  intro A B h
  exact Subtype.ext (Finset.map_injective clusters (congrArg Subtype.val h))

/-- The native global host address agrees with every candidate face.
Unused faces receive the valid numerical label zero. -/
def extendLabels (clusters : Fin N ↪ Fin t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    (labels : GlobalLabels N r a) : Address a (Finset.univ : Finset (Fin t)) (r - 1) :=
  fun B => if hB : ∃ A, mapGlobalFace clusters A = B then
    Fin.cast (congrArg a ((mapGlobalFace_card clusters hB.choose).symm.trans
      (congrArg (fun C : AddressFace (Finset.univ : Finset (Fin t)) (r - 1) => C.val.card)
        hB.choose_spec))) (labels hB.choose)
  else ⟨0, ha B.val.card B.property.2.1 B.property.2.2⟩

@[simp] theorem extendLabels_map_val (clusters : Fin N ↪ Fin t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) (labels : GlobalLabels N r a)
    (A : AddressFace (Finset.univ : Finset (Fin N)) (r - 1)) :
    (extendLabels clusters ha labels (mapGlobalFace clusters A)).val = (labels A).val := by
  have hex : ∃ B, mapGlobalFace clusters B = mapGlobalFace clusters A := ⟨A, rfl⟩
  have hA : hex.choose = A := mapGlobalFace_injective clusters hex.choose_spec
  simp only [extendLabels, dite_eq_left hex, Fin.val_cast]
  exact congrArg (fun B => (labels B).val) hA

/-- The global candidate coordinate seen by one position face. -/
def positionGlobalFace (e : Fin r ↪ Fin N) (A : NumericFace r) :
    AddressFace (Finset.univ : Finset (Fin N)) (r - 1) :=
  ⟨(mapFace e A).val, Finset.subset_univ _, (mapFace e A).property.2⟩

theorem positionGlobalFace_trans (clusters : Fin N ↪ Fin t)
    (e : Fin r ↪ Fin N) (A : NumericFace r) :
    positionGlobalFace (e.trans clusters) A = mapGlobalFace clusters (positionGlobalFace e A) := by
  apply Subtype.ext
  exact (Finset.map_map _ _ _).symm

/-- Every completed local address is exactly a restriction of the same
extended global host address. This is the required complex consistency. -/
theorem localAddress_extend (clusters : Fin N ↪ Fin t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) (labels : GlobalLabels N r a)
    (e : Fin r ↪ Fin N) :
    addressRestrict (Finset.subset_univ (clusterSet (e.trans clusters))) le_rfl
      (extendLabels clusters ha labels) =
      pushLabels (e.trans clusters) (localLabels e labels) := by
  funext B
  obtain ⟨A, rfl⟩ := (faceEquiv (e.trans clusters)).surjective B
  apply Fin.ext
  rw [faceEquiv_apply, pushLabels_apply_val]
  change (extendLabels clusters ha labels (positionGlobalFace (e.trans clusters) A)).val =
    (labels (positionGlobalFace e A)).val
  rw [positionGlobalFace_trans, extendLabels_map_val]

@[simp] theorem clusterSet_edgeOrder
    (e : Subsets (Finset.univ : Finset (Fin N)) r) : clusterSet (edgeOrder e) = e.val :=
  Finset.map_orderEmbOfFin_univ e.val (Finset.mem_powersetCard.mp e.property).2

theorem clusterSet_edgeOrder_trans (clusters : Fin N ↪ Fin t)
    (e : Subsets (Finset.univ : Finset (Fin N)) r) :
    clusterSet ((edgeOrder e).trans clusters) = e.val.map clusters := by
  rw [clusterSet, ← Finset.map_map]
  change (clusterSet (edgeOrder e)).map clusters = _
  rw [clusterSet_edgeOrder]

/-- The actual candidate edge selected by the vertex map. The map itself
need not preserve order; its image is enumerated in the candidate order. -/
def selectedEdge (F : UHypergraph r (Fin n)) (f : Fin n ↪ Fin N)
    (e : {e // e ∈ F.edges}) : Subsets (Finset.univ : Finset (Fin N)) r :=
  ⟨e.val.map f, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by simpa using F.uniform e.val e.property⟩⟩

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (P : LabelSystem (fun _ : Fin t => W) a (r - 1))

/-- A regular good candidate edge is retained in the actual cluster
configuration of the common extended address. -/
theorem selected_edge_retained
    (H : UHypergraph r (Σ _ : Fin t, W)) (clusters : Fin N ↪ Fin t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) (labels : GlobalLabels N r a)
    (e : Subsets (Finset.univ : Finset (Fin N)) r) (σ d : ℝ) (R : ℕ)
    (hregular : P.topAddressRegular H le_rfl σ R
      (clusterSet ((edgeOrder e).trans clusters))
      (pushLabels ((edgeOrder e).trans clusters) (localLabels (edgeOrder e) labels)))
    (hgood : AddressSamplingBridge.nativeGood P le_rfl
      (H.map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding) d
      ((edgeOrder e).trans clusters) (localLabels (edgeOrder e) labels)) :
    P.retainedConfiguration H σ (d / 2) R (extendLabels clusters ha labels)
      ⟨clusterSet ((edgeOrder e).trans clusters), card_clusterSet _⟩ = true := by
  rw [LabelSystem.retainedConfiguration, LabelSystem.retainAddress_eq_true,
    localAddress_extend]
  exact ⟨hregular, (AddressCellDensity.nativeGood_iff P le_rfl H d _ _).mp hgood⟩

variable [Nonempty W]

/-- A genuinely selected copy whose edge addresses are good and regular
lifts to the actual host. Its retained-cluster copy is constructed here. -/
theorem containsCopy_of_selected
    (F : UHypergraph r (Fin n)) (H : UHypergraph r (Σ _ : Fin t, W))
    (clusters : Fin N ↪ Fin t) (labels : GlobalLabels N r a) (f : Fin n ↪ Fin N)
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    {ε σ d : ℝ} {R : ℕ} (hd : 0 < d) (hε₀ : 0 ≤ ε)
    (hlow : P.LowRegular ε)
    (hcount : ε ≤ AddressCounting.uniformTolerance a t (r - 1) (1 / 4))
    (hε : ε ≤ embeddingLowTolerance n r a)
    (hσ : σ ≤ embeddingSigma n r (d / 2))
    (hR : embeddingRequiredTests n r (d / 2) a ≤ R)
    (hregular : ∀ e : {e // e ∈ F.edges}, P.topAddressRegular H le_rfl σ R
      (clusterSet ((edgeOrder (selectedEdge F f e)).trans clusters))
      (pushLabels ((edgeOrder (selectedEdge F f e)).trans clusters)
        (localLabels (edgeOrder (selectedEdge F f e)) labels)))
    (hgood : ∀ e : {e // e ∈ F.edges}, AddressSamplingBridge.nativeGood P le_rfl
      (H.map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding) d
      ((edgeOrder (selectedEdge F f e)).trans clusters)
      (localLabels (edgeOrder (selectedEdge F f e)) labels)) :
    ContainsCopy F H := by
  let ω := extendLabels clusters ha labels
  have hretained : ContainsCopy F (P.retainedConfiguration H σ (d / 2) R ω).toHypergraph := by
    refine ⟨f.trans clusters, ?_⟩
    intro e he
    let E := selectedEdge F f ⟨e, he⟩
    let I : RSubset r t :=
      ⟨clusterSet ((edgeOrder E).trans clusters), card_clusterSet _⟩
    have hret := selected_edge_retained P H clusters ha labels E σ d R
      (hregular ⟨e, he⟩) (hgood ⟨e, he⟩)
    have hmem := (Configuration.mem_toHypergraph
      (P.retainedConfiguration H σ (d / 2) R ω) I).mpr hret
    have hI : I.val = e.map (f.trans clusters) := by
      change clusterSet ((edgeOrder E).trans clusters) = _
      rw [clusterSet_edgeOrder_trans]
      exact Finset.map_map _ _ _
    exact hI ▸ hmem
  rw [P.retainedConfiguration_eq_regularCellConfiguration H (by omega) σ (d / 2) R ω]
    at hretained
  apply containsCopy_of_regularCellConfiguration F H (hostTopCells (P.addressCells le_rfl ω) H)
    hr hrn a ha _ (by linarith : 0 < d / 2) hε hσ hR ?_ ?_ ?_ hretained
  · intro I hI
    rw [hostTopCells_of_card_ne _ H I (by omega)]
    exact P.addressCells_eq_univ_of_card_le_one le_rfl ω (Finset.subset_univ I) hI
  · intro I hI hIr
    rw [boundaryGraph_hostTopCells _ H I (by omega) (by omega),
      hostTopCells_of_card_ne _ H I (by omega)]
    exact P.addressCells_regular_of_lowRegular hlow hε₀ (by norm_num : (1 / 4 : ℝ) < 1) ha
      (AddressCounting.uniformSmall_of_le hε₀ hcount) (by simp) le_rfl ω
      ⟨I, Finset.subset_univ I⟩ hI hIr
  · intro I hI x hx
    exact ((mem_hostTopCells _ H I hI x).mp hx).1

/-- The same selected pattern embeds in the original host from which the
tagged regular partition was induced. -/
theorem containsCopy_original_of_selected
    {V : Type*} [Fintype V] [DecidableEq V]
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
    (hgood : ∀ e : {e // e ∈ F.edges}, AddressSamplingBridge.nativeGood P le_rfl
      ((H.induced vertexMap).map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding) d
      ((edgeOrder (selectedEdge F f e)).trans clusters)
      (localLabels (edgeOrder (selectedEdge F f e)) labels)) :
    ContainsCopy F H :=
  containsCopy_trans (containsCopy_of_selected P F (H.induced vertexMap) clusters labels f
    hr hrn ha hd hε₀ hlow hcount hε hσ hR hregular hgood) (containsCopy_induced H vertexMap)

/-- A selected candidate copy succeeds when its genuine local face kernels
all succeed in the original actual-face product. Collision acceptance is
still present here and will be removed by the global cleanup theorem. -/
def selectedKernelSuccess (F : UHypergraph r (Fin n))
    (H : UHypergraph r (Σ _ : Fin t, W)) (hr : 2 ≤ r) (d : ℝ)
    (x : GlobalFaceProduct.GlobalValues r N t a) (f : Fin n ↪ Fin N) : Prop :=
  ∀ e : {e // e ∈ F.edges},
    let z := localOutcome (edgeOrder (selectedEdge F f e)) (GlobalFaceProduct.valuesEquiv hr x)
    AddressSamplingBridge.kernel
      (AddressSamplingBridge.nativeGood P le_rfl
        (H.map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding) d) z.1 z.2

/-- A positive product selection bound, together with the explicit global
bad-event budget, supplies an actual host copy. The product selection
probability is deliberately still a premise: this theorem performs its
entire cleanup and regular-host lifting consequence. -/
theorem containsCopy_of_positive_product_selection
    (F : UHypergraph r (Fin n)) (H : UHypergraph r (Σ _ : Fin t, W))
    (hr : 2 ≤ r) (hrn : r ≤ n) (ht : 0 < t) (hrt : r ≤ t)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
    {ε μ σ d α : ℝ} {M R : ℕ} (hd : 0 < d) (hε₀ : 0 ≤ ε)
    (hlow : P.LowRegular ε) (hrM : r ≤ M) (hμ : μ ≤ 1 / 100)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ)
    (hcountAll : ε ≤ AddressCounting.uniformTolerance a t (r - 1) (1 / 4))
    (hε : ε ≤ embeddingLowTolerance n r a) (hσ₀ : 0 ≤ σ)
    (hσ : σ ≤ embeddingSigma n r (d / 2))
    (hR : embeddingRequiredTests n r (d / 2) a ≤ R)
    (hvolume : ((StrongRegularity.irregularTopCarrier P H σ R).card : ℝ) ≤
      σ * (AddressSelection.crossingCarrier
        (Vertex := fun _ : Fin t => W) Finset.univ r).card)
    (hsuccess : α ≤ (GlobalFaceProduct.productLaw ht ha).prob
      (fun x : GlobalFaceProduct.GlobalValues r N t a =>
        ∃ f : Fin n ↪ Fin N, selectedKernelSuccess P F H hr d x f))
    (hbudget : (N : ℝ)^2 / t + (N.choose r : ℝ) * (2 * σ) < α) :
    ContainsCopy F H := by
  obtain ⟨clusters, labels, f, _, hselected, hregular⟩ :=
    GlobalFaceProduct.exists_regular_actual_witness P H hr ht hrt hrM ha
      hlow hε₀ hμ hcount hσ₀ hvolume (selectedKernelSuccess P F H hr d) hsuccess hbudget
  apply containsCopy_of_selected P F H clusters labels f hr hrn ha hd hε₀ hlow
    hcountAll hε hσ hR (fun e => hregular (selectedEdge F f e))
  intro e
  have hg := hselected e
  have hk : AddressSamplingBridge.kernel
      (AddressSamplingBridge.nativeGood P le_rfl
        (H.map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding) d)
      ((edgeOrder (selectedEdge F f e)).trans clusters)
      (localLabels (edgeOrder (selectedEdge F f e)) labels) := by
    simpa only [Equiv.apply_symm_apply, localOutcome, Function.Embedding.coe_trans,
      Function.comp_def] using hg
  exact (AddressSamplingBridge.kernel_embedding _ _ _).mp hk

/-- The positive product selection consequence also returns to the
original finite host from its genuine tagged regular partition. -/
theorem containsCopy_original_of_positive_product_selection
    {V : Type*} [Fintype V] [DecidableEq V]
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
    ContainsCopy F H :=
  containsCopy_trans
    (containsCopy_of_positive_product_selection P F (H.induced vertexMap) hr hrn ht hrt ha
      hd hε₀ hlow hrM hμ hcount hcountAll hε hσ₀ hσ hR hvolume hsuccess hbudget)
    (containsCopy_induced H vertexMap)

end

end GeneralUniformTuran.NativeSelectedEmbedding
