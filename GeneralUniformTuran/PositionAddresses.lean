module

public import GeneralUniformTuran.FaceLayered
public import UniformTuran.Regularity.AddressCoordinateBridge

/-!
# Position labels and native partition addresses

Numerical labels belong to proper faces of size at least two. Singleton
information is the cluster at the corresponding position. An injective
assignment of clusters transports the numerical labels to the native
address on precisely its range. All transports below preserve individual
face sizes and the actual ordered tuples.
-/

@[expose] public section

namespace GeneralUniformTuran.PositionAddresses

open UniformTuran UniformTuran.Regularity

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The numerical coordinates of a proper lower address. -/
abbrev NumericFace (r : ℕ) :=
  AddressFace (Finset.univ : Finset (Fin r)) (r - 1)

/-- Independent numerical labels, with the alphabet determined by face size. -/
abbrev Labels (r : ℕ) (a : ℕ → ℕ) :=
  (A : NumericFace r) → Fin (a A.val.card)

variable {r : ℕ} {a : ℕ → ℕ}

/-- Regard a numerical coordinate as a nonempty proper coordinate face. -/
def asProper (A : NumericFace r) : ProperCoordinate r :=
  ⟨A.val, (isProperFace_iff_nonempty_card_lt A.val).mpr
    ⟨Finset.card_pos.mp (by omega), by
      have h := A.property.2
      omega⟩⟩

/-- A proper coordinate of size at least two carries a numerical label. -/
def ofProper (A : ProperCoordinate r) (hA : 2 ≤ A.val.card) : NumericFace r :=
  ⟨A.val, Finset.subset_univ _, hA, by
    have h := (isProperFace_iff_nonempty_card_lt A.val).mp A.property
    omega⟩

@[simp] theorem ofProper_asProper (A : NumericFace r) :
    ofProper (asProper A) A.property.2.1 = A := rfl

@[simp] theorem asProper_ofProper (A : ProperCoordinate r) (hA : 2 ≤ A.val.card) :
    asProper (ofProper A hA) = A := rfl

/-- The arbitrary input downset restricted to numerical coordinates. -/
def inputNumericMask (S : TestFamily r) : Finset (NumericFace r) :=
  Finset.univ.filter fun A => asProper A ∈ faceInputMask S

@[simp] theorem mem_inputNumericMask (S : TestFamily r) (A : NumericFace r) :
    A ∈ inputNumericMask S ↔ asProper A ∈ faceInputMask S := by
  simp [inputNumericMask]

section Clusters

variable {K : Type*}

/-- The exact range of an injective cluster assignment. -/
def clusterSet (φ : Fin r ↪ K) : Finset K := Finset.univ.map φ

@[simp] theorem mem_clusterSet (φ : Fin r ↪ K) (k : K) :
    k ∈ clusterSet φ ↔ ∃ i, φ i = k := by
  simp [clusterSet]

@[simp] theorem card_clusterSet (φ : Fin r ↪ K) : (clusterSet φ).card = r := by
  simp [clusterSet]

/-- Enumerate the range in the original position order, without sorting it. -/
def clusterEquiv (φ : Fin r ↪ K) : Fin r ≃ ↥(clusterSet φ) :=
  Equiv.ofBijective (fun i => ⟨φ i, (mem_clusterSet φ _).mpr ⟨i, rfl⟩⟩) (by
    constructor
    · intro i j hij
      exact φ.injective (congrArg Subtype.val hij)
    · intro k
      obtain ⟨i, hi⟩ := (mem_clusterSet φ k.val).mp k.property
      exact ⟨i, Subtype.ext hi⟩)

@[simp] theorem clusterEquiv_val (φ : Fin r ↪ K) (i : Fin r) :
    (clusterEquiv φ i).val = φ i := rfl

@[simp] theorem clusterEmbedding_clusterEquiv (φ : Fin r ↪ K) :
    AddressCoordinates.clusterEmbedding (clusterEquiv φ) = φ := by
  ext i
  rfl

/-- Send a position face to the corresponding native cluster face. -/
def mapFace (φ : Fin r ↪ K) (A : NumericFace r) :
    AddressFace (clusterSet φ) (r - 1) :=
  ⟨A.val.map φ, Finset.map_subset_map.mpr A.property.1,
    by simpa using A.property.2.1, by simpa using A.property.2.2⟩

@[simp] theorem mapFace_card (φ : Fin r ↪ K) (A : NumericFace r) :
    (mapFace φ A).val.card = A.val.card := Finset.card_map _

theorem mapFace_injective (φ : Fin r ↪ K) : Function.Injective (mapFace φ) := by
  intro A B h
  apply Subtype.ext
  exact Finset.map_injective φ (congrArg Subtype.val h)

theorem mapFace_surjective (φ : Fin r ↪ K) : Function.Surjective (mapFace φ) := by
  intro B
  let A := B.val.preimage φ φ.injective.injOn
  have hmap : A.map φ = B.val := by
    ext k
    constructor
    · intro hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
      exact Finset.mem_preimage.mp hi
    · intro hk
      obtain ⟨i, rfl⟩ := (mem_clusterSet φ k).mp (B.property.1 hk)
      exact Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hk, rfl⟩
  have hcard : A.card = B.val.card := by
    rw [← Finset.card_map φ, hmap]
  refine ⟨⟨A, Finset.subset_univ _, ?_, ?_⟩, Subtype.ext hmap⟩
  · simpa only [hcard] using B.property.2.1
  · simpa only [hcard] using B.property.2.2

/-- Position faces and native cluster faces are in bijection. -/
def faceEquiv (φ : Fin r ↪ K) : NumericFace r ≃ AddressFace (clusterSet φ) (r - 1) :=
  Equiv.ofBijective (mapFace φ) ⟨mapFace_injective φ, mapFace_surjective φ⟩

@[simp] theorem faceEquiv_apply (φ : Fin r ↪ K) (A : NumericFace r) :
    faceEquiv φ A = mapFace φ A := rfl

/-- Transport every numerical label to its actual cluster face. -/
def pushLabels (φ : Fin r ↪ K) : Labels r a ≃ Address a (clusterSet φ) (r - 1) :=
  (faceEquiv φ).piCongr fun A => finCongr (congrArg a (mapFace_card φ A).symm)

@[simp] theorem pullLabels_apply_val (φ : Fin r ↪ K)
    (α : Address a (clusterSet φ) (r - 1)) (A : NumericFace r) :
    ((pushLabels φ).symm α A).val = (α (mapFace φ A)).val := rfl

@[simp] theorem pushLabels_apply_val (φ : Fin r ↪ K) (β : Labels r a)
    (A : NumericFace r) :
    (pushLabels φ β (mapFace φ A)).val = (β A).val := by
  have h := pullLabels_apply_val φ (pushLabels φ β) A
  rw [(pushLabels φ).symm_apply_apply β] at h
  exact h.symm

variable {W : Type*}

/-- The native ordered tuple, expressed in the equal-cluster vertex type. -/
def orderedTuple (φ : Fin r ↪ K)
    (x : CrossingTuple (fun _ : K => W) (clusterSet φ)) : Fin r ↪ K × W :=
  (AddressCoordinates.orderedTuple (clusterEquiv φ) x).trans
    (Equiv.sigmaEquivProd K W).toEmbedding

@[simp] theorem orderedTuple_apply (φ : Fin r ↪ K)
    (x : CrossingTuple (fun _ : K => W) (clusterSet φ)) (i : Fin r) :
    orderedTuple φ x i = (φ i, x (clusterEquiv φ i)) := rfl

@[simp] theorem orderedTuple_fst (φ : Fin r ↪ K)
    (x : CrossingTuple (fun _ : K => W) (clusterSet φ)) (i : Fin r) :
    (orderedTuple φ x i).1 = φ i := rfl

theorem orderedTuple_injective (φ : Fin r ↪ K) :
    Function.Injective (orderedTuple (W := W) φ) := by
  intro x y hxy
  funext k
  have hi := congrArg (fun z : Fin r ↪ K × W => (z ((clusterEquiv φ).symm k)).2) hxy
  change x (clusterEquiv φ ((clusterEquiv φ).symm k)) =
    y (clusterEquiv φ ((clusterEquiv φ).symm k)) at hi
  rw [(clusterEquiv φ).apply_symm_apply k] at hi
  exact hi

theorem exists_orderedTuple_of_roles (φ : Fin r ↪ K) (x : Fin r ↪ K × W)
    (hroles : ∀ i, (x i).1 = φ i) :
    ∃ y : CrossingTuple (fun _ : K => W) (clusterSet φ), orderedTuple φ y = x := by
  let y : CrossingTuple (fun _ : K => W) (clusterSet φ) :=
    fun k => (x ((clusterEquiv φ).symm k)).2
  refine ⟨y, ?_⟩
  apply Function.Embedding.ext
  intro i
  apply Prod.ext
  · exact (hroles i).symm
  · change (x ((clusterEquiv φ).symm (clusterEquiv φ i))).2 = (x i).2
    rw [Equiv.symm_apply_apply]

variable [DecidableEq K]

/-- The actual vertices of a local assignment, in the native sigma model. -/
def localVertices {A : Finset (Fin r)} (x : A → K × W) : Finset (Σ _ : K, W) :=
  Finset.univ.image fun i => (Equiv.sigmaEquivProd K W).symm (x i)

/-- The face restriction of the actual ordered tuple is exactly the
restriction used by the native address system. -/
theorem localVertices_orderedTuple (φ : Fin r ↪ K)
    (x : CrossingTuple (fun _ : K => W) (clusterSet φ)) (A : NumericFace r) :
    localVertices (fun i : A.val => orderedTuple φ x i.val) =
      tupleVertices (tupleRestrict (mapFace φ A).property.1 x) := by
  classical
  ext z
  simp only [localVertices, Finset.mem_image, Finset.mem_univ, true_and,
    mem_tupleVertices]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩, rfl⟩
  · rintro ⟨hz, hx⟩
    obtain ⟨i, hi, hiz⟩ := Finset.mem_map.mp hz
    refine ⟨⟨i, hi⟩, ?_⟩
    cases z with
    | mk k w =>
      dsimp at hiz hx ⊢
      subst k
      exact congrArg (Sigma.mk (φ i)) hx

end Clusters

end

end GeneralUniformTuran.PositionAddresses
