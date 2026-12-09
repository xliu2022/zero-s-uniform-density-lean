module

public import GeneralUniformTuran.AddressSamplingBridge
public import UniformTuran.Regularity.AddressTopCells

/-!
# Ordered-cell density is the native top-polyad density

The product vertex type used by the arbitrary-input cylinder and the sigma
vertex type used by the native embedding theorem differ only by the canonical
bijection. That bijection preserves both the entire address class and its
host-edge subset, hence their exact density ratio.
-/

@[expose] public section

namespace GeneralUniformTuran.AddressCellDensity

open UniformTuran UniformTuran.Regularity PositionAddresses AddressInputCells

noncomputable section

attribute [local instance] Classical.propDecidable

variable {r height : ℕ} {a : ℕ → ℕ} {K W : Type*}
variable [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]

omit [Fintype K] [Fintype W] in
/-- The actual ordered vertex set is precisely the native crossing set
under the sigma/product bijection. -/
theorem orderedTuple_vertices (φ : Fin r ↪ K)
    (x : CrossingTuple (fun _ : K => W) (clusterSet φ)) :
    tupleImage (PositionAddresses.orderedTuple φ x) =
      (tupleVertices x).map (Equiv.sigmaEquivProd K W).toEmbedding := by
  calc
    _ = (tupleImage (AddressCoordinates.orderedTuple (clusterEquiv φ) x)).map
        (Equiv.sigmaEquivProd K W).toEmbedding := by
      simp only [tupleImage, PositionAddresses.orderedTuple, Finset.map_map]
    _ = _ := by rw [AddressCoordinates.orderedTuple_vertices]

omit [Fintype K] [Fintype W] in
/-- Host edges are preserved by the same bijection, with no multiplicity. -/
theorem orderedTuple_host_edge (H : UHypergraph r (Σ _ : K, W)) (φ : Fin r ↪ K)
    (x : CrossingTuple (fun _ : K => W) (clusterSet φ)) :
    tupleImage (PositionAddresses.orderedTuple φ x) ∈
      (H.map (Equiv.sigmaEquivProd K W).toEmbedding).edges ↔ tupleVertices x ∈ H.edges := by
  rw [orderedTuple_vertices, UHypergraph.mem_map]
  constructor
  · rintro ⟨e, he, h⟩
    have h' := Finset.map_injective (Equiv.sigmaEquivProd K W).toEmbedding h
    exact h' ▸ he
  · intro hx
    exact ⟨tupleVertices x, hx, rfl⟩

variable (P : LabelSystem (fun _ : K => W) a height) (hh : r - 1 ≤ height)

/-- The exact count of actual ordered host edges in a native full cell. -/
theorem nativeCell_edge_card (H : UHypergraph r (Σ _ : K, W))
    (φ : Fin r ↪ K) (β : Labels r a) :
    ((nativeCell P hh φ β).filter (fun x => tupleImage x ∈
      (H.map (Equiv.sigmaEquivProd K W).toEmbedding).edges)).card =
        (P.hostAddressClass H hh (pushLabels φ β)).card := by
  rw [nativeCell, Finset.filter_image]
  simp_rw [orderedTuple_host_edge]
  rw [Finset.card_image_of_injective _ (PositionAddresses.orderedTuple_injective φ)]
  rfl

/-- The good-cell threshold is exactly the native address-host density
threshold, including the convention on empty cells. -/
theorem nativeCell_density (H : UHypergraph r (Σ _ : K, W))
    (φ : Fin r ↪ K) (β : Labels r a) :
    HostCompletionRepair.cellDensity (fun x => tupleImage x ∈
      (H.map (Equiv.sigmaEquivProd K W).toEmbedding).edges) (nativeCell P hh φ β) =
        P.addressHostDensity H hh (pushLabels φ β) := by
  unfold HostCompletionRepair.cellDensity LabelSystem.addressHostDensity
  congr 1
  · convert congrArg (fun n : ℕ => (n : ℝ)) (nativeCell_edge_card P hh H φ β) using 1
    congr 2
    ext x
    simp only [Finset.mem_filter]
  · exact congrArg (fun n : ℕ => (n : ℝ)) (nativeCell_card P hh φ β)

theorem nativeGood_iff (H : UHypergraph r (Σ _ : K, W)) (d : ℝ)
    (φ : Fin r ↪ K) (β : Labels r a) :
    AddressSamplingBridge.nativeGood P hh
      (H.map (Equiv.sigmaEquivProd K W).toEmbedding) d φ β ↔
        d / 2 ≤ P.addressHostDensity H hh (pushLabels φ β) := by
  rw [AddressSamplingBridge.nativeGood, nativeCell_density]

/-- The same density is the native relative density of the actual top
polyad used by the host embedding theorem. -/
theorem nativeCell_polyadDensity (H : UHypergraph r (Σ _ : K, W))
    (φ : Fin r ↪ K) (β : Labels r a) :
    HostCompletionRepair.cellDensity (fun x => tupleImage x ∈
      (H.map (Equiv.sigmaEquivProd K W).toEmbedding).edges) (nativeCell P hh φ β) =
      polyadDensity (tupleHost (clusterSet φ))
        (H.castArity (card_clusterSet φ).symm)
        (boundaryGraph (P.addressCells hh (pushLabels φ β)) (clusterSet φ)) := by
  rw [nativeCell_density, P.polyadDensity_top_address H hh (pushLabels φ β)
    (card_clusterSet φ) (by rw [card_clusterSet])]

end

end GeneralUniformTuran.AddressCellDensity
