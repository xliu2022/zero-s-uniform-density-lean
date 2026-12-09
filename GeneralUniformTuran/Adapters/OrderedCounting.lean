/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import UniformTuran.TupleKernel
public import UniformTuran.CoordinateDensity

/-!
# Exact ordered counting and the reverse complete-layer implication

This module supplies the direction not needed by the zero-density project's
original reduction: coordinatewise density implies the original single
auxiliary-hypergraph density. All counts concern actual finite hypergraphs.
Every unordered edge contributes exactly `r!` injective ordered tuples.
-/

public section

namespace GeneralUniformTuran

open UniformTuran

noncomputable section

variable {r j : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The exact unordered-to-injective-ordered edge-count conversion. -/
theorem card_injective_edge_tuples (H : UHypergraph r V) :
    (Finset.univ.filter (fun x : Fin r ↪ V => tupleImage x ∈ H.edges)).card =
      H.edges.card * r.factorial := by
  classical
  calc
    _ = (Finset.univ.filter
        (fun x : Fin r → V => Finset.univ.image x ∈ H.edges)).card := by
      apply Finset.card_bij (fun (x : Fin r ↪ V) _ => (x : Fin r → V))
      · intro x hx
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
          tupleImage, Finset.map_eq_image] using (Finset.mem_filter.mp hx).2
      · intro x _ y _ hxy
        exact Function.Embedding.ext (congrFun hxy)
      · intro x hx
        have hx' : Finset.univ.image x ∈ H.edges := (Finset.mem_filter.mp hx).2
        let e : Fin r ↪ V := ⟨x, injective_of_tuple_edge H hx'⟩
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simpa [e, tupleImage, Finset.map_eq_image] using hx'
    _ = H.edges.card * r.factorial := card_edge_tuples H

/-- Put the same unordered auxiliary graph on each face of the complete layer.
The arguments of each relation retain their coordinate labels. -/
def diagonalCoordinateFamily (G : UHypergraph j V) : CoordinateFamily r j V :=
  fun I => Finset.univ.filter
    (fun t => CoordinateDensity.localImage I t ∈ G.edges)

/-- A tuple passes the diagonal face tests exactly when its underlying set
is a clique of the auxiliary graph. -/
theorem mem_diagonal_coordinateTupleSet (G : UHypergraph j V) (x : Fin r ↪ V) :
    x ∈ coordinateTupleSet (diagonalCoordinateFamily (r := r) G) ↔
      tupleImage x ∈ cliqueSet r G := by
  classical
  simp only [mem_coordinateTupleSet, diagonalCoordinateFamily,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    apply mem_cliqueSet.mpr
    refine ⟨tupleImage_card x, ?_⟩
    intro s hs
    rw [tupleImage, Finset.powersetCard_map] at hs
    obtain ⟨I, hI, rfl⟩ := Finset.mem_map.mp hs
    let J : RSubset j r := ⟨I, (Finset.mem_powersetCard.mp hI).2⟩
    change I.map x ∈ G.edges
    simpa only [CoordinateDensity.localImage_restrict] using hx J
  · intro hx I
    have hI : I.val ∈ (Finset.univ : Finset (Fin r)).powersetCard j :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.property⟩
    have hm : I.val.map x ∈ (tupleImage x).powersetCard j := by
      rw [tupleImage, Finset.powersetCard_map]
      exact Finset.mem_map.mpr ⟨I.val, hI, rfl⟩
    simpa only [CoordinateDensity.localImage_restrict] using (mem_cliqueSet.mp hx).2 hm

theorem diagonal_coordinateTupleSet_card (G : UHypergraph j V) :
    (coordinateTupleSet (diagonalCoordinateFamily (r := r) G)).card =
      (cliqueSet r G).card * r.factorial := by
  classical
  let K : UHypergraph r V :=
    ⟨cliqueSet r G, fun _ he => (mem_cliqueSet.mp he).1⟩
  have hset : coordinateTupleSet (diagonalCoordinateFamily (r := r) G) =
      Finset.univ.filter (fun x : Fin r ↪ V => tupleImage x ∈ K.edges) := by
    ext x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      mem_diagonal_coordinateTupleSet G x
  rw [hset]
  exact card_injective_edge_tuples K

theorem diagonal_coordinateEdgeTupleSet_card (H : UHypergraph r V)
    (G : UHypergraph j V) :
    (coordinateEdgeTupleSet H (diagonalCoordinateFamily (r := r) G)).card =
      (H.edges ∩ cliqueSet r G).card * r.factorial := by
  classical
  let K : UHypergraph r V :=
    ⟨H.edges ∩ cliqueSet r G, fun _ he => H.uniform _ (Finset.mem_inter.mp he).1⟩
  have hset : coordinateEdgeTupleSet H (diagonalCoordinateFamily (r := r) G) =
      Finset.univ.filter (fun x : Fin r ↪ V => tupleImage x ∈ K.edges) := by
    ext x
    simp only [mem_coordinateEdgeTupleSet, mem_diagonal_coordinateTupleSet,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, K]
    exact and_comm
  rw [hset]
  exact card_injective_edge_tuples K

/-- Coordinate density implies the original single-auxiliary-graph density.
The original tolerance suffices because the factorial multiplicity is at least
one; no assumption on the sign of the density itself is needed. -/
theorem coordinateDense_to_uniformDense {d eta : ℝ} {H : UHypergraph r V}
    (heta : 0 ≤ eta) (hH : CoordinateDense j d eta H) :
    UniformDense j d eta H := by
  intro G
  have h := hH (diagonalCoordinateFamily (r := r) G)
  rw [diagonal_coordinateTupleSet_card, diagonal_coordinateEdgeTupleSet_card] at h
  simp only [Nat.cast_mul] at h
  have hfpos : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hfone : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hn : 0 ≤ (Fintype.card V : ℝ) ^ r := pow_nonneg (Nat.cast_nonneg _) _
  have herror : eta * (Fintype.card V : ℝ) ^ r ≤
      eta * (Fintype.card V : ℝ) ^ r * (r.factorial : ℝ) :=
    le_mul_of_one_le_right (mul_nonneg heta hn) hfone
  apply (mul_le_mul_iff_left₀ hfpos).mp
  nlinarith only [h, herror]

end

end GeneralUniformTuran
