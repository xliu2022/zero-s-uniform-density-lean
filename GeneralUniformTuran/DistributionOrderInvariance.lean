/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.FinitePermutationRepair
public import GeneralUniformTuran.FiniteSwapSelector

/-!
# Distribution properties under changes of the global vertex order

Relabel the face colors and the required hypergraph by the same permutation.
If the permutation preserves the order inside each edge, the distribution
property survives. The finite order-repair theorem reduces this assertion to
the proved geometric adjacent-swap theorem.
-/

@[expose] public section

namespace GeneralUniformTuran.Selector

open UniformTuran

universe u

variable {Colors : ℕ → Type u} {r n Q : ℕ}

/-- Applying two vertex relabelings composes their actual pullbacks on every face. -/
theorem pullback_permutation_trans (C : FaceColoring Colors (Fin n))
    (τ σ : Equiv.Perm (Fin n)) :
    pullbackColoring (pullbackColoring C τ.symm.toEmbedding) σ.symm.toEmbedding =
      pullbackColoring C (τ.trans σ).symm.toEmbedding := by
  funext q e
  simp only [pullbackColoring_apply, Finset.map_map]
  rfl

/-- A change of global order that preserves every edge's internal order retains
the positive bound for every law, with the colors relabeled by the same map. -/
theorem HasUniformCopyBound.permutation
    {C : FaceColoring Colors (Fin n)} {G : UHypergraph r (Fin n)} {ρ : ℝ}
    (hG : HasUniformCopyBound Q C G ρ) (c : Equiv.Perm (Fin n))
    (hc : FinitePermutationRepair.EdgewiseIncreasing G c) :
    HasUniformCopyBound Q (pullbackColoring C c.symm.toEmbedding)
      (G.map c.toEmbedding) ρ := by
  apply FinitePermutationRepair.permutation_induction G c hc
    (fun τ => HasUniformCopyBound Q (pullbackColoring C τ.symm.toEmbedding)
      (G.map τ.toEmbedding) ρ)
  · have hC : pullbackColoring C (Equiv.refl (Fin n)).symm.toEmbedding = C := by
      funext q e
      simp [pullbackColoring]
    have hE : G.map (Equiv.refl (Fin n)).toEmbedding = G := by
      apply UHypergraph.ext_edges
      simp [UHypergraph.map]
    simpa only [hC, hE] using hG
  · intro τ v w hsucc havoid hτ
    have hnext := hτ.adjacent_swap_fin v w hsucc havoid
    rw [pullback_permutation_trans, UHypergraph.map_map] at hnext
    exact hnext

/-- The distribution property depends on the orders inside edges, not on the
chosen global order extending them. Face colors undergo the same relabeling. -/
theorem DistributionProperty.permutation
    {C : FaceColoring Colors (Fin n)} {G : UHypergraph r (Fin n)}
    (hG : DistributionProperty Q C G) (c : Equiv.Perm (Fin n))
    (hc : FinitePermutationRepair.EdgewiseIncreasing G c) :
    DistributionProperty Q (pullbackColoring C c.symm.toEmbedding)
      (G.map c.toEmbedding) := by
  intro ρ hρ hρ₁
  exact (hG ρ hρ hρ₁).permutation c hc

variable {V W : Type*} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
variable [DecidableEq V] [DecidableEq W]

/-- The same order-invariance statement on arbitrary finite ordered carriers. -/
theorem HasUniformCopyBound.edgewise_relabel
    {C : FaceColoring Colors V} {G : UHypergraph r V} {ρ : ℝ}
    (hG : HasUniformCopyBound Q C G ρ) (e : V ≃ W)
    (he : ∀ a ∈ G.edges, StrictMonoOn e (a : Set V)) :
    HasUniformCopyBound Q (pullbackColoring C e.symm.toEmbedding)
      (G.map e.toEmbedding) ρ := by
  let a : Fin (Fintype.card V) ≃o V := Fintype.orderIsoFinOfCardEq V rfl
  let b : Fin (Fintype.card V) ≃o W :=
    Fintype.orderIsoFinOfCardEq W (Fintype.card_congr e).symm
  let c : Equiv.Perm (Fin (Fintype.card V)) := (a.toEquiv.trans e).trans b.symm.toEquiv
  have hc : FinitePermutationRepair.EdgewiseIncreasing (G.map a.symm.toEmbedding) c := by
    intro d hd x hx y hy hxy
    obtain ⟨d', hd', rfl⟩ := UHypergraph.mem_map.mp hd
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    have hxy' : x' < y' := a.symm.lt_iff_lt.mp hxy
    have h := b.symm.strictMono (he d' hd' hx' hy' hxy')
    simpa [c] using h
  have hresult := ((hG.relabel a.symm).permutation c hc).relabel b
  have hforward : a.symm.toEmbedding.trans (c.toEmbedding.trans b.toEmbedding) =
      e.toEmbedding := by
    ext v
    change b (c (a.symm v)) = e v
    simp [c]
  have hbackward : (b.symm.toEmbedding.trans c.symm.toEmbedding).trans a.toEmbedding =
      e.symm.toEmbedding := by
    ext v
    change a (c.symm (b.symm v)) = e.symm v
    simp [c]
  have hcolor :
      pullbackColoring (pullbackColoring (pullbackColoring C a.toEmbedding)
        c.symm.toEmbedding) b.symm.toEmbedding = pullbackColoring C e.symm.toEmbedding := by
    funext q s
    simp only [pullbackColoring_apply, Finset.map_map]
    rw [hbackward]
  have hgraph : ((G.map a.symm.toEmbedding).map c.toEmbedding).map b.toEmbedding =
      G.map e.toEmbedding := by
    rw [UHypergraph.map_map, UHypergraph.map_map]
    rw [hforward]
  simpa only [OrderIso.symm_symm, hcolor, hgraph] using hresult

/-- Colors and edges may be relabeled by any finite equivalence that preserves
the internal order of every edge. No global monotonicity is required. -/
theorem DistributionProperty.edgewise_relabel
    {C : FaceColoring Colors V} {G : UHypergraph r V}
    (hG : DistributionProperty Q C G) (e : V ≃ W)
    (he : ∀ a ∈ G.edges, StrictMonoOn e (a : Set V)) :
    DistributionProperty Q (pullbackColoring C e.symm.toEmbedding)
      (G.map e.toEmbedding) := by
  intro ρ hρ hρ₁
  exact (hG ρ hρ hρ₁).edgewise_relabel e he

end GeneralUniformTuran.Selector
