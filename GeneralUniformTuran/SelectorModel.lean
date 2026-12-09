/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ColoredStructures
public import UniformTuran.Probability.FiniteModels
public import UniformTuran.Probability.Concentration

/-!
# Distribution properties of ordered colored hypergraphs

The host and a positive probability bound are chosen before the random
hypergraph law. A colored copy is then chosen from the law, before sampling.
Restriction means the actual pushforward under restriction of configurations.
-/

@[expose] public section

namespace GeneralUniformTuran.Selector

open UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

universe u v w

variable {Colors : ℕ → Type u} {V : Type v} {W : Type w} {r n m : ℕ}

/-- All edges of the specified copy occur in the sampled hypergraph. -/
def copyEvent [DecidableEq V] (L : UHypergraph r V) (f : V ↪ Fin n)
    (x : Configuration r n) : Prop :=
  ∀ e ∈ L.edges, e.map f ∈ x.toHypergraph.edges

/-- Every individual possible edge has the prescribed marginal lower bound. -/
def EdgeMarginals (ν : FinLaw (Configuration r n)) (ρ : ℝ) : Prop :=
  ∀ e : RSubset r n, ρ ≤ ν.prob (fun x => x e = true)

/-- One host and one positive bound work for all laws with these marginals. -/
def HasUniformCopyBound [LinearOrder V] [DecidableEq V] (Q : ℕ) (C : FaceColoring Colors V)
    (L : UHypergraph r V) (ρ : ℝ) : Prop :=
  ∃ B : FiniteColoredStructure Colors, ∃ δ : ℝ, 0 < δ ∧
    ∀ ν : FinLaw (Configuration r B.size), EdgeMarginals ν ρ →
      ∃ f : ColoredEmbedding Q C B.color,
        δ ≤ ν.prob (copyEvent L f.toEmbedding)

/-- Positive edge marginals force a fixed colored copy with uniformly positive
probability, without any independence assumption. -/
def DistributionProperty [LinearOrder V] [DecidableEq V] (Q : ℕ) (C : FaceColoring Colors V)
    (L : UHypergraph r V) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → HasUniformCopyBound Q C L ρ

theorem copyEvent_map [DecidableEq V] [DecidableEq W] (L : UHypergraph r V)
    (f : V ↪ W) (g : W ↪ Fin n) (x : Configuration r n) :
    copyEvent (L.map f) g x ↔ copyEvent L (f.trans g) x := by
  constructor
  · intro h e he
    simpa only [Finset.map_map] using h (e.map f) (UHypergraph.mem_map.mpr ⟨e, he, rfl⟩)
  · intro h e he
    obtain ⟨d, hd, rfl⟩ := UHypergraph.mem_map.mp he
    simpa only [Finset.map_map] using h d hd

theorem mem_toHypergraph_restrict (f : Fin n ↪ Fin m) (x : Configuration r m)
    (e : Finset (Fin n)) (he : e.card = r) :
    e ∈ (Configuration.restrict f x).toHypergraph.edges ↔
      e.map f ∈ x.toHypergraph.edges := by
  exact (Configuration.mem_toHypergraph (Configuration.restrict f x) ⟨e, he⟩).trans
    (Configuration.mem_toHypergraph x (RSubset.map f ⟨e, he⟩)).symm

theorem copyEvent_restrict [DecidableEq V] (L : UHypergraph r V)
    (f : V ↪ Fin n) (g : Fin n ↪ Fin m) (x : Configuration r m) :
    copyEvent L f (Configuration.restrict g x) ↔ copyEvent L (f.trans g) x := by
  constructor <;> intro h e he
  · simpa only [Finset.map_map] using
      (mem_toHypergraph_restrict g x (e.map f) (by simpa using L.uniform e he)).mp (h e he)
  · apply (mem_toHypergraph_restrict g x (e.map f) (by simpa using L.uniform e he)).mpr
    simpa only [Finset.map_map] using h e he

theorem prob_restrict (ν : FinLaw (Configuration r m)) (g : Fin n ↪ Fin m)
    (P : Configuration r n → Prop) :
    (ν.restrict g).prob P = ν.prob (fun x => P (Configuration.restrict g x)) := by
  rw [FinLaw.prob_eq_expect, FinLaw.prob_eq_expect, FinLaw.expect_restrict]

theorem prob_copyEvent_restrict [DecidableEq V] (ν : FinLaw (Configuration r m))
    (L : UHypergraph r V) (f : V ↪ Fin n) (g : Fin n ↪ Fin m) :
    (ν.restrict g).prob (copyEvent L f) = ν.prob (copyEvent L (f.trans g)) := by
  rw [prob_restrict]
  exact ν.prob_congr (copyEvent_restrict L f g)

theorem EdgeMarginals.restrict {ν : FinLaw (Configuration r m)} {ρ : ℝ}
    (hν : EdgeMarginals ν ρ) (g : Fin n ↪ Fin m) : EdgeMarginals (ν.restrict g) ρ := by
  intro e
  rw [prob_restrict]
  exact hν (RSubset.map g e)

/-- Edge deletion and passage to a colored substructure preserve every bound. -/
theorem HasUniformCopyBound.of_embedding [LinearOrder V] [LinearOrder W]
    [DecidableEq V] [DecidableEq W]
    {Q : ℕ} {C : FaceColoring Colors V} {D : FaceColoring Colors W}
    {L : UHypergraph r V} {M : UHypergraph r W} {ρ : ℝ}
    (hM : HasUniformCopyBound Q D M ρ) (f : ColoredEmbedding Q C D)
    (hLM : ∀ e ∈ L.edges, e.map f.toEmbedding ∈ M.edges) :
    HasUniformCopyBound Q C L ρ := by
  obtain ⟨B, δ, hδ, hB⟩ := hM
  refine ⟨B, δ, hδ, ?_⟩
  intro ν hν
  obtain ⟨g, hg⟩ := hB ν hν
  refine ⟨f.trans g, hg.trans (ν.prob_mono ?_)⟩
  intro x hx e he
  simpa only [ColoredEmbedding.trans_toEmbedding, Finset.map_map] using
    hx (e.map f.toEmbedding) (hLM e he)

theorem DistributionProperty.of_embedding [LinearOrder V] [LinearOrder W]
    [DecidableEq V] [DecidableEq W]
    {Q : ℕ} {C : FaceColoring Colors V} {D : FaceColoring Colors W}
    {L : UHypergraph r V} {M : UHypergraph r W}
    (hM : DistributionProperty Q D M) (f : ColoredEmbedding Q C D)
    (hLM : ∀ e ∈ L.edges, e.map f.toEmbedding ∈ M.edges) :
    DistributionProperty Q C L := by
  intro ρ hρ hρ₁
  exact (hM ρ hρ hρ₁).of_embedding f hLM

/-- Increasing relabeling of both the colors and the required edges preserves
the same uniform copy bound. -/
theorem HasUniformCopyBound.relabel [LinearOrder V] [LinearOrder W]
    [DecidableEq V] [DecidableEq W]
    {Q : ℕ} {C : FaceColoring Colors V} {L : UHypergraph r V} {ρ : ℝ}
    (hL : HasUniformCopyBound Q C L ρ) (e : V ≃o W) :
    HasUniformCopyBound Q (pullbackColoring C e.symm.toEmbedding)
      (L.map e.toEmbedding) ρ := by
  let f : ColoredEmbedding Q (pullbackColoring C e.symm.toEmbedding) C :=
    ⟨e.symm.toOrderEmbedding, preserves_pullback Q C e.symm.toEmbedding⟩
  apply hL.of_embedding f
  intro a ha
  obtain ⟨b, hb, rfl⟩ := UHypergraph.mem_map.mp ha
  have hinv : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl V := by
    ext v
    exact e.symm_apply_apply v
  change (b.map e.toEmbedding).map e.symm.toEmbedding ∈ L.edges
  simpa only [Finset.map_map, hinv, Finset.map_refl] using hb

theorem DistributionProperty.relabel [LinearOrder V] [LinearOrder W]
    [DecidableEq V] [DecidableEq W]
    {Q : ℕ} {C : FaceColoring Colors V} {L : UHypergraph r V}
    (hL : DistributionProperty Q C L) (e : V ≃o W) :
    DistributionProperty Q (pullbackColoring C e.symm.toEmbedding)
      (L.map e.toEmbedding) := by
  intro ρ hρ hρ₁
  exact (hL ρ hρ hρ₁).relabel e

end

end GeneralUniformTuran.Selector
