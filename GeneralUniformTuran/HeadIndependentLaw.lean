/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.HeadShadowGenerator
public import GeneralUniformTuran.PositionPartiteModel
public import GeneralUniformTuran.SelectorModel

/-!
# Finite laws independent on disjoint head shadows

The condition is mutual independence of the entire indicator vectors of
finite edge families whose actual head-coordinate sets are disjoint. The
allowed edge graph can be the graph of all edges with one prescribed colored
pattern. Independent actual face variables and arbitrary local head rules
produce such a law; all other edges are filled deterministically.
-/

@[expose] public section

namespace GeneralUniformTuran.HeadIndependentLaw

open UniformTuran UniformTuran.Probability HeadShadowGeometry
open PositionPartiteModel HeadShadowGenerator
open scoped Classical

noncomputable section

variable {r n : ℕ} {Colors : ℕ → Type*}

/-- An actual typed edge has the prescribed color at every proper coordinate. -/
def Matches (C : FaceColoring Colors (Fin n))
    (base : ∀ q, Finset (Fin r) → Colors q) (e : RSubset r n) : Prop :=
  ∀ A : ProperCoordinate r, C A.val.card
    (A.val.map (e.val.orderEmbOfFin e.property).toEmbedding) = base A.val.card A.val

/-- The graph consists of precisely the actual edges with the prescribed pattern. -/
def matchingGraph (C : FaceColoring Colors (Fin n))
    (base : ∀ q, Finset (Fin r) → Colors q) : UHypergraph r (Fin n) :=
  UHypergraph.fromPattern (Finset.univ.filter (Matches C base))

@[simp] theorem mem_matchingGraph (C : FaceColoring Colors (Fin n))
    (base : ∀ q, Finset (Fin r) → Colors q) (e : RSubset r n) :
    e.val ∈ (matchingGraph C base).edges ↔ Matches C base e := by
  rw [← UHypergraph.mem_toPattern]
  simp only [matchingGraph, UHypergraph.toPattern_fromPattern, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The graph of matching edges has the actual common pattern. -/
theorem commonPattern_matchingGraph (C : FaceColoring Colors (Fin n))
    (base : ∀ q, Finset (Fin r) → Colors q) :
    CommonPattern (matchingGraph C base) C base := by
  intro q hq hqr e I hI
  subst q
  let A : ProperCoordinate r := ⟨I, (isProperFace_iff_nonempty_card_lt I).mpr
    ⟨Finset.card_pos.mp hq, hqr⟩⟩
  have h := (mem_matchingGraph C base
    ⟨e.val, (matchingGraph C base).uniform e.val e.property⟩).mp e.property A
  change C I.card (I.map (orderedEdge (matchingGraph C base) e).toEmbedding) =
    base I.card I at h
  exact h

/-- Read the actual indicator of an edge of the allowed graph. -/
def edgeValue (F : UHypergraph r (Fin n)) (x : Configuration r n)
    (e : EdgeAlphabet F) : Bool :=
  x ⟨e.val, F.uniform e.val e.property⟩

/-- Mutual independence of whole allowed-edge vectors on disjoint mixed-rank
head shadows. This is a property of the actual finite configuration law. -/
def HeadIndependentOn (F : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) (ν : FinLaw (Configuration r n)) : Prop :=
  ∀ k : ℕ, ∀ E : Fin k → Finset (EdgeAlphabet F),
    (∀ i j, i ≠ j → Disjoint (shadow F H (E i)) (shadow F H (E j))) →
      ν.Independent (fun i x => fun e : E i => edgeValue F x e.val)

/-- The usual head-independent-on-pattern formulation. -/
def HeadIndependent (C : FaceColoring Colors (Fin n))
    (base : ∀ q, Finset (Fin r) → Colors q) (H : Finset (ProperCoordinate r))
    (ν : FinLaw (Configuration r n)) : Prop :=
  HeadIndependentOn (matchingGraph C base) H ν

/-- Generate the allowed edge indicators from actual head-face variables.
Other edges are deterministically present. -/
def generatedConfiguration (F : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) {Cell : ActualFace r n → Type*}
    (rule : LocalRule F H Cell) (x : (s : ActualFace r n) → Cell s) : Configuration r n :=
  fun e => if he : e.val ∈ F.edges then
    configuration F H rule x ⟨e.val, he⟩ else true

@[simp] theorem edgeValue_generatedConfiguration (F : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) {Cell : ActualFace r n → Type*}
    (rule : LocalRule F H Cell) (x : (s : ActualFace r n) → Cell s)
    (e : EdgeAlphabet F) :
    edgeValue F (generatedConfiguration F H rule x) e = configuration F H rule x e := by
  simp [edgeValue, generatedConfiguration, e.property]

/-- The actual pushforward of the heterogeneous product law. -/
def generatedLaw (F : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) {Cell : ActualFace r n → Type*}
    [∀ s, Fintype (Cell s)] (μ : (s : ActualFace r n) → FinLaw (Cell s))
    (rule : LocalRule F H Cell) : FinLaw (Configuration r n) :=
  (FinLaw.pi μ).map (generatedConfiguration F H rule)

/-- Independent actual face variables satisfy the head-law condition for
arbitrary local head rules. No edge-vector independence is assumed. -/
theorem generatedLaw_headIndependentOn (F : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) {Cell : ActualFace r n → Type*}
    [∀ s, Fintype (Cell s)] (μ : (s : ActualFace r n) → FinLaw (Cell s))
    (rule : LocalRule F H Cell) : HeadIndependentOn F H (generatedLaw F H μ rule) := by
  intro k E hE test
  have hind := independent_edge_families F H μ rule E hE
  unfold generatedLaw
  simp only [FinLaw.expect_map, edgeValue_generatedConfiguration]
  exact hind test

/-- The actual head-product construction satisfies the natural law condition
on all edges with the prescribed typed pattern. -/
theorem generatedLaw_headIndependent (C : FaceColoring Colors (Fin n))
    (base : ∀ q, Finset (Fin r) → Colors q) (H : Finset (ProperCoordinate r))
    {Cell : ActualFace r n → Type*} [∀ s, Fintype (Cell s)]
    (μ : (s : ActualFace r n) → FinLaw (Cell s))
    (rule : LocalRule (matchingGraph C base) H Cell) :
    HeadIndependent C base H (generatedLaw (matchingGraph C base) H μ rule) :=
  generatedLaw_headIndependentOn (matchingGraph C base) H μ rule

/-- Lower bounds for the actual local-rule events give the required marginal
bound on every possible edge. Edges outside the allowed graph are present
deterministically, so only the elementary upper bound on `ρ` is needed there. -/
theorem generatedLaw_edgeMarginals (F : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) {Cell : ActualFace r n → Type*}
    [∀ s, Fintype (Cell s)] (μ : (s : ActualFace r n) → FinLaw (Cell s))
    (rule : LocalRule F H Cell) (ρ : ℝ) (hρ₁ : ρ ≤ 1)
    (hallowed : ∀ e : EdgeAlphabet F,
      ρ ≤ (FinLaw.pi μ).prob (fun x => configuration F H rule x e = true)) :
    Selector.EdgeMarginals (generatedLaw F H μ rule) ρ := by
  intro e
  unfold generatedLaw
  rw [FinLaw.prob_eq_expect, FinLaw.expect_map]
  by_cases he : e.val ∈ F.edges
  · have h := hallowed ⟨e.val, he⟩
    rw [FinLaw.prob_eq_expect] at h
    simpa only [generatedConfiguration, dite_eq_left he] using h
  · simpa only [generatedConfiguration, dite_eq_right he, ite_true, FinLaw.expect_const]
      using hρ₁

end

end GeneralUniformTuran.HeadIndependentLaw
