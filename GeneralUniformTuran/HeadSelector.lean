/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ClonePlacementSelector
public import GeneralUniformTuran.CloneErrorBudget
public import GeneralUniformTuran.HeadIndependentRestriction
public import GeneralUniformTuran.CloneRowIndependence
public import GeneralUniformTuran.CloneMergeStep
public import GeneralUniformTuran.CloneMergeInduction

/-!
# A finite selector for head-independent laws

The completely split selector fixes a positive starting bound. We then choose
the clone count and the canonization error, and only then the finite host.
Every law with the required edge marginals and head independence has one
canonized clone copy. Actual head geometry makes its whole candidate rows
independent, so the one-vertex estimate can be iterated over all original
vertices. The final constant placement is a fixed colored copy of the original
graph, with a probability bounded below independently of the law.
-/

@[expose] public section

namespace GeneralUniformTuran.HeadSelector

open UniformTuran UniformTuran.Probability Selector
open ClonePlacementModel ClonePlacementSelector HeadIndependentLaw
open HeadShadowGeometry CloneHeadGeometry PositionPartiteModel
open scoped Classical

noncomputable section

variable {r n M N : ℕ} {Colors : ℕ → Type*}

local instance : DecidableEq (Host n M) := LinearOrder.toDecidableEq

/-- A fully merged placement is the ordinary copy given by its chosen clones. -/
theorem prob_constant_placement (G : UHypergraph r (Fin n))
    (ν : FinLaw (Configuration r N)) (f : Host n M ↪ Fin N)
    (x : Fin n → Fin M) :
    ν.prob (event G (fun v _ => x v) f) =
      ν.prob (copyEvent G ((CloneStructures.placement x).toEmbedding.trans f)) := by
  apply ν.prob_congr
  intro y
  rw [event_iff_copyEvent, graph_constant]
  exact copyEvent_map G (CloneStructures.placement x).toEmbedding f y

/-- The host and a positive probability bound precede the arbitrary law.
The chosen embedding is fixed before a configuration is sampled. -/
theorem exists_copy_bound (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (fallback : ∀ q, Colors q) (hpattern : CommonPattern G C base)
    (H : Finset (ProperCoordinate r)) (hup : UpwardClosed H)
    (hunique : ∀ A ∈ H, ∀ B, coordinateLabel base A = coordinateLabel base B → A = B)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ T : FiniteColoredStructure Colors, ∃ η : ℝ, 0 < η ∧
      ∀ ν : FinLaw (Configuration r T.size), EdgeMarginals ν ρ →
        HeadIndependent T.color base H ν →
          ∃ f : ColoredEmbedding (r - 1) C T.color,
            η ≤ ν.prob (copyEvent G f.toEmbedding) := by
  obtain ⟨δ, hδ, hδ₁, hinitial⟩ :=
    exists_initial_bound G C base fallback hpattern ρ hρ hρ₁
  obtain ⟨M, hM, ε, hε, hbudget⟩ := CloneErrorBudget.exists_parameters n r hδ
  have hrM : r ≤ M := (le_max_left r 2).trans hM
  have htwo : 2 ≤ M := (le_max_right r 2).trans hM
  obtain ⟨T, hT⟩ := hinitial M hrM ε hε
  refine ⟨T, δ / 2, by positivity, ?_⟩
  intro ν hν hhead
  obtain ⟨f, _, hcanon, hsplit⟩ := hT ν hν
  let J := hostStructure C fallback M
  let j := canonicalEmbedding (r - 1) C fallback M
  let μ := ν.restrict f.toEmbedding
  have hμhead : HeadIndependent J.color base H μ := hhead.restrict f
  let loss : ℝ := (r : ℝ) ^ 2 / M + Real.sqrt (1 / (M : ℝ) + 4 * r * ε) + ε
  have hloss : 0 ≤ loss := by
    dsimp [loss]
    positivity
  have hA : δ - ε ≤ 1 := by linarith
  have hcard : Fintype.card (Host n M) ≤ J.size := le_rfl
  have hinit : ∀ (s : Fin n → (Fin r ↪ Fin M)) (x : Fin n → Fin M),
      δ - ε ≤ μ.prob (event G (partialAssignment Finset.univ s x) j.toEmbedding) := by
    intro s x
    rw [partialAssignment_univ]
    have heq := μ.prob_congr (fun y => event_iff_copyEvent G (fun v i => s v i) j.toEmbedding y)
    rw [heq]
    exact hsplit s
  have hstep : ∀ (a : Assignment r n M) (v : Fin n) (p : ℝ), p ≤ 1 →
      (∀ z : Fin r → Fin M, Function.Injective z →
        p ≤ μ.prob (event G (Function.update a v z) j.toEmbedding)) →
      ∀ t : Fin M, p - loss ≤
        μ.prob (event G (Function.update a v (fun _ => t)) j.toEmbedding) := by
    intro a v p hp hlower t
    have hind := CloneRowIndependence.rowIndicators_independent G a v C base hpattern
      fallback J.color j H hup hunique μ hμhead
    have hmerge := merge_lower_of_copyHomogeneous G a v μ C fallback j
      hε.le hp htwo hcanon hcard hind hlower t
    dsimp [loss]
    linarith
  let s : Fin n → (Fin r ↪ Fin M) := fun _ => Fin.castLEEmb hrM
  let x : Fin n → Fin M := fun _ => ⟨0, by omega⟩
  have hmerged := finite_merges_lower G μ j.toEmbedding hA hloss hinit hstep s x
  rw [prob_constant_placement] at hmerged
  let c := (CloneStructures.placementColoredEmbedding (r - 1) C fallback x).trans j
  have hpositive : δ / 2 ≤ μ.prob (copyEvent G c.toEmbedding) := by
    change δ / 2 ≤ μ.prob
      (copyEvent G ((CloneStructures.placement x).toEmbedding.trans j.toEmbedding))
    exact hbudget.le.trans hmerged
  refine ⟨c.trans f, ?_⟩
  simpa only [μ, prob_copyEvent_restrict, ColoredEmbedding.trans_toEmbedding] using hpositive

/-- Independent actual head-face variables and positive allowed-edge
marginals give the selector without assuming any edge-vector independence.
The probability law is the actual pushforward of the heterogeneous product. -/
theorem exists_product_copy_bound (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (fallback : ∀ q, Colors q) (hpattern : CommonPattern G C base)
    (H : Finset (ProperCoordinate r)) (hup : UpwardClosed H)
    (hunique : ∀ A ∈ H, ∀ B, coordinateLabel base A = coordinateLabel base B → A = B)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ T : FiniteColoredStructure Colors, ∃ η : ℝ, 0 < η ∧
      ∀ (Cell : ActualFace r T.size → Type*) [∀ s, Fintype (Cell s)]
        (μ : (s : ActualFace r T.size) → FinLaw (Cell s))
        (rule : HeadShadowGenerator.LocalRule (matchingGraph T.color base) H Cell),
        (∀ e : EdgeAlphabet (matchingGraph T.color base),
          ρ ≤ (FinLaw.pi μ).prob (fun x =>
            HeadShadowGenerator.configuration (matchingGraph T.color base) H rule x e = true)) →
        ∃ f : ColoredEmbedding (r - 1) C T.color,
          η ≤ (generatedLaw (matchingGraph T.color base) H μ rule).prob
            (copyEvent G f.toEmbedding) := by
  obtain ⟨T, η, hη, hT⟩ := exists_copy_bound G C base fallback hpattern H hup hunique ρ hρ hρ₁
  refine ⟨T, η, hη, ?_⟩
  intro Cell _ μ rule hallowed
  exact hT (generatedLaw (matchingGraph T.color base) H μ rule)
    (generatedLaw_edgeMarginals (matchingGraph T.color base) H μ rule ρ hρ₁ hallowed)
    (generatedLaw_headIndependent T.color base H μ rule)

end

end GeneralUniformTuran.HeadSelector
