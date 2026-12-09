/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.CloneHeadGeometry
public import GeneralUniformTuran.HeadIndependentLaw
public import GeneralUniformTuran.CloneMergeEvents

/-!
# Independence of whole candidate rows in the actual clone model

All choices of a clone at one original position are treated together. The
original common pattern separates the head shadows of different positions,
even when their candidates use different physical clones. Independence of
the entire candidate-edge vectors therefore gives independence of the entire
row-indicator vectors used by the inverse-splitting estimate.
-/

@[expose] public section

namespace GeneralUniformTuran.CloneRowIndependence

open UniformTuran UniformTuran.Probability
open HeadShadowGeometry PositionPartiteModel CloneHeadGeometry HeadIndependentLaw
open scoped Classical

noncomputable section

variable {r n N : ℕ} {W κ : Type*} [LinearOrder W]

/-- Pulling a whole allowed-edge vector back to its candidate descriptions
preserves mutual independence. No injectivity of the descriptions is needed. -/
theorem candidateVectors_independent (G : UHypergraph r (Fin n))
    (F : UHypergraph r (Fin N)) (H : Finset (ProperCoordinate r))
    (hup : UpwardClosed H) (hconsistent : HeadConsistent G H)
    (ν : FinLaw (Configuration r N)) (hν : HeadIndependentOn F H ν)
    (o : κ → EdgeAlphabet G) (p : W → Fin n) (d : κ → Fin r ↪o W)
    (f : W ↪o Fin N) (hF : ∀ k, liftedEdge (d k) f ∈ F.edges)
    (hp : ∀ k i, p (d k i) = orderedEdge G (o k) i)
    (E : Fin r → Finset κ) (v : Fin n)
    (hE : ∀ i k, k ∈ E i → v ∈ (o k).val ∧ vertexRank (o k).val v = i.val) :
    ν.Independent (fun i x => fun k : E i =>
      edgeValue F x (edgeLift F d f hF k.val)) := by
  have hind := hν r (fun i => liftedFamily F d f hF (E i)) (by
    intro i j hij
    exact shadows_disjoint G F H hup hconsistent o p d f hF hp (E i) (E j) v
      i.val j.val (fun h => hij (Fin.ext h)) (hE i) (hE j))
  exact hind.comp (fun i y => fun k : E i =>
    y ⟨edgeLift F d f hF k.val, Finset.mem_image.mpr ⟨k.val, k.property, rfl⟩⟩)

section CloneModel

variable {M : ℕ} {Colors : ℕ → Type*}

local instance : DecidableEq (ClonePlacementModel.Host n M) := LinearOrder.toDecidableEq

/-- The generic increasing lift is the actual placed edge followed by the
same ambient embedding. -/
theorem liftedEdge_eq_placedEdge (G : UHypergraph r (Fin n))
    (a : ClonePlacementModel.Assignment r n M) (e : EdgeAlphabet G)
    (f : ClonePlacementModel.Host n M ↪o Fin N) :
    liftedEdge (ClonePlacementModel.edgeEmbedding G a e) f =
      (ClonePlacementModel.edge G a e).map f.toEmbedding := by
  simp only [liftedEdge, ClonePlacementModel.edge, Finset.map_map]
  rfl

/-- Every actual clone placement retains the common pattern under a colored
embedding; hence it is an allowed edge of the ambient matching graph. -/
theorem placedEdge_mem_matchingGraph (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : CommonPattern G C base) (fallback : ∀ q, Colors q)
    (D : FaceColoring Colors (Fin N))
    (f : ColoredEmbedding (r - 1) (CloneStructures.coloring C (fun _ => M) fallback) D)
    (a : ClonePlacementModel.Assignment r n M) (e : EdgeAlphabet G) :
    liftedEdge (ClonePlacementModel.edgeEmbedding G a e) f.toOrderEmbedding ∈
      (matchingGraph D base).edges := by
  let d := ClonePlacementModel.edgeEmbedding G a e
  let E : RSubset r N := ⟨liftedEdge d f.toOrderEmbedding, liftedEdge_card _ _⟩
  apply (mem_matchingGraph D base E).mpr
  intro A
  have henum : E.val.orderEmbOfFin E.property = d.trans f.toOrderEmbedding := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro i
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  change D A.val.card (A.val.map (E.val.orderEmbOfFin E.property).toEmbedding) = _
  rw [henum]
  have hproper := (isProperFace_iff_nonempty_card_lt A.val).mp A.property
  have hq : 0 < A.val.card := hproper.1.card_pos
  have hqr : A.val.card ≤ r - 1 := Nat.le_sub_one_of_lt hproper.2
  have hcolor := f.map_color A.val.card hq hqr (A.val.map d.toEmbedding)
    (Finset.card_map _)
  have hmap : A.val.map (d.trans f.toOrderEmbedding).toEmbedding =
      (A.val.map d.toEmbedding).map f.toEmbedding := by
    rw [Finset.map_map]
    rfl
  rw [hmap, hcolor]
  exact (ClonePlacementModel.color_coordinateFace G a C fallback e A.val.card A.val).trans
    (hpattern A.val.card hq hproper.2 e A.val rfl)

/-- One candidate description for every clone and every original edge having
the selected vertex at this position. -/
def rowCandidates (G : UHypergraph r (Fin n)) (v : Fin n) (i : Fin r) :
    Finset (Fin M × EdgeAlphabet G) :=
  Finset.univ.filter (fun k => orderedEdge G k.2 i = v)

@[simp] theorem mem_rowCandidates (G : UHypergraph r (Fin n)) (v : Fin n)
    (i : Fin r) (k : Fin M × EdgeAlphabet G) :
    k ∈ rowCandidates G v i ↔ orderedEdge G k.2 i = v := by
  simp [rowCandidates]

/-- The complete clone-indexed row vectors are mutually independent whenever
their actual placed edges lie in the allowed graph. The geometry is proved
on the original graph, before any vertices have been cloned. -/
theorem rowIndicators_independent_on (G : UHypergraph r (Fin n))
    (a : ClonePlacementModel.Assignment r n M) (v : Fin n)
    (F : UHypergraph r (Fin N)) (H : Finset (ProperCoordinate r))
    (hup : UpwardClosed H) (hconsistent : HeadConsistent G H)
    (ν : FinLaw (Configuration r N)) (hν : HeadIndependentOn F H ν)
    (f : ClonePlacementModel.Host n M ↪o Fin N)
    (hF : ∀ t : Fin M, ∀ e : EdgeAlphabet G,
      liftedEdge (ClonePlacementModel.edgeEmbedding G
        (Function.update a v (fun _ => t)) e) f ∈ F.edges) :
    ν.Independent (fun i x => fun t =>
      ClonePlacementModel.rowIndicator G a v f.toEmbedding i t x) := by
  let d : Fin M × EdgeAlphabet G → Fin r ↪o ClonePlacementModel.Host n M :=
    fun k => ClonePlacementModel.edgeEmbedding G
      (Function.update a v (fun _ => k.1)) k.2
  let hF' : ∀ k, liftedEdge (d k) f ∈ F.edges := fun k => hF k.1 k.2
  let E : Fin r → Finset (Fin M × EdgeAlphabet G) := rowCandidates G v
  have hind := candidateVectors_independent G F H hup hconsistent ν hν Prod.snd
    CloneStructures.projection d f hF' (by intro k i; rfl) E v (by
      intro i k hk
      have hi := (mem_rowCandidates G v i k).mp hk
      constructor
      · rw [← hi]
        exact k.2.val.orderEmbOfFin_mem _ i
      · rw [← hi]
        exact vertexRank_orderedEdge G k.2 i)
  have hmem (i : Fin r) (t : Fin M) (e : EdgeAlphabet G)
      (he : orderedEdge G e i = v) : (t, e) ∈ E i :=
    (mem_rowCandidates G v i (t, e)).mpr he
  let Φ (i : Fin r) (y : E i → Bool) : Fin M → ℝ := fun t =>
    if ∀ e : EdgeAlphabet G, ∀ he : orderedEdge G e i = v,
        y ⟨(t, e), hmem i t e he⟩ = true then 1 else 0
  have hcomp := hind.comp Φ
  have hrow (i : Fin r) (t : Fin M) (x : Configuration r N) :
      (∀ e : EdgeAlphabet G, ∀ _he : orderedEdge G e i = v,
        edgeValue F x (edgeLift F d f hF' (t, e)) = true) ↔
      ClonePlacementModel.rowEvent G a v i t f.toEmbedding x := by
    have hbool (e : EdgeAlphabet G) :
        edgeValue F x (edgeLift F d f hF' (t, e)) = true ↔
        (ClonePlacementModel.edge G (Function.update a v (fun _ => t)) e).map
          f.toEmbedding ∈ x.toHypergraph.edges := by
      change x ⟨liftedEdge (d (t, e)) f, F.uniform _ (hF' (t, e))⟩ = true ↔ _
      rw [← Configuration.mem_toHypergraph]
      change liftedEdge (ClonePlacementModel.edgeEmbedding G
        (Function.update a v (fun _ => t)) e) f ∈ x.toHypergraph.edges ↔ _
      rw [liftedEdge_eq_placedEdge]
    constructor
    · intro h e he
      exact (hbool e).mp (h e he)
    · intro h e he
      exact (hbool e).mpr (h e he)
  have heq : (fun i x => Φ i (fun k : E i =>
      edgeValue F x (edgeLift F d f hF' k.val))) =
      (fun i x => fun t => ClonePlacementModel.rowIndicator G a v f.toEmbedding i t x) := by
    funext i x t
    change (if ∀ e : EdgeAlphabet G, ∀ _he : orderedEdge G e i = v,
      edgeValue F x (edgeLift F d f hF' (t, e)) = true then (1 : ℝ) else 0) = _
    simp only [hrow, ClonePlacementModel.rowIndicator]
  rw [heq] at hcomp
  exact hcomp

/-- The natural head-independent-on-pattern law condition gives exactly the
whole-row independence required by the genuine clone merging step. -/
theorem rowIndicators_independent (G : UHypergraph r (Fin n))
    (a : ClonePlacementModel.Assignment r n M) (v : Fin n)
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : CommonPattern G C base) (fallback : ∀ q, Colors q)
    (D : FaceColoring Colors (Fin N))
    (f : ColoredEmbedding (r - 1) (CloneStructures.coloring C (fun _ => M) fallback) D)
    (H : Finset (ProperCoordinate r)) (hup : UpwardClosed H)
    (hunique : ∀ A ∈ H, ∀ B, coordinateLabel base A = coordinateLabel base B → A = B)
    (ν : FinLaw (Configuration r N)) (hν : HeadIndependent D base H ν) :
    ν.Independent (fun i x => fun t =>
      ClonePlacementModel.rowIndicator G a v f.toEmbedding i t x) :=
  rowIndicators_independent_on G a v (matchingGraph D base) H hup
    (headConsistent_of_colored_pattern G H C base hpattern hunique) ν hν
    f.toOrderEmbedding (fun t e => placedEdge_mem_matchingGraph G C base hpattern
      fallback D f (Function.update a v (fun _ => t)) e)

/-- In particular, independently sampled actual head-face variables and
arbitrary local edge rules produce independent complete clone rows. -/
theorem rowIndicators_independent_generated (G : UHypergraph r (Fin n))
    (a : ClonePlacementModel.Assignment r n M) (v : Fin n)
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : CommonPattern G C base) (fallback : ∀ q, Colors q)
    (D : FaceColoring Colors (Fin N))
    (f : ColoredEmbedding (r - 1) (CloneStructures.coloring C (fun _ => M) fallback) D)
    (H : Finset (ProperCoordinate r)) (hup : UpwardClosed H)
    (hunique : ∀ A ∈ H, ∀ B, coordinateLabel base A = coordinateLabel base B → A = B)
    {Cell : ActualFace r N → Type*} [∀ s, Fintype (Cell s)]
    (μ : (s : ActualFace r N) → FinLaw (Cell s))
    (rule : HeadShadowGenerator.LocalRule (matchingGraph D base) H Cell) :
    (generatedLaw (matchingGraph D base) H μ rule).Independent
      (fun i x => fun t => ClonePlacementModel.rowIndicator G a v f.toEmbedding i t x) :=
  rowIndicators_independent G a v C base hpattern fallback D f H hup hunique
    (generatedLaw (matchingGraph D base) H μ rule)
    (generatedLaw_headIndependentOn (matchingGraph D base) H μ rule)

end CloneModel

end

end GeneralUniformTuran.CloneRowIndependence
