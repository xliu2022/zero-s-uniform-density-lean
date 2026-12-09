/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.HeadShadowGeometry
public import GeneralUniformTuran.PositionPartiteModel

/-!
# Head shadows of whole candidate rows in a clone construction

Candidates in different rows need not use the same physical clone. Their
faces are first pulled back through the common ambient embedding and then
projected to the original vertices. Equality of an ambient head face gives
equality of the original head faces. Upward closure and head consistency in
the original graph then rule out different positions at the original vertex.
-/

@[expose] public section

namespace GeneralUniformTuran.CloneHeadGeometry

open UniformTuran HeadShadowGeometry PositionPartiteModel
open scoped Classical

noncomputable section

variable {r n N : ℕ} {W κ : Type*} [LinearOrder W]

/-- One actual candidate edge after the common increasing ambient embedding. -/
def liftedEdge (d : Fin r ↪o W) (f : W ↪o Fin N) : Finset (Fin N) :=
  Finset.univ.map (d.trans f).toEmbedding

@[simp] theorem liftedEdge_card (d : Fin r ↪o W) (f : W ↪o Fin N) :
    (liftedEdge d f).card = r := by
  simp [liftedEdge]

/-- View the actual candidate edge in any ambient graph containing it. -/
def edgeLift (F : UHypergraph r (Fin N)) (d : κ → Fin r ↪o W)
    (f : W ↪o Fin N) (hF : ∀ k, liftedEdge (d k) f ∈ F.edges) (k : κ) :
    EdgeAlphabet F :=
  ⟨liftedEdge (d k) f, hF k⟩

@[simp] theorem orderedEdge_edgeLift (F : UHypergraph r (Fin N))
    (d : κ → Fin r ↪o W) (f : W ↪o Fin N)
    (hF : ∀ k, liftedEdge (d k) f ∈ F.edges) (k : κ) :
    orderedEdge F (edgeLift F d f hF k) = (d k).trans f := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

@[simp] theorem orderedFace_edgeLift (F : UHypergraph r (Fin N))
    (d : κ → Fin r ↪o W) (f : W ↪o Fin N)
    (hF : ∀ k, liftedEdge (d k) f ∈ F.edges) (k : κ) (A : ProperCoordinate r) :
    (orderedFace F (edgeLift F d f hF k) A).val =
      (A.val.map (d k).toEmbedding).map f.toEmbedding := by
  change A.val.map (orderedEdge F (edgeLift F d f hF k)).toEmbedding = _
  rw [orderedEdge_edgeLift, Finset.map_map]
  rfl

/-- A commuting projection recovers the actual original coordinate face. -/
theorem coordinateFace_projection (G : UHypergraph r (Fin n))
    (o : EdgeAlphabet G) (p : W → Fin n) (d : Fin r ↪o W)
    (hp : ∀ i, p (d i) = orderedEdge G o i) (A : ProperCoordinate r) :
    (A.val.map d.toEmbedding).image p = (orderedFace G o A).val := by
  simp only [Finset.map_eq_image, Finset.image_image]
  change A.val.image (fun i => p (d i)) =
    A.val.map (orderedEdge G o).toEmbedding
  rw [Finset.map_eq_image]
  exact Finset.image_congr (fun i _ => hp i)

/-- Ambient head-face equality reflects to the original graph, even if the
projection is not injective on the entire clone host. -/
theorem originalFace_eq_of_liftedFace_eq (G : UHypergraph r (Fin n))
    (F : UHypergraph r (Fin N)) (o : κ → EdgeAlphabet G)
    (p : W → Fin n) (d : κ → Fin r ↪o W) (f : W ↪o Fin N)
    (hF : ∀ k, liftedEdge (d k) f ∈ F.edges)
    (hp : ∀ k i, p (d k i) = orderedEdge G (o k) i)
    (k l : κ) (A B : ProperCoordinate r)
    (hface : orderedFace F (edgeLift F d f hF k) A =
      orderedFace F (edgeLift F d f hF l) B) :
    orderedFace G (o k) A = orderedFace G (o l) B := by
  have h := congrArg Subtype.val hface
  rw [orderedFace_edgeLift, orderedFace_edgeLift] at h
  have hcancel := Finset.map_injective f.toEmbedding h
  apply Subtype.ext
  calc
    (orderedFace G (o k) A).val = (A.val.map (d k).toEmbedding).image p :=
      (coordinateFace_projection G (o k) p (d k) (hp k) A).symm
    _ = (B.val.map (d l).toEmbedding).image p := congrArg (Finset.image p) hcancel
    _ = (orderedFace G (o l) B).val :=
      coordinateFace_projection G (o l) p (d l) (hp l) B

/-- All actual ambient edges in a finite set of candidates. Duplicate
descriptions of one edge are harmless. -/
def liftedFamily (F : UHypergraph r (Fin N)) (d : κ → Fin r ↪o W)
    (f : W ↪o Fin N) (hF : ∀ k, liftedEdge (d k) f ∈ F.edges) (E : Finset κ) :
    Finset (EdgeAlphabet F) :=
  E.image (edgeLift F d f hF)

/-- Whole candidate families from different original positions have disjoint
head shadows. Candidates may choose unrelated physical clones. -/
theorem shadows_disjoint (G : UHypergraph r (Fin n))
    (F : UHypergraph r (Fin N)) (H : Finset (ProperCoordinate r))
    (hup : UpwardClosed H) (hconsistent : HeadConsistent G H)
    (o : κ → EdgeAlphabet G) (p : W → Fin n) (d : κ → Fin r ↪o W)
    (f : W ↪o Fin N) (hF : ∀ k, liftedEdge (d k) f ∈ F.edges)
    (hp : ∀ k i, p (d k i) = orderedEdge G (o k) i)
    (E D : Finset κ) (v : Fin n) (i j : ℕ) (hij : i ≠ j)
    (hE : ∀ k ∈ E, v ∈ (o k).val ∧ vertexRank (o k).val v = i)
    (hD : ∀ k ∈ D, v ∈ (o k).val ∧ vertexRank (o k).val v = j) :
    Disjoint (shadow F H (liftedFamily F d f hF E))
      (shadow F H (liftedFamily F d f hF D)) := by
  apply Finset.disjoint_left.mpr
  intro s hsE hsD
  obtain ⟨e, he, A, hA, hAs⟩ := (mem_shadow F H _ s).mp hsE
  obtain ⟨g, hg, B, _hB, hBs⟩ := (mem_shadow F H _ s).mp hsD
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hg
  have hface := originalFace_eq_of_liftedFace_eq G F o p d f hF hp k l A B
    (hAs.trans hBs.symm)
  have hrank := ranks_eq_of_shared_head G H hup hconsistent (o k) (o l) A hA B
    hface v (hE k hk).1 (hD l hl).1
  exact hij ((hE k hk).2.symm.trans (hrank.trans (hD l hl).2))

/-- The common-pattern hypotheses establish head consistency on the original
graph, so no separate shadow-disjointness premise is needed. -/
theorem shadows_disjoint_of_common_pattern {L : Type*}
    (G : UHypergraph r (Fin n)) (F : UHypergraph r (Fin N))
    (H : Finset (ProperCoordinate r)) (hup : UpwardClosed H)
    (color : ActualFace r n → L) (R : ProperCoordinate r → L)
    (hpattern : ∀ e : EdgeAlphabet G, ∀ A, color (orderedFace G e A) = R A)
    (hunique : ∀ A ∈ H, ∀ B, R A = R B → A = B)
    (o : κ → EdgeAlphabet G) (p : W → Fin n) (d : κ → Fin r ↪o W)
    (f : W ↪o Fin N) (hF : ∀ k, liftedEdge (d k) f ∈ F.edges)
    (hp : ∀ k i, p (d k i) = orderedEdge G (o k) i)
    (E D : Finset κ) (v : Fin n) (i j : ℕ) (hij : i ≠ j)
    (hE : ∀ k ∈ E, v ∈ (o k).val ∧ vertexRank (o k).val v = i)
    (hD : ∀ k ∈ D, v ∈ (o k).val ∧ vertexRank (o k).val v = j) :
    Disjoint (shadow F H (liftedFamily F d f hF E))
      (shadow F H (liftedFamily F d f hF D)) :=
  shadows_disjoint G F H hup (headConsistent_of_common_pattern G H color R hpattern hunique)
    o p d f hF hp E D v i j hij hE hD

section TypedColors

variable {Colors : ℕ → Type*}

/-- Retain the arity as part of a face label, so unrelated color types cannot
accidentally identify faces of different sizes. -/
def faceLabel (C : FaceColoring Colors (Fin n)) (s : ActualFace r n) :
    Σ q, Colors q :=
  ⟨s.val.card, C s.val.card s.val⟩

def coordinateLabel (base : ∀ q, Finset (Fin r) → Colors q)
    (A : ProperCoordinate r) : Σ q, Colors q :=
  ⟨A.val.card, base A.val.card A.val⟩

/-- The ordinary arity-indexed common-pattern condition gives one common
typed label on every actual proper coordinate face. -/
theorem faceLabel_orderedFace (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : CommonPattern G C base) (e : EdgeAlphabet G) (A : ProperCoordinate r) :
    faceLabel C (orderedFace G e A) = coordinateLabel base A := by
  have hproper := (isProperFace_iff_nonempty_card_lt A.val).mp A.property
  have hcolor := hpattern A.val.card hproper.1.card_pos hproper.2 e A.val rfl
  change (⟨(A.val.map (orderedEdge G e).toEmbedding).card,
    C (A.val.map (orderedEdge G e).toEmbedding).card
      (A.val.map (orderedEdge G e).toEmbedding)⟩ : Σ q, Colors q) = _
  unfold coordinateLabel
  have hcard : (A.val.map (orderedEdge G e).toEmbedding).card = A.val.card :=
    Finset.card_map _
  rw [hcard]
  exact congrArg (Sigma.mk A.val.card) hcolor

/-- Typed uniqueness of head labels in a common colored pattern establishes
the original geometric head consistency used by projection arguments. -/
theorem headConsistent_of_colored_pattern (G : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) (C : FaceColoring Colors (Fin n))
    (base : ∀ q, Finset (Fin r) → Colors q) (hpattern : CommonPattern G C base)
    (hunique : ∀ A ∈ H, ∀ B, coordinateLabel base A = coordinateLabel base B → A = B) :
    HeadConsistent G H :=
  headConsistent_of_common_pattern G H (faceLabel C) (coordinateLabel base)
    (faceLabel_orderedFace G C base hpattern) hunique

end TypedColors

end

end GeneralUniformTuran.CloneHeadGeometry
