/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.HeadIndependentLaw

/-!
# Restriction of finite head-independent laws

An increasing vertex embedding transports each ordered coordinate face to
the same coordinate face of the image edge. Hence the entire mixed-rank
head shadow of an edge family is its injective image. This lets us apply
ambient independence to the actual image families and then pull their full
indicator vectors back along restriction of the random hypergraph.
-/

@[expose] public section

namespace GeneralUniformTuran.HeadIndependentLaw

open UniformTuran UniformTuran.Probability HeadShadowGeometry PositionPartiteModel
open scoped Classical

noncomputable section

variable {r n m : ℕ} {Colors : ℕ → Type*}

/-- The injective image of an actual proper face. -/
def actualFaceMap (f : Fin n ↪ Fin m) : ActualFace r n ↪ ActualFace r m where
  toFun A := ⟨A.val.map f, by simpa using A.property.1,
    by simpa using A.property.2⟩
  inj' := by
    intro A B h
    exact Subtype.ext (Finset.map_injective f (congrArg Subtype.val h))

/-- Map actual allowed edges along an edge-preserving vertex injection. -/
def allowedEdgeMap (F : UHypergraph r (Fin n)) (G : UHypergraph r (Fin m))
    (f : Fin n ↪ Fin m) (hf : ∀ e ∈ F.edges, e.map f ∈ G.edges) :
    EdgeAlphabet F ↪ EdgeAlphabet G where
  toFun e := ⟨e.val.map f, hf e.val e.property⟩
  inj' := by
    intro e d h
    exact Subtype.ext (Finset.map_injective f (congrArg Subtype.val h))

/-- Increasing vertex maps commute with the actual ordered edge enumeration. -/
theorem orderedEdge_allowedEdgeMap (F : UHypergraph r (Fin n))
    (G : UHypergraph r (Fin m)) (f : Fin n ↪o Fin m)
    (hf : ∀ e ∈ F.edges, e.map f.toEmbedding ∈ G.edges) (e : EdgeAlphabet F) :
    orderedEdge G (allowedEdgeMap F G f.toEmbedding hf e) =
      (orderedEdge F e).trans f := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_map.mpr ⟨_, e.val.orderEmbOfFin_mem _ i, rfl⟩

/-- The head coordinate itself is unchanged by an increasing embedding. -/
theorem orderedFace_allowedEdgeMap (F : UHypergraph r (Fin n))
    (G : UHypergraph r (Fin m)) (f : Fin n ↪o Fin m)
    (hf : ∀ e ∈ F.edges, e.map f.toEmbedding ∈ G.edges)
    (e : EdgeAlphabet F) (A : ProperCoordinate r) :
    orderedFace G (allowedEdgeMap F G f.toEmbedding hf e) A =
      actualFaceMap f.toEmbedding (orderedFace F e A) := by
  apply Subtype.ext
  change A.val.map (orderedEdge G (allowedEdgeMap F G f.toEmbedding hf e)).toEmbedding =
    (A.val.map (orderedEdge F e).toEmbedding).map f.toEmbedding
  rw [orderedEdge_allowedEdgeMap, Finset.map_map]
  rfl

/-- Whole head shadows, including all their ranks, transport exactly. -/
theorem shadow_allowedEdgeMap (F : UHypergraph r (Fin n))
    (G : UHypergraph r (Fin m)) (f : Fin n ↪o Fin m)
    (hf : ∀ e ∈ F.edges, e.map f.toEmbedding ∈ G.edges)
    (H : Finset (ProperCoordinate r)) (E : Finset (EdgeAlphabet F)) :
    shadow G H (E.map (allowedEdgeMap F G f.toEmbedding hf)) =
      (shadow F H E).map (actualFaceMap f.toEmbedding) := by
  ext s
  constructor
  · intro hs
    obtain ⟨e, he, A, hA, hs⟩ := (mem_shadow G H _ s).mp hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
    refine Finset.mem_map.mpr ⟨orderedFace F d A,
      (mem_shadow F H E _).mpr ⟨d, hd, A, hA, rfl⟩, ?_⟩
    rw [← orderedFace_allowedEdgeMap F G f hf]
    exact hs
  · intro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨e, he, A, hA, rfl⟩ := (mem_shadow F H E t).mp ht
    exact (mem_shadow G H _ _).mpr
      ⟨allowedEdgeMap F G f.toEmbedding hf e,
        Finset.mem_map.mpr ⟨e, he, rfl⟩, A, hA,
        orderedFace_allowedEdgeMap F G f hf e A⟩

/-- Restriction preserves head independence on every source graph whose
edges map into the allowed ambient graph. -/
theorem HeadIndependentOn.restrict {F : UHypergraph r (Fin n)}
    {G : UHypergraph r (Fin m)} {H : Finset (ProperCoordinate r)}
    {ν : FinLaw (Configuration r m)} (h : HeadIndependentOn G H ν)
    (f : Fin n ↪o Fin m) (hf : ∀ e ∈ F.edges, e.map f.toEmbedding ∈ G.edges) :
    HeadIndependentOn F H (ν.restrict f.toEmbedding) := by
  intro k E hE
  let j := allowedEdgeMap F G f.toEmbedding hf
  let E' : Fin k → Finset (EdgeAlphabet G) := fun i => (E i).map j
  have hE' : ∀ i l, i ≠ l → Disjoint (shadow G H (E' i)) (shadow G H (E' l)) := by
    intro i l hil
    dsimp [E', j]
    rw [shadow_allowedEdgeMap, shadow_allowedEdgeMap]
    exact (Finset.disjoint_map _).mpr (hE i l hil)
  let decode : (i : Fin k) → (E' i → Bool) → E i → Bool :=
    fun _ row e => row ⟨j e.val, Finset.mem_map.mpr ⟨e.val, e.property, rfl⟩⟩
  intro tests
  have hi := h k E' hE' (fun i row => tests i (decode i row))
  simpa only [FinLaw.expect_restrict, decode, j, allowedEdgeMap, edgeValue,
    Configuration.restrict_apply, RSubset.map, Function.Embedding.coeFn_mk] using hi

/-- The ordered enumeration of an image edge is the image of its enumeration. -/
theorem orderedRSubset_map (f : Fin n ↪o Fin m) (e : RSubset r n) :
    (RSubset.map f.toEmbedding e).val.orderEmbOfFin
      (RSubset.map f.toEmbedding e).property =
        (e.val.orderEmbOfFin e.property).trans f := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro i
  exact Finset.mem_map.mpr ⟨_, e.val.orderEmbOfFin_mem _ i, rfl⟩

/-- A colored embedding preserves the complete proper-face pattern of an edge. -/
theorem Matches.map {C : FaceColoring Colors (Fin n)}
    {D : FaceColoring Colors (Fin m)} {base : ∀ q, Finset (Fin r) → Colors q}
    {e : RSubset r n} (h : Matches C base e) (f : ColoredEmbedding (r - 1) C D) :
    Matches D base (RSubset.map f.toEmbedding e) := by
  intro A
  rw [orderedRSubset_map f.toOrderEmbedding]
  change D A.val.card
    (A.val.map ((e.val.orderEmbOfFin e.property).toEmbedding.trans f.toEmbedding)) = _
  rw [← Finset.map_map]
  have hA := (isProperFace_iff_nonempty_card_lt A.val).mp A.property
  rw [f.map_color A.val.card (Finset.card_pos.mpr hA.1)
    (by omega) _ (by simp)]
  exact h A

/-- Every matching source edge is an actual matching target edge. -/
theorem matchingGraph_map {C : FaceColoring Colors (Fin n)}
    {D : FaceColoring Colors (Fin m)} (base : ∀ q, Finset (Fin r) → Colors q)
    (f : ColoredEmbedding (r - 1) C D) :
    ∀ e ∈ (matchingGraph C base).edges, e.map f.toEmbedding ∈ (matchingGraph D base).edges := by
  intro e he
  let d : RSubset r n := ⟨e, (matchingGraph C base).uniform e he⟩
  have hd : Matches C base d := (mem_matchingGraph C base d).mp he
  exact (mem_matchingGraph D base (RSubset.map f.toEmbedding d)).mpr (hd.map f)

/-- The full head-law hypothesis survives restriction to any actual colored copy. -/
theorem HeadIndependent.restrict {C : FaceColoring Colors (Fin n)}
    {D : FaceColoring Colors (Fin m)} {base : ∀ q, Finset (Fin r) → Colors q}
    {H : Finset (ProperCoordinate r)} {ν : FinLaw (Configuration r m)}
    (h : HeadIndependent D base H ν) (f : ColoredEmbedding (r - 1) C D) :
    HeadIndependent C base H (ν.restrict f.toEmbedding) :=
  HeadIndependentOn.restrict h f.toOrderEmbedding (matchingGraph_map base f)

end

end GeneralUniformTuran.HeadIndependentLaw
