/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.LayeredProductModel
public import GeneralUniformTuran.HeadIndependentLaw

/-!
# Actual configuration laws after freezing an arbitrary face block

The old coordinates are an actual finite set of faces. On every allowed edge
they coincide exactly with a prescribed input mask. Once those values are
fixed, the original full-face kernels depend only on their actual head faces.
Disjoint head shadows therefore give mutual independence of whole vectors in
the original future product law. Supported-input completion supplies its edge
marginals. No layering witness or conditional-independence certificate occurs
in these statements.
-/

@[expose] public section

namespace GeneralUniformTuran.FrozenHeadLaw

open UniformTuran UniformTuran.Probability ProductExposure LayeredProductModel
open HeadIndependentLaw HeadShadowGeometry PositionPartiteModel
open scoped Classical

noncomputable section

variable {r n : ℕ} (F : UHypergraph r (Fin n))
variable {Cell : ActualFace r n → Type*}

/-- The original kernels on allowed edges; every other edge is present. -/
def frozenConfiguration (S : Finset (ActualFace r n)) (kernel : Kernels F Cell)
    (old : Old (β := Cell) S) (future : Future (β := Cell) S) : Configuration r n :=
  fun e => if he : e.val ∈ F.edges then
    decide (edgeEvent F kernel ⟨e.val, he⟩ (assemble S old future)) else true

@[simp] theorem edgeValue_frozenConfiguration (S : Finset (ActualFace r n))
    (kernel : Kernels F Cell) (old : Old (β := Cell) S)
    (future : Future (β := Cell) S) (e : EdgeAlphabet F) :
    edgeValue F (frozenConfiguration F S kernel old future) e =
      decide (edgeEvent F kernel e (assemble S old future)) := by
  simp [edgeValue, frozenConfiguration, e.property]

/-- The actual pushforward of the remaining original product coordinates. -/
def frozenLaw [∀ A, Fintype (Cell A)] (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (S : Finset (ActualFace r n)) (kernel : Kernels F Cell) (old : Old (β := Cell) S) :
    FinLaw (Configuration r n) :=
  (futureLaw μ S).map (frozenConfiguration F S kernel old)

theorem prob_frozenLaw [∀ A, Fintype (Cell A)]
    (μ : (A : ActualFace r n) → FinLaw (Cell A)) (S : Finset (ActualFace r n))
    (kernel : Kernels F Cell) (old : Old (β := Cell) S) (p : Configuration r n → Prop) :
    (frozenLaw F μ S kernel old).prob p =
      (futureLaw μ S).prob (fun future => p (frozenConfiguration F S kernel old future)) := by
  rw [frozenLaw, FinLaw.prob_eq_expect, FinLaw.expect_map, FinLaw.prob_eq_expect]

/-- The actual head variables of a family, as coordinates in the future block. -/
def futureBlock (S : Finset (ActualFace r n)) (I : Finset (ProperCoordinate r))
    (E : Finset (EdgeAlphabet F)) : Finset {A : ActualFace r n // A ∉ S} :=
  Finset.univ.filter (fun A => A.val ∈ shadow F (Finset.univ \ I) E)

@[simp] theorem mem_futureBlock (S : Finset (ActualFace r n))
    (I : Finset (ProperCoordinate r)) (E : Finset (EdgeAlphabet F))
    (A : {A : ActualFace r n // A ∉ S}) :
    A ∈ futureBlock F S I E ↔ A.val ∈ shadow F (Finset.univ \ I) E := by
  simp [futureBlock]

variable (S : Finset (ActualFace r n)) (I : Finset (ProperCoordinate r))
variable (hinput : ∀ (e : EdgeAlphabet F) (A : ProperCoordinate r),
  A ∈ I ↔ orderedFace F e A ∈ S)

include hinput

/-- An actual head coordinate has not been frozen. -/
theorem shadow_not_old (E : Finset (EdgeAlphabet F)) {A : ActualFace r n}
    (hA : A ∈ shadow F (Finset.univ \ I) E) : A ∉ S := by
  obtain ⟨e, _, B, hB, rfl⟩ := (mem_shadow F _ E A).mp hA
  intro hold
  exact (Finset.mem_sdiff.mp hB).2 ((hinput e B).mpr hold)

/-- The family's future block is precisely its actual head shadow. -/
theorem futureBlock_image_val (E : Finset (EdgeAlphabet F)) :
    (futureBlock F S I E).image Subtype.val = shadow F (Finset.univ \ I) E := by
  ext A
  constructor
  · intro hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact (mem_futureBlock F S I E B).mp hB
  · intro hA
    let B : {A : ActualFace r n // A ∉ S} := ⟨A, shadow_not_old F S I hinput E hA⟩
    exact Finset.mem_image.mpr ⟨B, (mem_futureBlock F S I E B).mpr hA, rfl⟩

/-- Read an edge's head face in its family's unexposed coordinate block. -/
def familyHeadCoordinate (E : Finset (EdgeAlphabet F))
    (e : E) (A : {A : ProperCoordinate r // A ∉ I}) : futureBlock F S I E := by
  have hshadow : orderedFace F e.val A.val ∈ shadow F (Finset.univ \ I) E :=
    (mem_shadow F _ E _).mpr
      ⟨e.val, e.property, A.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, A.property⟩, rfl⟩
  exact ⟨⟨orderedFace F e.val A.val, shadow_not_old F S I hinput E hshadow⟩,
    (mem_futureBlock F S I E _).mpr hshadow⟩

/-- Reconstruct the entire original local vector, including its old inputs. -/
def frozenFamilyValues (E : Finset (EdgeAlphabet F)) (old : Old (β := Cell) S)
    (heads : (A : futureBlock F S I E) → Cell A.val.val) (e : E) :
    EdgeValues F Cell e.val :=
  fun A => if hA : A ∈ I then old ⟨orderedFace F e.val A, (hinput e.val A).mp hA⟩
    else heads (familyHeadCoordinate F S I hinput E e ⟨A, hA⟩)

theorem frozenFamilyValues_restrict (E : Finset (EdgeAlphabet F))
    (old : Old (β := Cell) S) (future : Future (β := Cell) S) (e : E) :
    frozenFamilyValues F S I hinput E old (fun A => future A.val) e =
      rowValues F e.val (assemble S old future) := by
  funext A
  by_cases hA : A ∈ I
  · have hold := (hinput e.val A).mp hA
    simp [frozenFamilyValues, hA, rowValues, assemble, hold]
  · have hfuture : orderedFace F e.val A ∉ S := fun h => hA ((hinput e.val A).mpr h)
    simp [frozenFamilyValues, hA, rowValues, assemble, hfuture, familyHeadCoordinate]

/-- The full family of actual kernel events, reconstructed from its head block. -/
def frozenFamilyEvents (kernel : Kernels F Cell) (E : Finset (EdgeAlphabet F))
    (old : Old (β := Cell) S) (heads : (A : futureBlock F S I E) → Cell A.val.val) : E → Prop :=
  fun e => kernel e.val (frozenFamilyValues F S I hinput E old heads e)

theorem frozenFamilyEvents_restrict (kernel : Kernels F Cell) (E : Finset (EdgeAlphabet F))
    (old : Old (β := Cell) S) (future : Future (β := Cell) S) :
    frozenFamilyEvents F S I hinput kernel E old (fun A => future A.val) =
      fun e : E => edgeEvent F kernel e.val (assemble S old future) := by
  funext e
  exact congrArg (kernel e.val) (frozenFamilyValues_restrict F S I hinput E old future e)

omit hinput in
theorem futureBlocks_disjoint_of_shadows (E D : Finset (EdgeAlphabet F))
    (hdisjoint : Disjoint (shadow F (Finset.univ \ I) E) (shadow F (Finset.univ \ I) D)) :
    Disjoint (futureBlock F S I E) (futureBlock F S I D) := by
  apply Finset.disjoint_left.mpr
  intro A hA hA'
  exact Finset.disjoint_left.mp hdisjoint
    ((mem_futureBlock F S I E A).mp hA) ((mem_futureBlock F S I D A).mp hA')

/-- Disjoint actual head shadows give mutual independence of the whole
original full-face kernel vectors under the original future product law. -/
theorem independent_frozen_edge_families [∀ A, Fintype (Cell A)]
    (μ : (A : ActualFace r n) → FinLaw (Cell A)) (kernel : Kernels F Cell)
    (old : Old (β := Cell) S) {κ : Type*} [Fintype κ]
    (E : κ → Finset (EdgeAlphabet F))
    (hshadows : ∀ i j, i ≠ j → Disjoint (shadow F (Finset.univ \ I) (E i))
      (shadow F (Finset.univ \ I) (E j))) :
    (futureLaw μ S).Independent (fun i future =>
      fun e : E i => edgeEvent F kernel e.val (assemble S old future)) := by
  have h := FinLaw.independent_pi_disjoint_functions
    (fun A : {A : ActualFace r n // A ∉ S} => μ A.val)
    (fun i => futureBlock F S I (E i))
    (fun i j hij => futureBlocks_disjoint_of_shadows F S I (E i) (E j) (hshadows i j hij))
    (fun i => frozenFamilyEvents F S I hinput kernel (E i) old)
  simpa only [frozenFamilyEvents_restrict] using h

/-- The actual frozen configuration law has the natural head-independence
property. No head-only representation is supplied by the caller. -/
theorem headIndependentOn [∀ A, Fintype (Cell A)]
    (μ : (A : ActualFace r n) → FinLaw (Cell A)) (kernel : Kernels F Cell)
    (old : Old (β := Cell) S) :
    HeadIndependentOn F (Finset.univ \ I) (frozenLaw F μ S kernel old) := by
  intro k E hE test
  have hind := (independent_frozen_edge_families F S I hinput μ kernel old E hE).comp
    (fun i (events : E i → Prop) => fun e => decide (events e))
  unfold frozenLaw
  simp only [FinLaw.expect_map, edgeValue_frozenConfiguration]
  exact hind test

/-- Supported-input completion gives every allowed edge its actual frozen
marginal, using the original heterogeneous coordinate laws. -/
theorem edge_prob_ge [∀ A, Fintype (Cell A)]
    (μ : (A : ActualFace r n) → FinLaw (Cell A)) (kernel : Kernels F Cell)
    (old : Old (β := Cell) S) (hold : 0 < (oldLaw μ S).weight old)
    (e : EdgeAlphabet F) (ρ : ℝ)
    (hcomplete : ∀ input,
      0 < (oldLaw (fun A => μ (orderedFace F e A)) I).weight input →
        ρ ≤ (futureLaw (fun A => μ (orderedFace F e A)) I).prob
          (fun heads => kernel e (assemble I input heads))) :
    ρ ≤ (futureLaw μ S).prob (fun future => edgeEvent F kernel e (assemble S old future)) :=
  prob_frozen_kernel_ge μ S I (orderedFaceEmbedding F e) (hinput e) old hold
    (kernel e) ρ hcomplete

/-- Nonmatching edges are deterministic, so the actual local completion
bounds imply the configuration marginal condition required by the selector. -/
theorem edgeMarginals [∀ A, Fintype (Cell A)]
    (μ : (A : ActualFace r n) → FinLaw (Cell A)) (kernel : Kernels F Cell)
    (old : Old (β := Cell) S) (hold : 0 < (oldLaw μ S).weight old)
    (ρ : ℝ) (hρ₁ : ρ ≤ 1)
    (hcomplete : ∀ e : EdgeAlphabet F, ∀ input,
      0 < (oldLaw (fun A => μ (orderedFace F e A)) I).weight input →
        ρ ≤ (futureLaw (fun A => μ (orderedFace F e A)) I).prob
          (fun heads => kernel e (assemble I input heads))) :
    Selector.EdgeMarginals (frozenLaw F μ S kernel old) ρ := by
  intro e
  rw [prob_frozenLaw]
  by_cases he : e.val ∈ F.edges
  · have h := edge_prob_ge F S I hinput μ kernel old hold ⟨e.val, he⟩ ρ (hcomplete ⟨e.val, he⟩)
    simpa only [frozenConfiguration, dite_eq_left he, decide_eq_true_eq] using h
  · simpa only [frozenConfiguration, dite_eq_right he, FinLaw.prob_true] using hρ₁

omit hinput in
/-- The actual image of an original edge in the allowed graph. -/
def mappedEdge {m : ℕ} (G : UHypergraph r (Fin m)) (f : Fin m ↪ Fin n)
    (hf : ∀ e ∈ G.edges, e.map f ∈ F.edges) (e : EdgeAlphabet G) : EdgeAlphabet F :=
  ⟨e.val.map f, hf e.val e.property⟩

omit hinput in
/-- An allowed copy in the frozen configuration is exactly success of its
actual image-edge kernels on the original reassembled face assignment. -/
theorem copyEvent_frozenConfiguration_iff {m : ℕ} (G : UHypergraph r (Fin m))
    (f : Fin m ↪ Fin n) (hf : ∀ e ∈ G.edges, e.map f ∈ F.edges)
    (kernel : Kernels F Cell) (old : Old (β := Cell) S) (future : Future (β := Cell) S) :
    Selector.copyEvent G f (frozenConfiguration F S kernel old future) ↔
      ∀ e : EdgeAlphabet G,
        edgeEvent F kernel (mappedEdge F G f hf e) (assemble S old future) := by
  have hedge (e : EdgeAlphabet G) :
      e.val.map f ∈ (frozenConfiguration F S kernel old future).toHypergraph.edges ↔
        edgeEvent F kernel (mappedEdge F G f hf e) (assemble S old future) := by
    let d := mappedEdge F G f hf e
    have h := Configuration.mem_toHypergraph (frozenConfiguration F S kernel old future)
      ⟨d.val, F.uniform d.val d.property⟩
    change d.val ∈ _ ↔ edgeValue F (frozenConfiguration F S kernel old future) d = true at h
    rw [edgeValue_frozenConfiguration, decide_eq_true_eq] at h
    exact h
  constructor
  · intro h e
    exact (hedge e).mp (h e.val e.property)
  · intro h e he
    exact (hedge ⟨e, he⟩).mpr (h ⟨e, he⟩)

omit hinput in
/-- The selector's copy probability is the original future-product
probability of joint success of all actual image-edge kernels. -/
theorem prob_copyEvent_frozenLaw [∀ A, Fintype (Cell A)]
    (μ : (A : ActualFace r n) → FinLaw (Cell A)) {m : ℕ}
    (G : UHypergraph r (Fin m)) (f : Fin m ↪ Fin n)
    (hf : ∀ e ∈ G.edges, e.map f ∈ F.edges)
    (kernel : Kernels F Cell) (old : Old (β := Cell) S) :
    (frozenLaw F μ S kernel old).prob (Selector.copyEvent G f) =
      (futureLaw μ S).prob (fun future => ∀ e : EdgeAlphabet G,
        edgeEvent F kernel (mappedEdge F G f hf e) (assemble S old future)) := by
  rw [prob_frozenLaw]
  exact (futureLaw μ S).prob_congr
    (copyEvent_frozenConfiguration_iff F S G f hf kernel old)

end

end GeneralUniformTuran.FrozenHeadLaw
