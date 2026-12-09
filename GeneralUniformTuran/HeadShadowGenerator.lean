module

public import GeneralUniformTuran.HeadShadowGeometry
public import UniformTuran.Probability.DisjointCoordinates

/-!
# Independent whole edge vectors from mixed-rank head variables

Each actual proper face has its own finite value space and its own law. An edge
may inspect its entire head shadow by an arbitrary deterministic rule. Disjoint
head shadows therefore give mutual independence of the whole edge vectors,
including every rank at once. Combined with head color uniqueness and upward
closure, this supplies the independent position classes used in splitting.
-/

@[expose] public section

namespace GeneralUniformTuran.HeadShadowGenerator

open UniformTuran UniformTuran.Probability HeadShadowGeometry

noncomputable section

variable {r n : ℕ} (F : UHypergraph r (Fin n))
  (H : Finset (ProperCoordinate r))

def edgeShadow (e : {e // e ∈ F.edges}) : Finset (ActualFace r n) :=
  H.image (orderedFace F e)

theorem edgeShadow_subset_shadow {E : Finset {e // e ∈ F.edges}}
    {e : {e // e ∈ F.edges}} (he : e ∈ E) : edgeShadow F H e ⊆ shadow F H E := by
  intro s hs
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hs
  exact (mem_shadow F H E _).mpr ⟨e, he, A, hA, rfl⟩

abbrev LocalLabels (Cell : ActualFace r n → Type*) (e : {e // e ∈ F.edges}) :=
  (s : edgeShadow F H e) → Cell s.val

/-- The rule has access to actual head faces, which may have different arities. -/
abbrev LocalRule (Cell : ActualFace r n → Type*) :=
  (e : {e // e ∈ F.edges}) → LocalLabels F H Cell e → Bool

def configuration {Cell : ActualFace r n → Type*} (rule : LocalRule F H Cell)
    (labels : (s : ActualFace r n) → Cell s) : {e // e ∈ F.edges} → Bool :=
  fun e => rule e (fun s => labels s.val)

/-- Decode all indicators in a family from their union of actual head faces. -/
def familyConfiguration {Cell : ActualFace r n → Type*} (rule : LocalRule F H Cell)
    (E : Finset {e // e ∈ F.edges})
    (labels : (s : shadow F H E) → Cell s.val) : E → Bool :=
  fun e => rule e.val (fun s =>
    labels ⟨s.val, edgeShadow_subset_shadow F H e.property s.property⟩)

theorem familyConfiguration_restrict {Cell : ActualFace r n → Type*}
    (rule : LocalRule F H Cell) (E : Finset {e // e ∈ F.edges})
    (labels : (s : ActualFace r n) → Cell s) :
    familyConfiguration F H rule E (fun s => labels s.val) =
      fun e : E => configuration F H rule labels e.val := rfl

/-- Independence of whole vectors, rather than just pairwise independence of
individual edges. No restriction is imposed on the local rules or face laws. -/
theorem independent_edge_families {Cell : ActualFace r n → Type*}
    [∀ s, Fintype (Cell s)]
    (μ : (s : ActualFace r n) → FinLaw (Cell s)) (rule : LocalRule F H Cell)
    {κ : Type*} [Fintype κ] (E : κ → Finset {e // e ∈ F.edges})
    (hE : ∀ i j, i ≠ j → Disjoint (shadow F H (E i)) (shadow F H (E j))) :
    (FinLaw.pi μ).Independent
      (fun i labels => fun e : E i => configuration F H rule labels e.val) := by
  exact FinLaw.independent_pi_disjoint_functions μ (fun i => shadow F H (E i))
    hE (fun i => familyConfiguration F H rule (E i))

/-- For a common pattern with unique upward-closed heads, all position classes
at a vertex have mutually independent entire edge-indicator vectors. -/
theorem independent_position_classes {Cell : ActualFace r n → Type*}
    [∀ s, Fintype (Cell s)]
    (μ : (s : ActualFace r n) → FinLaw (Cell s)) (rule : LocalRule F H Cell)
    (hup : UpwardClosed H) (hconsistent : HeadConsistent F H) (v : Fin n) :
    (FinLaw.pi μ).Independent (fun i : Fin r => fun labels =>
      fun e : positionClass F v i.val => configuration F H rule labels e.val) := by
  apply independent_edge_families F H μ rule (fun i : Fin r => positionClass F v i.val)
  intro i j hij
  exact positionClass_shadows_disjoint F H hup hconsistent v
    (fun h => hij (Fin.ext h))

/-- A concrete freshness-based version with the actual test-family heads. -/
theorem independent_position_classes_of_fresh_pattern {Cell : ActualFace r n → Type*}
    [∀ s, Fintype (Cell s)] {L : Type*}
    (S : TestFamily r) (color : ActualFace r n → L)
    (s : PatternStage (ProperCoordinate r) L) {seen : Set L}
    (hinput : s.input = faceInputMask S) (hfresh : s.IsFresh seen)
    (hpattern : ∀ e : {e // e ∈ F.edges}, ∀ A,
      color (orderedFace F e A) = s.pattern A)
    (μ : (s : ActualFace r n) → FinLaw (Cell s))
    (rule : LocalRule F (Finset.univ \ s.input) Cell) (v : Fin n) :
    (FinLaw.pi μ).Independent (fun i : Fin r => fun labels =>
      fun e : positionClass F v i.val =>
        configuration F (Finset.univ \ s.input) rule labels e.val) := by
  apply independent_position_classes F _ μ rule
    (by rw [hinput]; exact upwardClosed_of_inputMask S)
    (headConsistent_of_fresh_pattern F color s hfresh hpattern) v

end

end GeneralUniformTuran.HeadShadowGenerator
