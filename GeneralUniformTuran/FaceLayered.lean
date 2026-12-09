module

public import GeneralUniformTuran.TestSystem
public import GeneralUniformTuran.Palette
public import UniformTuran.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Face-layered hypergraphs

Coordinate positions are proper nonempty subsets of `Fin r`. Actual variables
are subsets of the vertex set, so a shared face has one label in all incident
edges. Labels have the form `(arity, number)` and are automatically disjoint
between arities. Vertex permutations represent the choice of vertex order.
-/

@[expose] public section

open scoped Classical

namespace GeneralUniformTuran

open UniformTuran UniformTuran.UHypergraph

noncomputable section

/-- Nonempty proper coordinate faces of an ordered edge. -/
abbrev ProperCoordinate (r : ℕ) := {A : Coordinate r // IsProperFace A}

/-- Actual nonempty faces of size below the uniformity, including unused faces. -/
abbrev ActualFace (r n : ℕ) :=
  {A : Finset (Fin n) // A.Nonempty ∧ A.card < r}

def coordinateArity {r : ℕ} (A : ProperCoordinate r) : Fin r :=
  ⟨A.val.card, (isProperFace_iff_nonempty_card_lt A.val).mp A.property |>.2⟩

def actualFaceArity {r n : ℕ} (A : ActualFace r n) : Fin r :=
  ⟨A.val.card, A.property.2⟩

/-- The actual face occupying the indicated positions of an increasing edge. -/
def orderedFace {r n : ℕ} (F : UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (A : ProperCoordinate r) : ActualFace r n :=
  ⟨A.val.map (e.val.orderEmbOfFin (F.uniform e.val e.property)).toEmbedding,
    by simpa using A.property.1,
    by simpa using (isProperFace_iff_nonempty_card_lt A.val).mp A.property |>.2⟩

@[simp] theorem orderedFace_arity {r n : ℕ} (F : UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (A : ProperCoordinate r) :
    actualFaceArity (orderedFace F e A) = coordinateArity A := by
  apply Fin.ext
  simp [actualFaceArity, orderedFace, coordinateArity]

/-- The typed array whose variables are actual faces and whose rows are edges. -/
def faceArray {r n : ℕ} (F : UHypergraph r (Fin n)) :
    TypedArray (E := {e // e ∈ F.edges})
      (@coordinateArity r) (@actualFaceArity r n) where
  row := orderedFace F
  wellTyped e A := orderedFace_arity F e A

/-- The input downset, restricted to the proper-coordinate carrier. -/
def faceInputMask {r : ℕ} (S : TestFamily r) : Finset (ProperCoordinate r) :=
  Finset.univ.filter (fun A => Downset S A.val)

@[simp] theorem mem_faceInputMask {r : ℕ} (S : TestFamily r)
    (A : ProperCoordinate r) : A ∈ faceInputMask S ↔ Downset S A.val := by
  simp [faceInputMask]

theorem not_mem_faceInputMask_iff_head {r : ℕ} (S : TestFamily r)
    (A : ProperCoordinate r) : A ∉ faceInputMask S ↔ IsHead S A.val := by
  simp [IsHead, A.property]

/-- Each stage may permute the coordinate positions of the same test family. -/
def permutedInputMasks {r : ℕ} (S : TestFamily r) :
    Set (Finset (ProperCoordinate r)) :=
  {I | ∃ σ : Equiv.Perm (Fin r), I = faceInputMask (permuteTests σ S)}

/-- Face layering for the natural vertex order on `Fin n`. -/
def LayeredInOrder {r n : ℕ} (S : TestFamily r)
    (F : UHypergraph r (Fin n)) : Prop :=
  Nonempty ((faceArray F).Layering
    (Prod.fst : Fin r × ℕ → Fin r) (permutedInputMasks S))

/-- The manuscript's face-layering condition, allowing every vertex order. -/
def FaceLayered {r n : ℕ} (S : TestFamily r)
    (F : UHypergraph r (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), LayeredInOrder S (F.map σ.toEmbedding)

/-- A face-layered ordered hypergraph admits every palette with positive
completion for the permitted coordinate masks. This is the finite greedy
implication; no assertion about host density is included in its hypotheses. -/
theorem LayeredInOrder.admits {r n : ℕ} {S : TestFamily r}
    {F : UHypergraph r (Fin n)} (h : LayeredInOrder S F)
    {K : Type*} {colorType : K → Fin r}
    (P : TypedPalette (@coordinateArity r) colorType)
    (hP : P.HasPositiveCompletion (permutedInputMasks S))
    (hcolors : Function.Surjective colorType) : (faceArray F).Admits P := by
  obtain ⟨w⟩ := h
  exact w.admits P hP hcolors

/-- If every proper face is an input, the formal condition is vacuous, as in
the degenerate case of the manuscript. This is a proved structural statement;
it makes no claim about the host embedding theorem. -/
theorem layeredInOrder_of_no_heads {r n : ℕ} (S : TestFamily r)
    (F : UHypergraph r (Fin n))
    (h : ∀ A : ProperCoordinate r, Downset S A.val) : LayeredInOrder S F := by
  apply TypedArray.nonempty_layering_of_full_input
  refine ⟨Equiv.refl _, ?_⟩
  ext A
  simp [h A]

theorem faceLayered_of_no_heads {r n : ℕ} (S : TestFamily r)
    (F : UHypergraph r (Fin n))
    (h : ∀ A : ProperCoordinate r, Downset S A.val) : FaceLayered S F := by
  exact ⟨Equiv.refl _, layeredInOrder_of_no_heads S _ h⟩

end

end GeneralUniformTuran
