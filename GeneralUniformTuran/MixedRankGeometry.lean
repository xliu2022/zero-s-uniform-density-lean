module

public import GeneralUniformTuran.FaceLayered

/-!
# Freezing the other faces of every rank

Fix the vertices outside a position face `A`. The active variables are physical
faces of size `|A|` disjoint from those fixed vertices. Every other position
face `B ≠ A` reads a frozen variable: if `B ⊊ A`, its image is too small; if
`B` is not contained in `A`, its image meets the fixed outside vertices.

This extends the same-rank argument in the uploaded Stage 10 module
`Palettes/ConditionalSliceGeometry.lean`. The statements here include rank one
and do not assume a pre-existing freezing certificate. The final identity is
an update of one actual face variable in a correctly typed global coloring.
It does not yet assert a concentration estimate or a dense random-host theorem.
-/

@[expose] public section

namespace GeneralUniformTuran.MixedRankGeometry

open scoped Classical

noncomputable section

variable {r n : ℕ}

/-- The positions whose vertex values are fixed during the slice. -/
abbrev Outside (A : Coordinate r) := {i : Fin r // i ∉ A}

/-- Merge arbitrary inside and outside assignments on their literal positions. -/
def joinFace (A : Coordinate r) (y : Outside A → Fin n) (x : A → Fin n)
    (i : Fin r) : Fin n :=
  if hi : i ∈ A then x ⟨i, hi⟩ else y ⟨i, hi⟩

@[simp] theorem joinFace_inside (A : Coordinate r) (y : Outside A → Fin n)
    (x : A → Fin n) (i : A) : joinFace A y x i = x i := by
  simp only [joinFace, dite_eq_left i.property]

@[simp] theorem joinFace_outside (A : Coordinate r) (y : Outside A → Fin n)
    (x : A → Fin n) (i : Outside A) : joinFace A y x i = y i := by
  simp only [joinFace, dite_eq_right i.property]

def outsideVertices (A : Coordinate r) (y : Outside A → Fin n) : Finset (Fin n) :=
  Finset.univ.image y

/-- The independent physical variables at the rank of the face being replaced. -/
def activeFaces (A : Coordinate r) (y : Outside A → Fin n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun s => s.card = A.card ∧ Disjoint s (outsideVertices A y)

@[simp] theorem mem_activeFaces (A : Coordinate r) (y : Outside A → Fin n)
    (s : Finset (Fin n)) :
    s ∈ activeFaces A y ↔ s.card = A.card ∧ Disjoint s (outsideVertices A y) := by
  simp only [activeFaces, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The number of active independent variables is bounded at the actual rank. -/
theorem card_activeFaces_le (A : Coordinate r) (y : Outside A → Fin n) :
    (activeFaces A y).card ≤ n.choose A.card := by
  calc
    (activeFaces A y).card ≤ ((Finset.univ : Finset (Fin n)).powersetCard A.card).card := by
      apply Finset.card_le_card
      intro s hs
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ s, ((mem_activeFaces A y s).mp hs).1⟩
    _ = n.choose A.card := by simp

/-- Mixed-rank freezing. No injectivity or ordering of the merged tuple is
needed, so this also covers the invalid tuples later discarded by an order test. -/
theorem image_otherFace_not_mem_activeFaces (A B : Coordinate r) (hBA : B ≠ A)
    (y : Outside A → Fin n) (x : A → Fin n) :
    B.image (joinFace A y x) ∉ activeFaces A y := by
  intro hactive
  obtain ⟨hcard, hdisjoint⟩ := (mem_activeFaces A y _).mp hactive
  by_cases hsub : B ⊆ A
  · have hlt : B.card < A.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hBA⟩)
    have himage : (B.image (joinFace A y x)).card ≤ B.card := Finset.card_image_le
    exact (not_lt_of_ge (hcard ▸ himage)) hlt
  · obtain ⟨i, hiB, hiA⟩ := Finset.not_subset.mp hsub
    have hB : y ⟨i, hiA⟩ ∈ B.image (joinFace A y x) := by
      refine Finset.mem_image.mpr ⟨i, hiB, ?_⟩
      exact joinFace_outside A y x ⟨i, hiA⟩
    have hy : y ⟨i, hiA⟩ ∈ outsideVertices A y :=
      Finset.mem_image.mpr ⟨⟨i, hiA⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.disjoint_left.mp hdisjoint) hB hy

/-- A valid merged tuple reads an active variable at its target face. -/
theorem image_target_mem_activeFaces (A : Coordinate r) (y : Outside A → Fin n)
    (x : A → Fin n) (hinj : Function.Injective (joinFace A y x)) :
    A.image (joinFace A y x) ∈ activeFaces A y := by
  refine (mem_activeFaces A y _).mpr ⟨Finset.card_image_of_injective _ hinj, ?_⟩
  apply Finset.disjoint_left.mpr
  intro v hv hout
  obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp hv
  obtain ⟨j, _, hjv⟩ := Finset.mem_image.mp hout
  have hij : i = j.val := hinj (hiv.trans (hjv.symm.trans (joinFace_outside A y x j).symm))
  exact j.property (hij ▸ hi)

/-- The literal unordered face of an injectively enumerated edge. -/
def physicalFace (z : Fin r ↪ Fin n) (B : ProperCoordinate r) : ActualFace r n :=
  ⟨B.val.image z, B.property.1.image z, by
    rw [Finset.card_image_of_injective _ z.injective]
    exact ((isProperFace_iff_nonempty_card_lt B.val).mp B.property).2⟩

@[simp] theorem physicalFace_arity (z : Fin r ↪ Fin n) (B : ProperCoordinate r) :
    actualFaceArity (physicalFace z B) = coordinateArity B := by
  apply Fin.ext
  exact Finset.card_image_of_injective _ z.injective

theorem physicalFace_injective (z : Fin r ↪ Fin n) :
    Function.Injective (physicalFace z) := by
  intro A B h
  apply Subtype.ext
  exact Finset.image_injective z.injective (congrArg Subtype.val h)

/-- This is the same physical-face map used by the project's ordered face array. -/
theorem physicalFace_ordered (F : UniformTuran.UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (B : ProperCoordinate r) :
    physicalFace (e.val.orderEmbOfFin (F.uniform e.val e.property)).toEmbedding B =
      orderedFace F e B := by
  apply Subtype.ext
  simp only [physicalFace, orderedFace, Finset.map_eq_image]

def joinedEmbedding (A : Coordinate r) (y : Outside A → Fin n) (x : A → Fin n)
    (hinj : Function.Injective (joinFace A y x)) : Fin r ↪ Fin n :=
  ⟨joinFace A y x, hinj⟩

theorem physical_other_not_mem_activeFaces (A B : ProperCoordinate r) (hBA : B ≠ A)
    (y : Outside A.val → Fin n) (x : A.val → Fin n)
    (hinj : Function.Injective (joinFace A.val y x)) :
    (physicalFace (joinedEmbedding A.val y x hinj) B).val ∉ activeFaces A.val y := by
  exact image_otherFace_not_mem_activeFaces A.val B.val
    (fun h => hBA (Subtype.ext h)) y x

theorem physical_target_mem_activeFaces (A : ProperCoordinate r)
    (y : Outside A.val → Fin n) (x : A.val → Fin n)
    (hinj : Function.Injective (joinFace A.val y x)) :
    (physicalFace (joinedEmbedding A.val y x hinj) A).val ∈ activeFaces A.val y :=
  image_target_mem_activeFaces A.val y x hinj

variable {K : Type*} {colorType : K → Fin r}

/-- The complete mixed-rank pattern read from one actual face coloring. -/
def facePattern (color : ActualFace r n → K) (z : Fin r ↪ Fin n) :
    ProperCoordinate r → K := fun B => color (physicalFace z B)

theorem facePattern_wellTyped (color : ActualFace r n → K)
    (hcolor : WellTyped (@actualFaceArity r n) colorType color) (z : Fin r ↪ Fin n) :
    WellTyped (@coordinateArity r) colorType (facePattern color z) := by
  intro B
  exact (hcolor (physicalFace z B)).trans (physicalFace_arity z B)

/-- Keep the actual complementary environment and replace active variables
by one fallback color of the target rank. -/
def frozenColoring (A : ProperCoordinate r) (y : Outside A.val → Fin n)
    (fallback : K) (color : ActualFace r n → K) (s : ActualFace r n) : K :=
  if s.val ∈ activeFaces A.val y then fallback else color s

theorem frozenColoring_wellTyped (A : ProperCoordinate r)
    (y : Outside A.val → Fin n) (fallback : K)
    (hfallback : colorType fallback = coordinateArity A)
    (color : ActualFace r n → K)
    (hcolor : WellTyped (@actualFaceArity r n) colorType color) :
    WellTyped (@actualFaceArity r n) colorType (frozenColoring A y fallback color) := by
  intro s
  by_cases hs : s.val ∈ activeFaces A.val y
  · have harity : actualFaceArity s = coordinateArity A := by
      apply Fin.ext
      exact ((mem_activeFaces A.val y s.val).mp hs).1
    simpa only [frozenColoring, ite_eq_left hs] using hfallback.trans harity.symm
  · simpa only [frozenColoring, ite_eq_right hs] using hcolor s

theorem frozen_other_eq (A B : ProperCoordinate r) (hBA : B ≠ A)
    (y : Outside A.val → Fin n) (x : A.val → Fin n)
    (hinj : Function.Injective (joinFace A.val y x))
    (fallback : K) (color : ActualFace r n → K) :
    facePattern (frozenColoring A y fallback color) (joinedEmbedding A.val y x hinj) B =
      facePattern color (joinedEmbedding A.val y x hinj) B := by
  exact ite_eq_right (physical_other_not_mem_activeFaces A B hBA y x hinj)

/-- Updating one actual face variable changes exactly its own coordinate in
the complete pattern; different ranks remain different actual variables. -/
theorem facePattern_update (color : ActualFace r n → K) (z : Fin r ↪ Fin n)
    (A : ProperCoordinate r) (c : K) :
    facePattern (Function.update color (physicalFace z A) c) z =
      Function.update (facePattern color z) A c := by
  funext B
  by_cases hBA : B = A
  · subst B
    simp only [facePattern, Function.update_self]
  · have hface : physicalFace z B ≠ physicalFace z A :=
      fun h => hBA (physicalFace_injective z h)
    simp only [facePattern, Function.update_of_ne hface, Function.update_of_ne hBA]

/-- The actual frozen physical coloring, with the target variable restored to
a candidate color, gives exactly the corresponding one-coordinate update. -/
theorem physical_update_frozen_eq (A : ProperCoordinate r)
    (y : Outside A.val → Fin n) (x : A.val → Fin n)
    (hinj : Function.Injective (joinFace A.val y x))
    (fallback c : K) (color : ActualFace r n → K) :
    facePattern
      (Function.update (frozenColoring A y fallback color)
        (physicalFace (joinedEmbedding A.val y x hinj) A) c)
      (joinedEmbedding A.val y x hinj) =
        Function.update (facePattern color (joinedEmbedding A.val y x hinj)) A c := by
  rw [facePattern_update]
  funext B
  by_cases hBA : B = A
  · subst B
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hBA]
    exact frozen_other_eq A B hBA y x hinj fallback color

/-- Both the global face coloring and its updated edge pattern retain their
types. This includes all proper nonempty ranks, in particular singleton faces. -/
theorem typed_physical_update_frozen (A : ProperCoordinate r)
    (y : Outside A.val → Fin n) (x : A.val → Fin n)
    (hinj : Function.Injective (joinFace A.val y x))
    (fallback c : K) (hfallback : colorType fallback = coordinateArity A)
    (hc : colorType c = coordinateArity A) (color : ActualFace r n → K)
    (hcolor : WellTyped (@actualFaceArity r n) colorType color) :
    WellTyped (@actualFaceArity r n) colorType
      (Function.update (frozenColoring A y fallback color)
        (physicalFace (joinedEmbedding A.val y x hinj) A) c) ∧
    facePattern
      (Function.update (frozenColoring A y fallback color)
        (physicalFace (joinedEmbedding A.val y x hinj) A) c)
      (joinedEmbedding A.val y x hinj) =
        Function.update (facePattern color (joinedEmbedding A.val y x hinj)) A c := by
  refine ⟨?_, physical_update_frozen_eq A y x hinj fallback c color⟩
  intro s
  by_cases hs : s = physicalFace (joinedEmbedding A.val y x hinj) A
  · subst s
    simpa only [Function.update_self, physicalFace_arity] using hc
  · simpa only [Function.update_of_ne hs] using
      frozenColoring_wellTyped A y fallback hfallback color hcolor s

end

end GeneralUniformTuran.MixedRankGeometry
