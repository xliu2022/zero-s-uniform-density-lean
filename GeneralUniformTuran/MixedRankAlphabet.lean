module

public import GeneralUniformTuran.FacePaletteObstruction
public import GeneralUniformTuran.FinitePalette
public import GeneralUniformTuran.MixedRankGeometry
public import GeneralUniformTuran.Palettes.Finite

/-!
# A common alphabet for colors of every face rank

At each physical face we may independently sample one redundant tuple containing
one color of every rank, and read only the entry at the face's actual rank.
This converts a finite typed palette into a finite nonempty common alphabet
without identifying different actual faces or weakening positive completion.
-/

@[expose] public section

namespace GeneralUniformTuran.MixedRankAlphabet

open scoped Classical
noncomputable section

variable {r n : ℕ}

/-- The original colors of one rank. -/
abbrev Fiber (P : FiniteFacePalette r) (t : Fin r) :=
  {c : P.Color // P.colorType c = t}

instance fiberNonempty (P : FiniteFacePalette r) (t : Fin r) : Nonempty (Fiber P t) := by
  obtain ⟨c, hc⟩ := P.colors_surjective t
  exact ⟨c, hc⟩

/-- One redundant color contains a color of every rank. -/
abbrev Alphabet (P : FiniteFacePalette r) := ∀ t : Fin r, Fiber P t

instance alphabetNonempty (P : FiniteFacePalette r) : Nonempty (Alphabet P) :=
  inferInstance

/-- Read the component corresponding to each coordinate face. -/
def decodeTuple (P : FiniteFacePalette r) (a : ProperCoordinate r → Alphabet P) :
    ProperCoordinate r → P.Color :=
  fun A => (a A (coordinateArity A)).val

theorem decodeTuple_wellTyped (P : FiniteFacePalette r)
    (a : ProperCoordinate r → Alphabet P) :
    WellTyped (@coordinateArity r) P.colorType (decodeTuple P a) :=
  fun A => (a A (coordinateArity A)).property

/-- Insert a given typed color into an otherwise fixed redundant color. -/
def encodeColor (P : FiniteFacePalette r) (t : Fin r) (c : P.Color)
    (hc : P.colorType c = t) : Alphabet P :=
  fun s => if hs : s = t then ⟨c, hc.trans hs.symm⟩ else Classical.choice (fiberNonempty P s)

@[simp] theorem encodeColor_read (P : FiniteFacePalette r) (t : Fin r)
    (c : P.Color) (hc : P.colorType c = t) :
    (encodeColor P t c hc t).val = c := by
  simp only [encodeColor, dite_true]

/-- The same allowed relation expressed over a single finite alphabet. -/
def commonPalette (P : FiniteFacePalette r) :
    TypedPalette (fun _ : ProperCoordinate r => ()) (fun _ : Alphabet P => ()) where
  allowed := {a | decodeTuple P a ∈ P.palette.allowed}
  wellTyped _ _ _ := rfl

@[simp] theorem mem_commonPalette (P : FiniteFacePalette r)
    (a : ProperCoordinate r → Alphabet P) :
    a ∈ (commonPalette P).allowed ↔ decodeTuple P a ∈ P.palette.allowed := Iff.rfl

/-- A typed completion can be lifted while preserving every redundant input
color, not merely its one visible component. -/
theorem exists_common_completion (P : FiniteFacePalette r)
    (I : Finset (ProperCoordinate r)) (a : ProperCoordinate r → Alphabet P)
    (b : ProperCoordinate r → P.Color) (hb : b ∈ P.palette.allowed)
    (heq : ∀ A ∈ I, b A = decodeTuple P a A) :
    ∃ c ∈ (commonPalette P).allowed, ∀ A ∈ I, c A = a A := by
  let c : ProperCoordinate r → Alphabet P := fun A =>
    if A ∈ I then a A else encodeColor P (coordinateArity A) (b A) (P.palette.wellTyped b hb A)
  have hdecode : decodeTuple P c = b := by
    funext A
    by_cases hA : A ∈ I
    · simpa only [decodeTuple, c, ite_eq_left hA] using (heq A hA).symm
    · simp only [decodeTuple, c, ite_eq_right hA, encodeColor_read]
  refine ⟨c, ?_, ?_⟩
  · change decodeTuple P c ∈ P.palette.allowed
    rw [hdecode]
    exact hb
  · intro A hA
    simp only [c, ite_eq_left hA]

/-- Positive completion survives passage to the redundant common alphabet. -/
theorem commonPalette_positive (P : FiniteFacePalette r)
    (masks : Set (Finset (ProperCoordinate r)))
    (hP : P.palette.HasPositiveCompletion masks) :
    (commonPalette P).HasPositiveCompletion masks := by
  intro I hI a _
  obtain ⟨b, hb, heq⟩ := hP I hI (decodeTuple P a) (decodeTuple_wellTyped P a)
  exact exists_common_completion P I a b hb heq

theorem commonColorType_surjective (P : FiniteFacePalette r) :
    Function.Surjective (fun _ : Alphabet P => ()) := by
  intro t
  exact ⟨Classical.choice (alphabetNonempty P), Subsingleton.elim _ _⟩

/-- One positive numerical completion bound works for every mask and every
input over the common alphabet. -/
theorem commonPalette_uniform_fraction (P : FiniteFacePalette r)
    (masks : Set (Finset (ProperCoordinate r)))
    (hP : P.palette.HasPositiveCompletion masks) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ I ∈ masks,
      ∀ a : TypedInput (fun _ : ProperCoordinate r => ()) (fun _ : Alphabet P => ()) I,
        δ ≤ (commonPalette P).completionFraction a := by
  exact ((commonPalette P).hasPositiveCompletion_iff_uniform_fraction masks
    (commonColorType_surjective P)).mp (commonPalette_positive P masks hP)

/-- The common alphabet in the uploaded survey's finite-palette interface. -/
def finitePalette (P : FiniteFacePalette r) :
    GeneralUniformTuran.FinitePalette (ProperCoordinate r) (Alphabet P) where
  tuples := Finset.univ.filter fun a => decodeTuple P a ∈ P.palette.allowed

@[simp] theorem mem_finitePalette (P : FiniteFacePalette r)
    (a : ProperCoordinate r → Alphabet P) :
    a ∈ (finitePalette P).tuples ↔ decodeTuple P a ∈ P.palette.allowed := by
  simp only [finitePalette, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The exact extension interface for conditional completion counting. -/
theorem finitePalette_completion (P : FiniteFacePalette r)
    (masks : Set (Finset (ProperCoordinate r)))
    (hP : P.palette.HasPositiveCompletion masks)
    (I : Finset (ProperCoordinate r)) (hI : I ∈ masks)
    (a : ProperCoordinate r → Alphabet P) :
    ∃ b ∈ (finitePalette P).tuples, ∀ A ∈ I, b A = a A := by
  obtain ⟨b, hb, heq⟩ := commonPalette_positive P masks hP I hI a (fun _ => rfl)
  exact ⟨b, (mem_finitePalette P b).mpr hb, heq⟩

/-- Read the rank-appropriate entry at each actual unordered face. -/
def decodeColoring (P : FiniteFacePalette r) (color : ActualFace r n → Alphabet P) :
    ActualFace r n → P.Color :=
  fun A => (color A (actualFaceArity A)).val

theorem decodeColoring_wellTyped (P : FiniteFacePalette r)
    (color : ActualFace r n → Alphabet P) :
    WellTyped (@actualFaceArity r n) P.colorType (decodeColoring P color) :=
  fun A => (color A (actualFaceArity A)).property

/-- Decoding commutes with reading the faces of an injective tuple. -/
theorem decodeColoring_facePattern (P : FiniteFacePalette r)
    (color : ActualFace r n → Alphabet P) (z : Fin r ↪ Fin n) :
    MixedRankGeometry.facePattern (decodeColoring P color) z =
      decodeTuple P (MixedRankGeometry.facePattern color z) := by
  funext A
  change (color (MixedRankGeometry.physicalFace z A)
    (actualFaceArity (MixedRankGeometry.physicalFace z A))).val =
    (color (MixedRankGeometry.physicalFace z A) (coordinateArity A)).val
  exact congrArg (fun t => (color (MixedRankGeometry.physicalFace z A) t).val)
    (MixedRankGeometry.physicalFace_arity z A)

end
end GeneralUniformTuran.MixedRankAlphabet
