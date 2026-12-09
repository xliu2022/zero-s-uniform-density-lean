module

public import GeneralUniformTuran.MixedRankAlphabet
public import GeneralUniformTuran.PaletteCopyTransfer

/-!
# Actual hosts from mixed-rank finite palettes

The independent physical variables are all subsets of the vertex set. An edge
is retained precisely when the colors of its proper nonempty faces, read in
increasing vertex order, form an allowed tuple. Decoding the common alphabet
supplies one original typed color to each actual face.
-/

@[expose] public section

namespace GeneralUniformTuran.MixedRankHost

open UniformTuran
open scoped Classical
noncomputable section

variable {r n : ℕ} {C : Type*} [Fintype C] [Nonempty C]

/-- A complete pattern on arbitrary tuples; invalid tuples can later receive
zero weight in the counting argument. -/
def pattern (color : Finset (Fin n) → C) (x : Fin r → Fin n) :
    ProperCoordinate r → C := fun A => color (A.val.image x)

/-- The unordered physical face occupying the given edge positions. -/
def edgeFaces (e : Finset (Fin n)) (he : e.card = r) :
    ProperCoordinate r ↪ Finset (Fin n) where
  toFun A := A.val.map (e.orderEmbOfFin he).toEmbedding
  inj' _ _ h := Subtype.ext (Finset.map_injective _ h)

/-- The actual hypergraph determined by the complete face-color rules. -/
def graph (P : FinitePalette (ProperCoordinate r) C)
    (color : Finset (Fin n) → C) : UHypergraph r (Fin n) where
  edges := Finset.univ.filter fun e =>
    if he : e.card = r then (fun A => color (edgeFaces e he A)) ∈ P.tuples else False
  uniform e he := by
    by_cases hc : e.card = r
    · exact hc
    · have h := (Finset.mem_filter.mp he).2
      simp only [hc, dite_false] at h

theorem mem_graph (P : FinitePalette (ProperCoordinate r) C)
    (color : Finset (Fin n) → C) (e : Finset (Fin n)) :
    e ∈ (graph P color).edges ↔
      ∃ he : e.card = r, (fun A => color (edgeFaces e he A)) ∈ P.tuples := by
  by_cases he : e.card = r <;> simp [graph, he]

theorem mem_graph_of_card (P : FinitePalette (ProperCoordinate r) C)
    (color : Finset (Fin n) → C) (e : Finset (Fin n)) (he : e.card = r) :
    e ∈ (graph P color).edges ↔ (fun A => color (edgeFaces e he A)) ∈ P.tuples := by
  rw [mem_graph]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨he, h⟩

theorem edgeFaces_mem (e : Finset (Fin n)) (he : e.card = r)
    (A : ProperCoordinate r) : edgeFaces e he A ⊆ e := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
  exact e.orderEmbOfFin_mem he i

theorem edgeFaces_card (e : Finset (Fin n)) (he : e.card = r)
    (A : ProperCoordinate r) : (edgeFaces e he A).card = A.val.card := by
  exact Finset.card_map _

omit [Fintype C] [Nonempty C] in
/-- Reading an increasing edge enumeration agrees with `pattern`. -/
theorem edgeFaces_pattern (color : Finset (Fin n) → C)
    (e : Finset (Fin n)) (he : e.card = r) :
    (fun A => color (edgeFaces e he A)) = pattern color (e.orderEmbOfFin he) := by
  funext A
  change color (A.val.map (e.orderEmbOfFin he).toEmbedding) =
    color (A.val.image (e.orderEmbOfFin he))
  exact congrArg color (Finset.map_eq_image _ _)

/-- On any increasing tuple, host membership is exactly palette acceptance. -/
theorem mem_graph_tupleImage_of_strictMono
    (P : FinitePalette (ProperCoordinate r) C) (color : Finset (Fin n) → C)
    (x : Fin r ↪ Fin n) (hx : StrictMono x) :
    tupleImage x ∈ (graph P color).edges ↔ pattern color x ∈ P.tuples := by
  rw [mem_graph_of_card P color (tupleImage x) (tupleImage_card x), edgeFaces_pattern]
  have heq := Finset.orderEmbOfFin_unique (tupleImage_card x)
    (fun i => mem_tupleImage.mpr ⟨i, rfl⟩) hx
  rw [← heq]

/-- Every graph built from the common encoding admits the original typed
palette, with one consistent color per actual face. -/
theorem graph_admits (P : FiniteFacePalette r)
    (color : Finset (Fin n) → MixedRankAlphabet.Alphabet P) :
    (faceArray (graph (MixedRankAlphabet.finitePalette P) color)).Admits P.palette := by
  let H := graph (MixedRankAlphabet.finitePalette P) color
  let χ := MixedRankAlphabet.decodeColoring P (fun A : ActualFace r n => color A.val)
  refine ⟨χ, MixedRankAlphabet.decodeColoring_wellTyped P _, ?_⟩
  intro e
  have he := (mem_graph_of_card (MixedRankAlphabet.finitePalette P) color
    e.val (H.uniform e.val e.property)).mp e.property
  have hallowed := (MixedRankAlphabet.mem_finitePalette P _).mp he
  have heq : (fun A => χ (orderedFace H e A)) =
      MixedRankAlphabet.decodeTuple P
        (fun A => color (edgeFaces e.val (H.uniform e.val e.property) A)) := by
    funext A
    change (color (orderedFace H e A).val (actualFaceArity (orderedFace H e A))).val =
      (color (orderedFace H e A).val (coordinateArity A)).val
    exact congrArg (fun t => (color (orderedFace H e A).val t).val)
      (orderedFace_arity H e A)
  change (fun A => χ (orderedFace H e A)) ∈ P.palette.allowed
  rw [heq]
  exact hallowed

/-- A common-alphabet realization of an obstruction is an ordinary forbidden-
free hypergraph, without an order restriction on the forbidden copy. -/
theorem graph_isFree (P : FiniteFacePalette r) {m : ℕ}
    (F : UHypergraph r (Fin m))
    (hexcludes : ∀ σ : Equiv.Perm (Fin m),
      ¬ (faceArray (F.map σ.toEmbedding)).Admits P.palette)
    (color : Finset (Fin n) → MixedRankAlphabet.Alphabet P) :
    UHypergraph.IsFree F (graph (MixedRankAlphabet.finitePalette P) color) :=
  PaletteCopyTransfer.isFree_of_forbids_all_orders P.palette hexcludes (graph_admits P color)

end
end GeneralUniformTuran.MixedRankHost
