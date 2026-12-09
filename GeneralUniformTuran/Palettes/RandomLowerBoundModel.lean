/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.Weights
public import UniformTuran.PaletteLipschitz
public import UniformTuran.Probability.DisjointCoordinates

/-!
# The independent face-color model for an arbitrary finite palette

The host contains exactly those edges whose colors, read in increasing vertex
order, form an allowed palette tuple. The colors may repeat, and their common
law may have arbitrary real probability weights, including zeros.

The finite-law and face-extension estimates are reused from
`uniform-turan-zero-density-lean` at
`8d5cee317e7b805956f8c64131c1c38ebb0ad344`. Unlike that repository's fixed
position palette, this construction retains every tuple of the given palette.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette.RandomModel

open UniformTuran UniformTuran.Probability
open scoped BigOperators

noncomputable section

variable {r q : ℕ} {C V : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
variable [Fintype V] [LinearOrder V]

/-- An ordered edge identifies each position-face with a distinct actual face. -/
def edgeFaces (e : Finset V) (he : e.card = r) : Face q (Fin r) ↪ Finset V where
  toFun A := A.val.map (e.orderEmbOfFin he).toEmbedding
  inj' _ _ h := Subtype.ext (Finset.map_injective _ h)

omit [Fintype V] in
theorem edgeFaces_mem (e : Finset V) (he : e.card = r) (A : Face q (Fin r)) :
    edgeFaces e he A ∈ e.powersetCard q := by
  apply Finset.mem_powersetCard.mpr
  constructor
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
    exact e.orderEmbOfFin_mem he i
  · change (A.val.map (e.orderEmbOfFin he).toEmbedding).card = q
    simpa using A.property

/-- The actual host obtained from independently colored faces. Coordinates
other than `q`-sets are allowed in `color` but are never inspected. -/
def graph (P : FacePalette r q C) (color : Finset V → C) : UHypergraph r V where
  edges := Finset.univ.filter fun e =>
    if he : e.card = r then (fun A => color (edgeFaces e he A)) ∈ P.tuples else False
  uniform e he := by
    by_cases hc : e.card = r
    · exact hc
    · have h := (Finset.mem_filter.mp he).2
      simp only [hc, ↓reduceDIte] at h

theorem mem_graph (P : FacePalette r q C) (color : Finset V → C) (e : Finset V) :
    e ∈ (graph P color).edges ↔
      ∃ he : e.card = r, (fun A => color (edgeFaces e he A)) ∈ P.tuples := by
  by_cases he : e.card = r <;> simp [graph, he]

theorem mem_graph_of_card (P : FacePalette r q C) (color : Finset V → C)
    (e : Finset V) (he : e.card = r) :
    e ∈ (graph P color).edges ↔ (fun A => color (edgeFaces e he A)) ∈ P.tuples := by
  rw [mem_graph]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨he, h⟩

theorem graph_mem_congr (P : FacePalette r q C) {color color' : Finset V → C}
    (e : Finset V) (h : ∀ s ∈ e.powersetCard q, color s = color' s) :
    e ∈ (graph P color).edges ↔ e ∈ (graph P color').edges := by
  simp only [mem_graph]
  apply exists_congr
  intro he
  have htuple : (fun A => color (edgeFaces e he A)) =
      (fun A => color' (edgeFaces e he A)) :=
    funext (fun A => h _ (edgeFaces_mem e he A))
  rw [htuple]

/-- The model is genuinely colorable in the manuscript's definition. -/
theorem graph_colorable {n : ℕ} (P : FacePalette r q C)
    (color : Finset (Fin n) → C) : Colorable P (graph P color) := by
  let order : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  refine ⟨order, (fun A => color A.val), ?_⟩
  intro x hx he
  have hcard : (tupleImage x).card = r := tupleImage_card x
  have hmono : StrictMono (fun i => x i) := hx
  have hfun := Finset.orderEmbOfFin_unique hcard
    (fun i => mem_tupleImage.mpr ⟨i, rfl⟩) hmono
  have hx' : x = ((tupleImage x).orderEmbOfFin hcard).toEmbedding :=
    Function.Embedding.ext (fun i => congrFun hfun i)
  have h := (mem_graph_of_card P color (tupleImage x) hcard).mp he
  convert h using 1
  funext A
  change color (A.val.map x) = color (A.val.map ((tupleImage x).orderEmbOfFin hcard).toEmbedding)
  exact congrArg (fun f : Fin r ↪ Fin n => color (A.val.map f)) hx'

theorem graph_familyFree {n : ℕ} (P : FacePalette r q C)
    (color : Finset (Fin n) → C) : FamilyFree (canonicalFamily P) (graph P color) :=
  (familyFree_canonicalFamily_iff P _).mpr (graph_colorable P color)

/-- Regard a probability weighting as the upstream finite-law object. -/
def colorLaw (w : C → ℝ) (hw : IsProbabilityWeight w) : FinLaw C :=
  ⟨w, hw.1, hw.2⟩

/-- Every finite subset is independently assigned the same color law. -/
def coloringLaw (w : C → ℝ) (hw : IsProbabilityWeight w) : FinLaw (Finset V → C) :=
  FinLaw.pi (fun _ => colorLaw w hw)

/-- A fixed edge has exactly the palette polynomial as its retention probability. -/
theorem edge_probability (P : FacePalette r q C) (w : C → ℝ)
    (hw : IsProbabilityWeight w) (e : Finset V) (he : e.card = r) :
    (coloringLaw (V := V) w hw).expect
      (fun color => if e ∈ (graph P color).edges then (1 : ℝ) else 0) =
        weightedValue P w := by
  calc
    _ = (coloringLaw (V := V) w hw).expect
        (fun color => if (fun A => color (edgeFaces e he A)) ∈ P.tuples then (1 : ℝ) else 0) := by
      apply FinLaw.expect_congr
      intro color
      simp only [mem_graph_of_card P color e he]
    _ = (FinLaw.pi (fun _ : Face q (Fin r) => colorLaw w hw)).expect
        (fun t => if t ∈ P.tuples then (1 : ℝ) else 0) :=
      FinLaw.expect_pi_reindex_injective (fun _ : Finset V => colorLaw w hw) (edgeFaces e he)
        (fun t => if t ∈ P.tuples then (1 : ℝ) else 0)
    _ = weightedValue P w := by
      simp [FinLaw.expect, FinLaw.pi, colorLaw, weightedValue, mul_ite]

/-- The number of retained edges in any prescribed finite collection. -/
def retainedCount (P : FacePalette r q C) (tests : Finset (Finset V))
    (color : Finset V → C) : ℝ :=
  ((tests.filter (fun e => e ∈ (graph P color).edges)).card : ℝ)

theorem retainedCount_eq_sum (P : FacePalette r q C) (tests : Finset (Finset V))
    (color : Finset V → C) :
    retainedCount P tests color =
      ∑ e ∈ tests, if e ∈ (graph P color).edges then (1 : ℝ) else 0 := by
  simp only [retainedCount, Finset.sum_boole]

theorem expected_count (P : FacePalette r q C) (w : C → ℝ)
    (hw : IsProbabilityWeight w) (tests : Finset (Finset V))
    (htests : ∀ e ∈ tests, e.card = r) :
    (coloringLaw (V := V) w hw).expect (retainedCount P tests) =
      weightedValue P w * tests.card := by
  calc
    _ = (coloringLaw (V := V) w hw).expect
        (fun color => ∑ e ∈ tests, if e ∈ (graph P color).edges then (1 : ℝ) else 0) :=
      FinLaw.expect_congr _ (retainedCount_eq_sum P tests)
    _ = ∑ e ∈ tests, (coloringLaw (V := V) w hw).expect
        (fun color => if e ∈ (graph P color).edges then (1 : ℝ) else 0) :=
      FinLaw.expect_finset_sum _ tests _
    _ = ∑ _e ∈ tests, weightedValue P w := by
      apply Finset.sum_congr rfl
      intro e he
      exact edge_probability P w hw e (htests e he)
    _ = _ := by simp [mul_comm]

theorem retainedCount_change_le_affected (P : FacePalette r q C)
    (tests : Finset (Finset V)) (s : Finset V) (color color' : Finset V → C)
    (h : ∀ t, t ≠ s → color t = color' t) :
    |retainedCount P tests color - retainedCount P tests color'| ≤
      ((tests.filter (fun e => s ∈ e.powersetCard q)).card : ℝ) := by
  have hpoint (e : Finset V) :
      |(if e ∈ (graph P color).edges then (1 : ℝ) else 0) -
        (if e ∈ (graph P color').edges then (1 : ℝ) else 0)| ≤
          if s ∈ e.powersetCard q then (1 : ℝ) else 0 := by
    by_cases hs : s ∈ e.powersetCard q
    · simp only [hs, ↓reduceIte]
      split_ifs <;> norm_num
    · have heq := graph_mem_congr P e (fun t ht => h t (by
        intro hts
        exact hs (hts ▸ ht)))
      simp only [hs, ↓reduceIte, heq, sub_self, abs_zero, le_refl]
  calc
    _ = |∑ e ∈ tests, ((if e ∈ (graph P color).edges then (1 : ℝ) else 0) -
          (if e ∈ (graph P color').edges then (1 : ℝ) else 0))| := by
      rw [retainedCount_eq_sum, retainedCount_eq_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ e ∈ tests, |(if e ∈ (graph P color).edges then (1 : ℝ) else 0) -
          (if e ∈ (graph P color').edges then (1 : ℝ) else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ tests, if s ∈ e.powersetCard q then (1 : ℝ) else 0 :=
      Finset.sum_le_sum (fun e _ => hpoint e)
    _ = _ := by simp only [Finset.sum_boole]

theorem retainedCount_boundedDifferences (P : FacePalette r q C)
    (tests : Finset (Finset V)) (htests : ∀ e ∈ tests, e.card = r) :
    FinLaw.BoundedDifferences (retainedCount P tests) (paletteChangeBound V r q) := by
  intro s color color' h
  apply (retainedCount_change_le_affected P tests s color color' h).trans
  by_cases hs : s.card = q
  · simp only [paletteChangeBound, hs, ↓reduceIte]
    exact_mod_cast card_face_extensions_le tests htests s hs
  · have he (e : Finset V) : ¬ s ∈ e.powersetCard q :=
      fun hse => hs (Finset.mem_powersetCard.mp hse).2
    simp [paletteChangeBound, hs, he]

end
end GeneralUniformTuran.FinitePalette.RandomModel
