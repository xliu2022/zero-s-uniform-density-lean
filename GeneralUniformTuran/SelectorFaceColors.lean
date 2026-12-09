/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.SelectorOrder

/-!
# Face colors in the consecutive-position selector

The host coloring is constructed from the original coloring. For a face using
distinct parts, take the first coordinate whose projected color differs from
the prescribed edge-type color, or that prescribed color if none differs.
For a face with a repeated part, take the first coordinate whose projection
does not collapse vertices, or a fixed default if every coordinate collapses.

Every combinatorial-line embedding preserves every original face color. This
includes singleton faces and faces with repeated parts. The hypotheses only
specify the common colors of faces inside original edges; color preservation
by the embedding is proved from the construction.
-/

@[expose] public section

namespace GeneralUniformTuran.ConsecutiveSelector

open Finset Combinatorics UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

variable {r m : ℕ} {A C : Type*} {V : Fin r → Type*}

/-- The color at the first qualifying coordinate, or the specified default. -/
def firstColor (test : Fin m → Prop) (value : Fin m → C) (fallback : C) : C :=
  if h : (Finset.univ.filter test).Nonempty then
    value ((Finset.univ.filter test).min' h)
  else fallback

theorem firstColor_eq_of_no_match (test : Fin m → Prop) (value : Fin m → C)
    (fallback : C) (h : ∀ j, ¬test j) : firstColor test value fallback = fallback := by
  have hne : ¬(Finset.univ.filter test).Nonempty := by
    rintro ⟨j, hj⟩
    exact h j (Finset.mem_filter.mp hj).2
  simp [firstColor, hne]

theorem firstColor_eq_of_matches (test : Fin m → Prop) (value : Fin m → C)
    (fallback target : C) (hex : ∃ j, test j)
    (hvalue : ∀ j, test j → value j = target) :
    firstColor test value fallback = target := by
  have hne : (Finset.univ.filter test).Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  simp only [firstColor, dite_eq_left hne]
  apply hvalue
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- If every coordinate has either the base color or the target color, and
some coordinate has the target color, the first different-color rule recovers
the target. This also covers the case where target and base coincide. -/
theorem firstDifferentColor_eq (value : Fin m → C) (base target : C)
    (hvalue : ∀ j, value j = base ∨ value j = target)
    (hex : ∃ j, value j = target) :
    firstColor (fun j => value j ≠ base) value base = target := by
  by_cases h : target = base
  · subst target
    apply firstColor_eq_of_no_match
    intro j
    rcases hvalue j with hj | hj <;> simp [hj]
  · apply firstColor_eq_of_matches
    · obtain ⟨j, hj⟩ := hex
      exact ⟨j, hj ▸ h⟩
    · intro j hj
      exact (hvalue j).resolve_left hj

/-- The set of vertex parts met by a face. -/
def faceParts {W : Fin r → Type*} (F : Finset (Σ i, W i)) : Finset (Fin r) :=
  F.image Sigma.fst

/-- A face is transversal when its vertices lie in distinct parts. -/
def IsTransversal {W : Fin r → Type*} (F : Finset (Σ i, W i)) : Prop :=
  (faceParts F).card = F.card

/-- Projection from the host word powers to one coordinate of the source. -/
def coordinateProjection (j : Fin m) (v : Σ i, Fin m → V i) : Σ i, V i :=
  ⟨v.fst, v.snd j⟩

/-- The projected finite set; its cardinality may drop when vertices collide. -/
def projectedFace (F : Finset (Σ i, Fin m → V i)) (j : Fin m) :
    Finset (Σ i, V i) := F.image (coordinateProjection j)

/-- The face at a specified set of parts of one source edge. -/
def edgeFace (x : A → ∀ i, V i) (a : A) (I : Finset (Fin r)) :
    Finset (Σ i, V i) :=
  I.map ⟨fun i => ⟨i, x a i⟩, fun _ _ h => congrArg Sigma.fst h⟩

@[simp] theorem card_edgeFace (x : A → ∀ i, V i) (a : A)
    (I : Finset (Fin r)) : (edgeFace x a I).card = I.card := by
  simp [edgeFace]

@[simp] theorem faceParts_edgeFace (x : A → ∀ i, V i) (a : A)
    (I : Finset (Fin r)) : faceParts (edgeFace x a I) = I := by
  simp only [faceParts, edgeFace, Finset.map_eq_image, Finset.image_image]
  exact Finset.image_id

/-- A face of a word edge at the prescribed vertex parts. -/
def wordFace (x : A → ∀ i, V i) (w : Fin m → A) (I : Finset (Fin r)) :
    Finset (Σ i, Fin m → V i) := edgeFace (wordVertices x) w I

@[simp] theorem card_wordFace (x : A → ∀ i, V i) (w : Fin m → A)
    (I : Finset (Fin r)) : (wordFace x w I).card = I.card := card_edgeFace _ _ _

@[simp] theorem faceParts_wordFace (x : A → ∀ i, V i) (w : Fin m → A)
    (I : Finset (Fin r)) : faceParts (wordFace x w I) = I := faceParts_edgeFace _ _ _

theorem projectedFace_wordFace (x : A → ∀ i, V i) (w : Fin m → A)
    (I : Finset (Fin r)) (j : Fin m) :
    projectedFace (wordFace x w I) j = edgeFace x (w j) I := by
  simp only [projectedFace, wordFace, edgeFace, Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro i _
  rfl

/-- The host rule on one arity. Total color maps let different arities use
different color types without casts; only faces of the specified arity are
used in the preservation theorem. -/
def liftedFaceColor (color : Finset (Σ i, V i) → C)
    (base : Finset (Fin r) → C) (fallback : C)
    (F : Finset (Σ i, Fin m → V i)) : C :=
  if IsTransversal F then
    firstColor (fun j => color (projectedFace F j) ≠ base (faceParts F))
      (fun j => color (projectedFace F j)) (base (faceParts F))
  else
    firstColor (fun j => (projectedFace F j).card = F.card)
      (fun j => color (projectedFace F j)) fallback

/-- Every coordinate face of every word edge has the prescribed type color. -/
theorem liftedFaceColor_wordFace (x : A → ∀ i, V i)
    (color : Finset (Σ i, V i) → C) (base : Finset (Fin r) → C)
    (fallback : C) (q : ℕ)
    (hedge : ∀ a I, I.card = q → color (edgeFace x a I) = base I)
    (w : Fin m → A) (I : Finset (Fin r)) (hI : I.card = q) :
    liftedFaceColor color base fallback (wordFace x w I) = base I := by
  have htrans : IsTransversal (wordFace x w I) := by simp [IsTransversal]
  rw [liftedFaceColor, ite_eq_left htrans, faceParts_wordFace]
  apply firstColor_eq_of_no_match
  intro j
  rw [projectedFace_wordFace, hedge (w j) I hI]
  exact fun h => h rfl

@[simp] theorem faceParts_map_line (x : A → ∀ i, V i)
    (l : Line A (Fin m)) (F : Finset (Σ i, V i)) :
    faceParts (F.map (lineVertexEmbedding x l)) = faceParts F := by
  simp only [faceParts, Finset.map_eq_image, Finset.image_image]
  rfl

@[simp] theorem isTransversal_map_line (x : A → ∀ i, V i)
    (l : Line A (Fin m)) (F : Finset (Σ i, V i)) :
    IsTransversal (F.map (lineVertexEmbedding x l)) ↔ IsTransversal F := by
  simp [IsTransversal]

theorem projectedFace_map_line_variable (x : A → ∀ i, V i)
    (l : Line A (Fin m)) (F : Finset (Σ i, V i))
    (j : Fin m) (hj : l.idxFun j = none) :
    projectedFace (F.map (lineVertexEmbedding x l)) j = F := by
  simp only [projectedFace, Finset.map_eq_image, Finset.image_image]
  calc
    _ = F.image id := by
      apply Finset.image_congr
      intro v _
      obtain ⟨i, v⟩ := v
      change (⟨i, (l.idxFun j).elim v (fun a => x a i)⟩ : Σ i, V i) = ⟨i, v⟩
      simp [hj]
    _ = F := Finset.image_id

theorem projectedFace_map_line_fixed (x : A → ∀ i, V i)
    (l : Line A (Fin m)) (F : Finset (Σ i, V i))
    (j : Fin m) (a : A) (hj : l.idxFun j = some a) :
    projectedFace (F.map (lineVertexEmbedding x l)) j = edgeFace x a (faceParts F) := by
  simp only [projectedFace, faceParts, edgeFace, Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro v _
  obtain ⟨i, v⟩ := v
  change (⟨i, (l.idxFun j).elim v (fun a => x a i)⟩ : Σ i, V i) = ⟨i, x a i⟩
  simp [hj]

/-- The manuscript's actual coloring rule preserves all faces of a chosen
arity. There is no assumption that the line embedding preserves colors. -/
theorem liftedFaceColor_map_line (x : A → ∀ i, V i) (l : Line A (Fin m))
    (color : Finset (Σ i, V i) → C) (base : Finset (Fin r) → C)
    (fallback : C) (q : ℕ)
    (hedge : ∀ a I, I.card = q → color (edgeFace x a I) = base I)
    (F : Finset (Σ i, V i)) (hF : F.card = q) :
    liftedFaceColor color base fallback (F.map (lineVertexEmbedding x l)) = color F := by
  obtain ⟨j₀, hj₀⟩ := l.proper
  by_cases htrans : IsTransversal F
  · simp only [liftedFaceColor, isTransversal_map_line, htrans, ite_true, faceParts_map_line]
    apply firstDifferentColor_eq
    · intro j
      cases hj : l.idxFun j with
      | none =>
        right
        rw [projectedFace_map_line_variable x l F j hj]
      | some a =>
        left
        rw [projectedFace_map_line_fixed x l F j a hj]
        exact hedge a _ (htrans.trans hF)
    · exact ⟨j₀, congrArg color (projectedFace_map_line_variable x l F j₀ hj₀)⟩
  · simp only [liftedFaceColor, isTransversal_map_line, htrans, ite_false]
    apply firstColor_eq_of_matches
    · refine ⟨j₀, ?_⟩
      rw [projectedFace_map_line_variable x l F j₀ hj₀, Finset.card_map]
    · intro j hj
      cases hcoord : l.idxFun j with
      | none => rw [projectedFace_map_line_variable x l F j hcoord]
      | some a =>
        rw [projectedFace_map_line_fixed x l F j a hcoord, card_edgeFace,
          Finset.card_map] at hj
        exact False.elim (htrans hj)

/-- The singleton case is included in the same construction. -/
theorem liftedFaceColor_singleton (x : A → ∀ i, V i) (l : Line A (Fin m))
    (color : Finset (Σ i, V i) → C) (base : Finset (Fin r) → C)
    (fallback : C)
    (hedge : ∀ a I, I.card = 1 → color (edgeFace x a I) = base I)
    (v : Σ i, V i) :
    liftedFaceColor color base fallback {lineVertexEmbedding x l v} = color {v} := by
  simpa using liftedFaceColor_map_line x l color base fallback 1 hedge {v} (by simp)

section ColoredProbability

/- Use the same component equality instances as the underlying partite graph.
The lexicographic orders are additional structure on those existing vertices. -/
local instance (i : Fin r) : DecidableEq (V i) := Classical.decEq _

/-- The consecutive-position selector with an actual increasing, face-color
preserving embedding and a positive probability of preserving all edges.
Different arities may have unrelated color types and arbitrary face colors. -/
theorem exists_colored_ordered_partite_copy_probability
    [Fintype A] [Nonempty A] [∀ i, LinearOrder (V i)]
    (x : A → ∀ i, V i) (Colors : ℕ → Type*)
    (color : ∀ q, Finset (Σ i, V i) → Colors q)
    (base : ∀ q, Finset (Fin r) → Colors q) (fallback : ∀ q, Colors q)
    (hedge : ∀ q, 0 < q → q < r → ∀ a I, I.card = q →
      color q (edgeFace x a I) = base q I)
    {Ω : Type*} [Fintype Ω] {ρ : ℝ} (hρ : 0 < ρ)
    (hm : SelectorDHJ.dimension (Fintype.card A) ρ ≤ m)
    (μ : FinLaw Ω) (X : Ω → UHypergraph r (Σ i, Fin m → V i))
    (hmarginal : ∀ w, ρ ≤ μ.prob (fun ω => wordEdge x w ∈ (X ω).edges)) :
    ∃ φ : OrderedSource V ↪o OrderedHost V m,
      (∀ v, (φ v).fst = v.fst) ∧
      (∀ q, 0 < q → q < r → ∀ F : Finset (Σ i, V i), F.card = q →
        liftedFaceColor (color q) (base q) (fallback q) (F.map φ.toEmbedding) = color q F) ∧
      SelectorDHJ.lineProbability (Fintype.card A) m ρ ≤
        μ.prob (fun ω =>
          ∀ e ∈ (partiteGraph x).edges, e.map φ.toEmbedding ∈ (X ω).edges) := by
  obtain ⟨l, hl⟩ := SelectorDHJ.exists_line_probability hρ hm μ
    (fun ω => presentWords x (X ω)) (by simpa using hmarginal)
  refine ⟨lineOrderEmbedding x l, lineVertexEmbedding_part x l, ?_, ?_⟩
  · intro q hq hqr F hF
    exact liftedFaceColor_map_line x l (color q) (base q) (fallback q) q
      (hedge q hq hqr) F hF
  · change SelectorDHJ.lineProbability (Fintype.card A) m ρ ≤
      μ.prob (fun ω =>
        ∀ e ∈ (partiteGraph x).edges, e.map (lineVertexEmbedding x l) ∈ (X ω).edges)
    rwa [μ.prob_congr (fun ω => line_present_iff_copy x l (X ω))] at hl

/-- Uniformity of the ordered, colored selector: the word dimension, its
explicit host coloring, and the positive bound are all fixed before the law
of the random host. -/
theorem exists_uniform_colored_ordered_partite_copy_bound
    [Fintype A] [Nonempty A] [∀ i, LinearOrder (V i)]
    (x : A → ∀ i, V i) (Colors : ℕ → Type*)
    (color : ∀ q, Finset (Σ i, V i) → Colors q)
    (base : ∀ q, Finset (Fin r) → Colors q) (fallback : ∀ q, Colors q)
    (hedge : ∀ q, 0 < q → q < r → ∀ a I, I.card = q →
      color q (edgeFace x a I) = base q I)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Type*} [Fintype Ω] (μ : FinLaw Ω)
        (X : Ω → UHypergraph r (Σ i, Fin m → V i)),
        (∀ e : Finset (Σ i, Fin m → V i), e.card = r →
          ρ ≤ μ.prob (fun ω => e ∈ (X ω).edges)) →
        ∃ φ : OrderedSource V ↪o OrderedHost V m,
          (∀ v, (φ v).fst = v.fst) ∧
          (∀ q, 0 < q → q < r → ∀ F : Finset (Σ i, V i), F.card = q →
            liftedFaceColor (color q) (base q) (fallback q) (F.map φ.toEmbedding) =
              color q F) ∧
          δ ≤ μ.prob (fun ω =>
            ∀ e ∈ (partiteGraph x).edges, e.map φ.toEmbedding ∈ (X ω).edges) := by
  refine ⟨SelectorDHJ.dimension (Fintype.card A) ρ, SelectorDHJ.dimension_pos _ _,
    SelectorDHJ.lineProbability (Fintype.card A)
      (SelectorDHJ.dimension (Fintype.card A) ρ) ρ,
    SelectorDHJ.lineProbability_pos _ _ hρ, ?_⟩
  intro Ω _ μ X hmarginal
  exact exists_colored_ordered_partite_copy_probability x Colors color base fallback
    hedge hρ le_rfl μ X (fun w => hmarginal (wordEdge x w) (card_wordEdge x w))

end ColoredProbability

end

end GeneralUniformTuran.ConsecutiveSelector
