/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.CloneLawComparison
public import GeneralUniformTuran.CloneStructures
public import GeneralUniformTuran.IntervalReplication
public import GeneralUniformTuran.ApproximateSplitting

/-!
# One- and two-candidate clone comparisons

At one selected original vertex, keep only one or two clones; at every other
vertex retain all `M` clones. These are actual finite ordered colored source
structures. Their increasing embeddings into the full clone structure give
the probability and second-moment comparisons required by inverse splitting.
-/

@[expose] public section

namespace GeneralUniformTuran.CloneComparison

open UniformTuran UniformTuran.Probability Selector ColoredLaw CloneStructures
open scoped Classical

noncomputable section

universe u v

variable {Colors : ℕ → Type u} {V : Type v} [LinearOrder V]
variable {M d d' d'' : ℕ}

/-- The selected vertex has `d` clones; every other vertex has `M`. -/
def width (v : V) (M d : ℕ) (w : V) : ℕ := if w = v then d else M

@[simp] theorem width_self (v : V) (M d : ℕ) : width v M d v = d := by simp [width]

theorem width_of_ne (v w : V) (M d : ℕ) (h : w ≠ v) : width v M d w = M := by
  simp [width, h]

/-- Change only the size of the selected block, retaining all other vertices. -/
def replacementIndex (v : V) (e : Fin d ↪o Fin d') (w : V) :
    Fin (width v M d w) ↪o Fin (width v M d' w) :=
  if h : w = v then
    ((Fin.castOrderIso (by simp [width, h])).toOrderEmbedding.trans e).trans
      (Fin.castOrderIso (by simp [width, h])).toOrderEmbedding
  else (Fin.castOrderIso (by simp [width, h])).toOrderEmbedding

def replacementEmbedding (v : V) (e : Fin d ↪o Fin d') :
    Host V (width v M d) ↪o Host V (width v M d') :=
  blockEmbedding (replacementIndex (M := M) v e)

/-- Place the selected short block among the full `M` candidates. -/
def candidateIndex (v : V) (e : Fin d ↪o Fin M) (w : V) :
    Fin (width v M d w) ↪o Fin M :=
  if h : w = v then (Fin.castOrderIso (by simp [width, h])).toOrderEmbedding.trans e
  else (Fin.castOrderIso (by simp [width, h])).toOrderEmbedding

def candidateEmbedding (v : V) (e : Fin d ↪o Fin M) :
    Host V (width v M d) ↪o Host V (fun _ => M) :=
  blockEmbedding (candidateIndex v e)

/-- A vertex in a short selected block, retaining the old clone elsewhere. -/
def localVertex (v : V) (i : Fin d) (w : V) (t : Fin M) : Host V (width v M d) :=
  ⟨w, if h : w = v then Fin.cast (by simp [width, h]) i
    else Fin.cast (by simp [width, h]) t⟩

/-- A candidate embedding changes only the selected original vertex. -/
theorem candidateEmbedding_localVertex (v : V) (e : Fin d ↪o Fin M)
    (i : Fin d) (w : V) (t : Fin M) :
    candidateEmbedding v e (localVertex v i w t) =
      (⟨w, if w = v then e i else t⟩ : Host V (fun _ => M)) := by
  change (⟨w, candidateIndex v e w (localVertex v i w t).2⟩ : Host V (fun _ => M)) = _
  by_cases h : w = v
  · subst w
    simp [localVertex, candidateIndex, width]
    rfl
  · simp [localVertex, candidateIndex, width, h]
    rfl

/-- Projection of a local vertex is always its original vertex. -/
@[simp] theorem projection_localVertex (v : V) (i : Fin d) (w : V) (t : Fin M) :
    projection (localVertex v i w t) = w := rfl

theorem candidateIndex_replacementIndex (v : V) (e : Fin d ↪o Fin d')
    (f : Fin d' ↪o Fin M) (w : V) :
    (replacementIndex (M := M) v e w).trans (candidateIndex v f w) =
      candidateIndex v (e.trans f) w := by
  apply RelEmbedding.ext
  intro i
  by_cases h : w = v
  · subst w
    simp [replacementIndex, candidateIndex, width]
    rfl
  · simp [replacementIndex, candidateIndex, width, h]
    rfl

/-- The same actual vertex map results from selecting a subblock in two steps. -/
theorem replacement_candidate_trans (v : V) (e : Fin d ↪o Fin d')
    (f : Fin d' ↪o Fin M) :
    (replacementEmbedding (M := M) v e).trans (candidateEmbedding v f) =
      candidateEmbedding v (e.trans f) := by
  apply RelEmbedding.ext
  rintro ⟨w, i⟩
  change (⟨w, candidateIndex v f w (replacementIndex v e w i)⟩ :
    Host V (fun _ => M)) = ⟨w, candidateIndex v (e.trans f) w i⟩
  have h := congrArg (fun k : Fin (width v M d w) ↪o Fin M => k i)
    (candidateIndex_replacementIndex v e f w)
  exact congrArg (fun j : Fin M => (⟨w, j⟩ : Host V (fun _ => M))) h

def candidateColoredEmbedding (Q : ℕ) (C : FaceColoring Colors V)
    (fallback : ∀ q, Colors q) (v : V) (e : Fin d ↪o Fin M) :
    ColoredEmbedding Q (coloring C (width v M d) fallback)
      (coloring C (fun _ => M) fallback) :=
  blockColoredEmbedding Q C fallback (candidateIndex v e)

def replacementColoredEmbedding (Q : ℕ) (C : FaceColoring Colors V)
    (fallback : ∀ q, Colors q) (v : V) (e : Fin d ↪o Fin d') :
    ColoredEmbedding Q (coloring C (width v M d) fallback)
      (coloring C (width v M d') fallback) :=
  blockColoredEmbedding Q C fallback (replacementIndex v e)

/-- A source with at most `M` selected clones has at most the full host size. -/
theorem card_host_width_le [Fintype V] (v : V) (hd : d ≤ M) :
    Fintype.card (Host V (width v M d)) ≤ Fintype.card (Host V (fun _ => M)) := by
  let e : Fin d ↪o Fin M := Fin.castLEOrderEmb hd
  exact Fintype.card_le_of_injective (candidateEmbedding v e)
    (candidateEmbedding v e).injective

@[simp] theorem singleIndex_trans {a b : ℕ} (t : Fin a) (f : Fin a ↪o Fin b) :
    (IntervalReplication.singleIndex t).trans f = IntervalReplication.singleIndex (f t) := by
  apply RelEmbedding.ext
  intro i
  rfl

def singleEmbedding (v : V) (t : Fin M) :
    Host V (width v M 1) ↪o Host V (fun _ => M) :=
  candidateEmbedding v (IntervalReplication.singleIndex t)

theorem replacement_single_candidate (v : V) (t : Fin d) (f : Fin d ↪o Fin M) :
    (replacementEmbedding v (IntervalReplication.singleIndex t)).trans
      (candidateEmbedding v f) = singleEmbedding v (f t) := by
  rw [replacement_candidate_trans, singleIndex_trans]
  rfl

section Events

variable {r Q K N : ℕ} (v : V)
variable [DecidableEq (Host V (width v M 1))] [DecidableEq (Host V (width v M 2))]

/-- The actual required graph on the union of two single-candidate copies. -/
def twoGraph (L : UHypergraph r (Host V (width v M 1))) :
    UHypergraph r (Host V (width v M 2)) where
  edges := (L.map (replacementEmbedding v (IntervalReplication.singleIndex (0 : Fin 2))).toEmbedding).edges ∪
    (L.map (replacementEmbedding v (IntervalReplication.singleIndex (1 : Fin 2))).toEmbedding).edges
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact (L.map _).uniform e he
    · exact (L.map _).uniform e he

/-- Success of the actual single-candidate graph. -/
def rowEvent (L : UHypergraph r (Host V (width v M 1)))
    (f : Host V (fun _ => M) ↪ Fin N) (t : Fin M) (x : Configuration r N) : Prop :=
  copyEvent L ((singleEmbedding v t).toEmbedding.trans f) x

/-- The Boolean row event as a real-valued random variable. -/
def rowIndicator (L : UHypergraph r (Host V (width v M 1)))
    (f : Host V (fun _ => M) ↪ Fin N) (t : Fin M) (x : Configuration r N) : ℝ :=
  if rowEvent v L f t x then 1 else 0

omit [DecidableEq (Host V (width v M 2))] in
theorem rowIndicator_mem_Icc (L : UHypergraph r (Host V (width v M 1)))
    (f : Host V (fun _ => M) ↪ Fin N) (t : Fin M) (x : Configuration r N) :
    rowIndicator v L f t x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rowIndicator
  split_ifs <;> norm_num

omit [DecidableEq (Host V (width v M 2))] in
/-- The actual second moment is exactly a joint copy-event probability. -/
theorem expect_rowIndicator_mul (L : UHypergraph r (Host V (width v M 1)))
    (f : Host V (fun _ => M) ↪ Fin N) (ν : FinLaw (Configuration r N)) (t u : Fin M) :
    ν.expect (fun x => rowIndicator v L f t x * rowIndicator v L f u x) =
      ν.prob (fun x => rowEvent v L f t x ∧ rowEvent v L f u x) := by
  rw [FinLaw.prob_eq_expect]
  apply ν.expect_congr
  intro x
  by_cases ht : rowEvent v L f t x <;> by_cases hu : rowEvent v L f u x <;>
    simp [rowIndicator, ht, hu]

theorem copyEvent_twoGraph (L : UHypergraph r (Host V (width v M 1)))
    (f : Host V (width v M 2) ↪ Fin N) (x : Configuration r N) :
    copyEvent (twoGraph v L) f x ↔
      copyEvent L ((replacementEmbedding v (IntervalReplication.singleIndex (0 : Fin 2))).toEmbedding.trans f) x ∧
      copyEvent L ((replacementEmbedding v (IntervalReplication.singleIndex (1 : Fin 2))).toEmbedding.trans f) x := by
  have h : copyEvent (twoGraph v L) f x ↔
      copyEvent (L.map (replacementEmbedding v (IntervalReplication.singleIndex (0 : Fin 2))).toEmbedding) f x ∧
      copyEvent (L.map (replacementEmbedding v (IntervalReplication.singleIndex (1 : Fin 2))).toEmbedding) f x := by
    constructor
    · intro h
      exact ⟨fun e he => h e (Finset.mem_union_left _ he),
        fun e he => h e (Finset.mem_union_right _ he)⟩
    · rintro ⟨h0, h1⟩ e he
      rcases Finset.mem_union.mp he with he | he
      · exact h0 e he
      · exact h1 e he
  exact h.trans (and_congr (copyEvent_map _ _ _ _) (copyEvent_map _ _ _ _))

theorem copyEvent_two_candidates (L : UHypergraph r (Host V (width v M 1)))
    (f : Host V (fun _ => M) ↪ Fin N) (t u : Fin M) (htu : t < u)
    (x : Configuration r N) :
    copyEvent (twoGraph v L)
        ((candidateEmbedding v (IntervalReplication.pairIndex t u htu)).toEmbedding.trans f) x ↔
      rowEvent v L f t x ∧ rowEvent v L f u x := by
  rw [copyEvent_twoGraph]
  have hemb (i : Fin 2) :
      (replacementEmbedding v (IntervalReplication.singleIndex i)).toEmbedding.trans
          ((candidateEmbedding v (IntervalReplication.pairIndex t u htu)).toEmbedding.trans f) =
        (singleEmbedding v (IntervalReplication.pairIndex t u htu i)).toEmbedding.trans f := by
    have h := congrArg (fun k : Host V (width v M 1) ↪o Host V (fun _ => M) =>
      k.toEmbedding.trans f) (replacement_single_candidate v i (IntervalReplication.pairIndex t u htu))
    exact h
  rw [hemb 0, hemb 1]
  rfl

end Events

section Comparison

variable [Fintype V] {r Q K : ℕ} {ε : ℝ} {A : FiniteColoredStructure Colors}
variable {ν : FinLaw (Configuration r A.size)} (hν : CopyHomogeneous Q r K A ν ε)
variable (C : FaceColoring Colors V) (fallback : ∀ q, Colors q) (v : V)
variable [DecidableEq (Host V (width v M 1))] [DecidableEq (Host V (width v M 2))]
variable (f : ColoredEmbedding Q (coloring C (fun _ => M) fallback) A.color)
variable (hcard : Fintype.card (Host V (fun _ => M)) ≤ K)

include hν hcard

omit [DecidableEq (Host V (width v M 2))] in
/-- Every two actual one-candidate copy events have close probabilities. -/
theorem prob_row_close (L : UHypergraph r (Host V (width v M 1))) (t u : Fin M) :
    |ν.prob (rowEvent v L f.toEmbedding t) - ν.prob (rowEvent v L f.toEmbedding u)| ≤ ε := by
  have hM : 1 ≤ M := by have := t.isLt; omega
  exact hν.compare ((card_host_width_le v hM).trans hcard)
    (coloring C (width v M 1) fallback)
    ((candidateColoredEmbedding Q C fallback v (IntervalReplication.singleIndex t)).trans f)
    ((candidateColoredEmbedding Q C fallback v (IntervalReplication.singleIndex u)).trans f) L

/-- Every two ordered pairs of candidates have close joint success probabilities. -/
theorem prob_pair_close (L : UHypergraph r (Host V (width v M 1)))
    (t u t' u' : Fin M) (htu : t < u) (htu' : t' < u') :
    |ν.prob (fun x => rowEvent v L f.toEmbedding t x ∧ rowEvent v L f.toEmbedding u x) -
      ν.prob (fun x => rowEvent v L f.toEmbedding t' x ∧ rowEvent v L f.toEmbedding u' x)| ≤ ε := by
  have hM : 2 ≤ M := by have := u.isLt; have := htu; omega
  have h := hν.compare ((card_host_width_le v hM).trans hcard)
    (coloring C (width v M 2) fallback)
    ((candidateColoredEmbedding Q C fallback v (IntervalReplication.pairIndex t u htu)).trans f)
    ((candidateColoredEmbedding Q C fallback v (IntervalReplication.pairIndex t' u' htu')).trans f)
    (twoGraph v L)
  have hprob (a b : Fin M) (hab : a < b) :
      ν.prob (copyEvent (twoGraph v L)
        ((candidateColoredEmbedding Q C fallback v (IntervalReplication.pairIndex a b hab)).trans f).toEmbedding) =
      ν.prob (fun x => rowEvent v L f.toEmbedding a x ∧ rowEvent v L f.toEmbedding b x) :=
    ν.prob_congr (copyEvent_two_candidates v L f.toEmbedding a b hab)
  rwa [hprob, hprob] at h

/-- Canonization gives the full approximate moment pattern. The diagonal and
off-diagonal reference moments are actual event probabilities, not supplied
as additional moment assumptions. -/
theorem approximateSecondMomentPattern_row
    (L : UHypergraph r (Host V (width v M 1))) (t₀ u₀ : Fin M) (h₀ : t₀ < u₀) :
    FiniteProbability.ApproximateSecondMomentPattern ν (rowIndicator v L f.toEmbedding)
      (ν.prob (rowEvent v L f.toEmbedding t₀))
      (ν.prob (fun x => rowEvent v L f.toEmbedding t₀ x ∧
        rowEvent v L f.toEmbedding u₀ x)) ε := by
  intro t u
  rw [expect_rowIndicator_mul]
  by_cases htu : t = u
  · subst u
    simp only [FiniteProbability.modelMoment]
    have hevent : ν.prob (fun x => rowEvent v L f.toEmbedding t x ∧
        rowEvent v L f.toEmbedding t x) = ν.prob (rowEvent v L f.toEmbedding t) :=
      ν.prob_congr (fun _ => and_self_iff)
    rw [hevent]
    exact prob_row_close hν C fallback v f hcard L t t₀
  · simp only [FiniteProbability.modelMoment, ite_eq_right htu]
    rcases lt_or_gt_of_ne htu with hlt | hgt
    · exact prob_pair_close hν C fallback v f hcard L t u t₀ u₀ hlt h₀
    · have hswap : ν.prob (fun x => rowEvent v L f.toEmbedding t x ∧
          rowEvent v L f.toEmbedding u x) =
        ν.prob (fun x => rowEvent v L f.toEmbedding u x ∧ rowEvent v L f.toEmbedding t x) :=
        ν.prob_congr (fun _ => and_comm)
      rw [hswap]
      exact prob_pair_close hν C fallback v f hcard L u t t₀ u₀ hgt h₀

omit hν hcard [Fintype V] [DecidableEq (Host V (width v M 2))] in
/-- The reference moments automatically satisfy the probability inequalities. -/
theorem reference_moment_bounds (L : UHypergraph r (Host V (width v M 1)))
    (t₀ u₀ : Fin M) :
    0 ≤ ν.prob (fun x => rowEvent v L f.toEmbedding t₀ x ∧ rowEvent v L f.toEmbedding u₀ x) ∧
    ν.prob (fun x => rowEvent v L f.toEmbedding t₀ x ∧ rowEvent v L f.toEmbedding u₀ x) ≤
      ν.prob (rowEvent v L f.toEmbedding t₀) ∧
    ν.prob (rowEvent v L f.toEmbedding t₀) ≤ 1 := by
  exact ⟨ν.prob_nonneg _, ν.prob_mono (fun _ h => h.1), ν.prob_le_one _⟩

end Comparison

end

end GeneralUniformTuran.CloneComparison
