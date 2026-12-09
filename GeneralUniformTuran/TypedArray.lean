module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Set.Function

/-!
# Typed arrays and fresh-head layerings

The coordinate type and variable type are kept as ordinary maps. This avoids
transporting colors across dependent equalities. For face arrays the type is
the cardinality of the face, and a label can be a pair of its type and a number.

The definitions allow arbitrary ambient types. Their applications use finite
types, and the layering itself is always a finite list of distinct patterns.
-/

@[expose] public section

namespace GeneralUniformTuran

universe uC uV uE uT uL

variable {C : Type uC} {V : Type uV} {E : Type uE}
variable {Θ : Type uT} {L : Type uL}

/-- A tuple whose entries have the prescribed coordinate types. -/
def WellTyped (coordType : C → Θ) (entryType : V → Θ) (p : C → V) : Prop :=
  ∀ i, entryType (p i) = coordType i

/-- Rows may coincide, and a variable may occur more than once in a row. -/
structure TypedArray (coordType : C → Θ) (varType : V → Θ) where
  row : E → C → V
  wellTyped : ∀ e, WellTyped coordType varType (row e)

namespace TypedArray

variable {coordType : C → Θ} {varType : V → Θ}

/-- Labels are assigned to actual variables, not to individual occurrences. -/
structure Labeling (A : TypedArray (E := E) coordType varType)
    (labelType : L → Θ) where
  label : V → L
  wellTyped : ∀ v, labelType (label v) = varType v

namespace Labeling

variable {A : TypedArray (E := E) coordType varType} {labelType : L → Θ}

/-- The complete labeled pattern of one row. -/
def pattern (f : A.Labeling labelType) (e : E) : C → L :=
  fun i => f.label (A.row e i)

theorem pattern_wellTyped (f : A.Labeling labelType) (e : E) :
    WellTyped coordType labelType (f.pattern e) := by
  intro i
  exact (f.wellTyped (A.row e i)).trans (A.wellTyped e i)

end Labeling
end TypedArray

/-- One distinct complete pattern and its chosen input mask. -/
structure PatternStage (C : Type uC) (L : Type uL) where
  pattern : C → L
  input : Finset C

namespace PatternStage

/-- Conditions (F1)--(F3), relative to the labels already encountered. -/
structure IsFresh (s : PatternStage C L) (seen : Set L) : Prop where
  head_injective : ∀ i, i ∉ s.input → ∀ j, j ∉ s.input →
    s.pattern i = s.pattern j → i = j
  head_avoids_input : ∀ i, i ∉ s.input → ∀ j, j ∈ s.input →
    s.pattern i ≠ s.pattern j
  head_avoids_seen : ∀ i, i ∉ s.input → s.pattern i ∉ seen

/-- The labels in every coordinate, including inputs, are remembered. -/
def addToSeen (s : PatternStage C L) (seen : Set L) : Set L :=
  seen ∪ Set.range s.pattern

theorem mem_addToSeen_of_mem (s : PatternStage C L) {seen : Set L}
    {x : L} (hx : x ∈ seen) : x ∈ s.addToSeen seen :=
  Or.inl hx

theorem pattern_mem_addToSeen (s : PatternStage C L) (seen : Set L) (i : C) :
    s.pattern i ∈ s.addToSeen seen :=
  Or.inr ⟨i, rfl⟩

end PatternStage

/-- A finite sequence of typed patterns satisfying fresh-head generation.
No completion or palette property is included in this definition. -/
def FreshSequence (coordType : C → Θ) (labelType : L → Θ)
    (masks : Set (Finset C)) (seen : Set L) : List (PatternStage C L) → Prop
  | [] => True
  | s :: ss => s.input ∈ masks ∧ WellTyped coordType labelType s.pattern ∧
      s.IsFresh seen ∧ FreshSequence coordType labelType masks (s.addToSeen seen) ss

namespace FreshSequence

variable {coordType : C → Θ} {labelType : L → Θ}
variable {masks : Set (Finset C)}

/-- Every head appearing later in the sequence avoids the initial labels. -/
theorem head_avoids_initial {seen : Set L} {stages : List (PatternStage C L)}
    (h : FreshSequence coordType labelType masks seen stages)
    {s : PatternStage C L} (hs : s ∈ stages) {i : C} (hi : i ∉ s.input) :
    s.pattern i ∉ seen := by
  induction stages generalizing seen with
  | nil => exact False.elim (List.not_mem_nil hs)
  | cons t ts ih =>
      obtain ⟨_, _, hfresh, hrest⟩ := h
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hfresh.head_avoids_seen i hi
      · intro hseen
        exact ih hrest hs (Or.inl hseen)

/-- A label used as a head determines its entire stage and its coordinate.
This is the head-coincidence assertion (Q2) behind the partition criterion. -/
theorem shared_head {seen : Set L} {stages : List (PatternStage C L)}
    (h : FreshSequence coordType labelType masks seen stages)
    {s t : PatternStage C L} (hs : s ∈ stages) (ht : t ∈ stages)
    {i j : C} (hi : i ∉ s.input) (hj : j ∉ t.input)
    (heq : s.pattern i = t.pattern j) : s = t ∧ i = j := by
  induction stages generalizing seen s t i j with
  | nil => exact False.elim (List.not_mem_nil hs)
  | cons u us ih =>
      obtain ⟨_, _, hfresh, hrest⟩ := h
      rcases List.mem_cons.mp hs with hsu | hs'
      · subst s
        rcases List.mem_cons.mp ht with htu | ht'
        · subst t
          exact ⟨rfl, hfresh.head_injective i hi j hj heq⟩
        · exact False.elim
            (head_avoids_initial hrest ht' hj (Or.inr ⟨i, heq⟩))
      · rcases List.mem_cons.mp ht with htu | ht'
        · subst t
          exact False.elim
            (head_avoids_initial hrest hs' hi (Or.inr ⟨j, heq.symm⟩))
        · exact ih hrest hs' ht' hi hj heq

end FreshSequence

namespace TypedArray

variable {coordType : C → Θ} {varType : V → Θ}

/-- A witness for layering an array. Equal actual rows or equal labeled row
patterns are covered by the same list entry; the list contains no extra patterns. -/
structure Layering (A : TypedArray (E := E) coordType varType)
    (labelType : L → Θ) (masks : Set (Finset C)) where
  labeling : A.Labeling labelType
  stages : List (PatternStage C L)
  distinct : (stages.map PatternStage.pattern).Nodup
  covers : ∀ e, ∃ s ∈ stages, s.pattern = labeling.pattern e
  occurs : ∀ s ∈ stages, ∃ e, labeling.pattern e = s.pattern
  fresh : FreshSequence coordType labelType masks ∅ stages

namespace Layering

variable {A : TypedArray (E := E) coordType varType}
variable {labelType : L → Θ} {masks : Set (Finset C)}

/-- Select the unique listed complete pattern for an actual row. -/
noncomputable def stageFor (w : A.Layering labelType masks) (e : E) : PatternStage C L :=
  Classical.choose (w.covers e)

theorem stageFor_mem (w : A.Layering labelType masks) (e : E) :
    w.stageFor e ∈ w.stages :=
  (Classical.choose_spec (w.covers e)).1

theorem stageFor_pattern (w : A.Layering labelType masks) (e : E) :
    (w.stageFor e).pattern = w.labeling.pattern e :=
  (Classical.choose_spec (w.covers e)).2

/-- The same head label in two actual rows forces the same mask, the same
coordinate, and the same complete labeled row. -/
theorem head_coincidence (w : A.Layering labelType masks) (e f : E)
    {i j : C} (hi : i ∉ (w.stageFor e).input) (hj : j ∉ (w.stageFor f).input)
    (heq : w.labeling.pattern e i = w.labeling.pattern f j) :
    (w.stageFor e).input = (w.stageFor f).input ∧ i = j ∧
      w.labeling.pattern e = w.labeling.pattern f := by
  have hst : (w.stageFor e).pattern i = (w.stageFor f).pattern j := by
    rw [w.stageFor_pattern e, w.stageFor_pattern f]
    exact heq
  obtain ⟨hstage, hij⟩ :=
    FreshSequence.shared_head w.fresh (w.stageFor_mem e) (w.stageFor_mem f) hi hj hst
  refine ⟨congrArg PatternStage.input hstage, hij, ?_⟩
  rw [← w.stageFor_pattern e, ← w.stageFor_pattern f, hstage]

end Layering

/-- If every coordinate may be an input, every array has a layering. All
variables of the same type receive one label, so all rows have one pattern. -/
theorem nonempty_layering_of_full_input [Fintype C]
    (A : TypedArray (E := E) coordType varType) (masks : Set (Finset C))
    (hfull : Finset.univ ∈ masks) :
    Nonempty (A.Layering (Prod.fst : Θ × ℕ → Θ) masks) := by
  classical
  let lab : A.Labeling (Prod.fst : Θ × ℕ → Θ) :=
    { label := fun v => (varType v, 0)
      wellTyped := fun _ => rfl }
  let p : C → Θ × ℕ := fun i => (coordType i, 0)
  have hp (e : E) : lab.pattern e = p := by
    funext i
    apply Prod.ext
    · exact A.wellTyped e i
    · rfl
  by_cases hE : Nonempty E
  · let s : PatternStage C (Θ × ℕ) := ⟨p, Finset.univ⟩
    refine ⟨{
      labeling := lab
      stages := [s]
      distinct := by simp
      covers := ?_
      occurs := ?_
      fresh := ?_
    }⟩
    · intro e
      exact ⟨s, by simp, (hp e).symm⟩
    · intro t ht
      have ht' : t = s := List.mem_singleton.mp ht
      subst t
      exact ⟨Classical.choice hE, hp _⟩
    · refine ⟨hfull, ?_, ?_, trivial⟩
      · intro i
        rfl
      · refine ⟨?_, ?_, ?_⟩
        · intro i hi
          exact False.elim (hi (Finset.mem_univ i))
        · intro i hi
          exact False.elim (hi (Finset.mem_univ i))
        · intro i hi
          exact False.elim (hi (Finset.mem_univ i))
  · refine ⟨{
      labeling := lab
      stages := []
      distinct := by simp
      covers := ?_
      occurs := ?_
      fresh := trivial
    }⟩
    · intro e
      exact False.elim (hE ⟨e⟩)
    · intro s hs
      exact False.elim (List.not_mem_nil hs)

end TypedArray

end GeneralUniformTuran
