module

public import GeneralUniformTuran.TypedArray
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Nodup
public import Mathlib.Order.WellFounded

/-!
# Partitions and acyclic pattern dependencies

A type-preserving labeling represents a partition of the actual variables.
Distinct labeled rows are indexed by a finite type. Conditions (Q1) and (Q2)
are recorded directly, and dependencies run from a pattern producing a label
to a pattern using that label as an input. Labels which are never produced
have no predecessor and may be colored at the outset.
-/

@[expose] public section

namespace GeneralUniformTuran

universe uC uV uE uT uL

variable {C : Type uC} {V : Type uV} {E : Type uE}
variable {Θ : Type uT} {L : Type uL}

/-- No nonempty directed walk returns to its starting vertex. -/
def Acyclic {α : Type*} (R : α → α → Prop) : Prop :=
  ∀ a, ¬ Relation.TransGen R a a

theorem wellFounded_of_acyclic {α : Type*} [Finite α]
    {R : α → α → Prop} (h : Acyclic R) : WellFounded R := by
  let : Std.Irrefl (Relation.TransGen R) := ⟨h⟩
  exact Subrelation.wf (fun hR => Relation.TransGen.single hR)
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen R))

/-- A well-founded relation on a finite set has a linear enumeration with
no dependency pointing from a later element to an earlier element. -/
theorem exists_topological_list {α : Type*} [DecidableEq α]
    {R : α → α → Prop} (hR : WellFounded R) (S : Finset α) :
    ∃ l : List α, l.toFinset = S ∧ l.Nodup ∧
      l.Pairwise (fun a b => ¬ R b a) := by
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases hS : S = ∅
  · subst S
    exact ⟨[], by simp, by simp, by simp⟩
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    obtain ⟨a, ha, hmin⟩ := hR.has_min (S : Set α) ⟨x, hx⟩
    obtain ⟨l, hl, hnodup, horder⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
    refine ⟨a :: l, ?_, ?_, ?_⟩
    · simp only [List.toFinset_cons, hl, Finset.insert_erase ha]
    · refine List.nodup_cons.mpr ⟨?_, hnodup⟩
      intro hal
      have hae : a ∈ S.erase a := hl ▸ List.mem_toFinset.mpr hal
      exact Finset.notMem_erase a S hae
    · refine List.pairwise_cons.mpr ⟨?_, horder⟩
      intro b hb
      have hbe : b ∈ S.erase a := hl ▸ List.mem_toFinset.mpr hb
      exact hmin b (Finset.mem_of_mem_erase hbe)

namespace FreshSequence

variable {coordType : C → Θ} {labelType : L → Θ}
variable {masks : Set (Finset C)}

/-- Each listed stage retains its local head conditions after the ordering
information has been forgotten. -/
theorem stage_properties {stages : List (PatternStage C L)} {seen : Set L}
    (h : FreshSequence coordType labelType masks seen stages)
    {s : PatternStage C L} (hs : s ∈ stages) :
    s.input ∈ masks ∧ WellTyped coordType labelType s.pattern ∧
      s.IsFresh (∅ : Set L) := by
  induction stages generalizing seen with
  | nil => exact False.elim (List.not_mem_nil hs)
  | cons t ts ih =>
      obtain ⟨hm, hw, hf, ht⟩ := h
      rcases List.mem_cons.mp hs with hst | hs'
      · subst s
        exact ⟨hm, hw, ⟨hf.head_injective, hf.head_avoids_input, by simp⟩⟩
      · exact ih ht hs'

/-- A direct conversion from an ordering in which every later head avoids
every earlier coordinate to a fresh-head sequence. -/
theorem of_pairwise {stages : List (PatternStage C L)} {seen : Set L}
    (hmasks : ∀ s ∈ stages, s.input ∈ masks)
    (htyped : ∀ s ∈ stages, WellTyped coordType labelType s.pattern)
    (hlocal : ∀ s ∈ stages, s.IsFresh (∅ : Set L))
    (hpair : stages.Pairwise (fun s t =>
      ∀ j, j ∉ t.input → ∀ i, t.pattern j ≠ s.pattern i))
    (hseen : ∀ s ∈ stages, ∀ i, i ∉ s.input → s.pattern i ∉ seen) :
    FreshSequence coordType labelType masks seen stages := by
  induction stages generalizing seen with
  | nil => trivial
  | cons s ss ih =>
      obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hpair
      have hs : s ∈ s :: ss := by simp
      have hf := hlocal s hs
      refine ⟨hmasks s hs, htyped s hs,
        ⟨hf.head_injective, hf.head_avoids_input, hseen s hs⟩, ?_⟩
      apply ih
      · intro t ht
        exact hmasks t (List.mem_cons_of_mem s ht)
      · intro t ht
        exact htyped t (List.mem_cons_of_mem s ht)
      · intro t ht
        exact hlocal t (List.mem_cons_of_mem s ht)
      · exact htail
      · intro t ht i hi hmem
        rcases hmem with hmem | ⟨j, hji⟩
        · exact hseen t (List.mem_cons_of_mem s ht) i hi hmem
        · exact hfirst t ht i hi j hji.symm

/-- Freshness implies the pairwise exclusion used by `of_pairwise`. -/
theorem pairwise_head_avoid {stages : List (PatternStage C L)} {seen : Set L}
    (h : FreshSequence coordType labelType masks seen stages) :
    stages.Pairwise (fun s t =>
      ∀ j, j ∉ t.input → ∀ i, t.pattern j ≠ s.pattern i) := by
  induction stages generalizing seen with
  | nil => simp
  | cons s ss ih =>
      obtain ⟨_, _, _, hrest⟩ := h
      refine List.pairwise_cons.mpr ⟨?_, ih hrest⟩
      intro t ht j hj i heq
      exact head_avoids_initial hrest ht hj (Or.inr ⟨i, heq.symm⟩)

end FreshSequence

namespace TypedArray

variable {coordType : C → Θ} {varType : V → Θ}

/-- Finite labeled row classes with the local partition conditions. The
head-dependency graph is defined from these data, rather than supplied as an
unrelated graph. The acyclicity requirement is a separate hypothesis. -/
structure PatternPartition (A : TypedArray (E := E) coordType varType)
    (labelType : L → Θ) (masks : Set (Finset C)) where
  labeling : A.Labeling labelType
  count : ℕ
  pattern : Fin count → C → L
  pattern_injective : Function.Injective pattern
  input : Fin count → Finset C
  input_mem : ∀ p, input p ∈ masks
  covers : ∀ e, ∃ p, pattern p = labeling.pattern e
  occurs : ∀ p, ∃ e, labeling.pattern e = pattern p
  head_injective : ∀ p i, i ∉ input p → ∀ j, j ∉ input p →
    pattern p i = pattern p j → i = j
  head_avoids_input : ∀ p i, i ∉ input p → ∀ j, j ∈ input p →
    pattern p i ≠ pattern p j
  shared_head : ∀ p q i j, i ∉ input p → j ∉ input q →
    pattern p i = pattern q j → p = q

namespace PatternPartition

variable {A : TypedArray (E := E) coordType varType}
variable {labelType : L → Θ} {masks : Set (Finset C)}

/-- A produced label is used as an input by a later pattern. -/
def Depends (w : A.PatternPartition labelType masks) (p q : Fin w.count) : Prop :=
  ∃ i, i ∉ w.input p ∧ ∃ j, j ∈ w.input q ∧ w.pattern p i = w.pattern q j

def stage (w : A.PatternPartition labelType masks) (p : Fin w.count) : PatternStage C L :=
  ⟨w.pattern p, w.input p⟩

theorem pattern_wellTyped (w : A.PatternPartition labelType masks) (p : Fin w.count) :
    WellTyped coordType labelType (w.pattern p) := by
  obtain ⟨e, heq⟩ := w.occurs p
  rw [← heq]
  exact w.labeling.pattern_wellTyped e

/-- An acyclic pattern partition gives the layering required in the paper. -/
theorem toLayering (w : A.PatternPartition labelType masks)
    (hacyclic : Acyclic w.Depends) : Nonempty (A.Layering labelType masks) := by
  classical
  obtain ⟨l, hl, hnodup, horder⟩ :=
    exists_topological_list (wellFounded_of_acyclic hacyclic) (Finset.univ : Finset (Fin w.count))
  have hmem (p : Fin w.count) : p ∈ l := by
    apply List.mem_toFinset.mp
    rw [hl]
    exact Finset.mem_univ p
  have hboth : l.Pairwise (fun p q => p ≠ q ∧ ¬ w.Depends q p) :=
    List.pairwise_and_iff.mpr ⟨hnodup, horder⟩
  have havoid : l.Pairwise (fun p q =>
      ∀ j, j ∉ w.input q → ∀ i, w.pattern q j ≠ w.pattern p i) := by
    apply hboth.imp
    intro p q hpq j hj i heq
    by_cases hi : i ∈ w.input p
    · exact hpq.2 ⟨j, hj, i, hi, heq⟩
    · exact hpq.1 (w.shared_head p q i j hi hj heq.symm)
  refine ⟨{
    labeling := w.labeling
    stages := l.map w.stage
    distinct := ?_
    covers := ?_
    occurs := ?_
    fresh := ?_
  }⟩
  · simpa only [List.map_map, Function.comp_def, stage] using
      hnodup.map w.pattern_injective
  · intro e
    obtain ⟨p, hp⟩ := w.covers e
    exact ⟨w.stage p, List.mem_map.mpr ⟨p, hmem p, rfl⟩, hp⟩
  · intro s hs
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
    exact w.occurs p
  · apply FreshSequence.of_pairwise
    · intro s hs
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
      exact w.input_mem p
    · intro s hs
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
      exact w.pattern_wellTyped p
    · intro s hs
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs
      exact ⟨w.head_injective p, w.head_avoids_input p, by simp⟩
    · exact List.pairwise_map.mpr havoid
    · simp

end PatternPartition

namespace Layering

variable {A : TypedArray (E := E) coordType varType}
variable {labelType : L → Θ} {masks : Set (Finset C)}

theorem indexed_pattern_injective (w : A.Layering labelType masks) :
    Function.Injective (fun p : Fin w.stages.length => (w.stages.get p).pattern) := by
  intro p q hpq
  apply Fin.ext
  exact w.distinct.eq_of_getElem_eq
    (by simpa only [List.length_map] using p.isLt)
    (by simpa only [List.length_map] using q.isLt)
    (by simpa only [List.get_eq_getElem, List.getElem_map] using hpq)

/-- Forget the stage order while retaining the finite pattern partition. -/
def toPatternPartition (w : A.Layering labelType masks) :
    A.PatternPartition labelType masks where
  labeling := w.labeling
  count := w.stages.length
  pattern := fun p => (w.stages.get p).pattern
  pattern_injective := w.indexed_pattern_injective
  input := fun p => (w.stages.get p).input
  input_mem := fun p => (FreshSequence.stage_properties w.fresh (List.get_mem _ p)).1
  covers := by
    intro e
    obtain ⟨s, hs, heq⟩ := w.covers e
    obtain ⟨p, hp⟩ := List.mem_iff_get.mp hs
    exact ⟨p, by rw [hp]; exact heq⟩
  occurs := fun p => w.occurs _ (List.get_mem _ p)
  head_injective := fun p =>
    (FreshSequence.stage_properties w.fresh (List.get_mem _ p)).2.2.head_injective
  head_avoids_input := fun p =>
    (FreshSequence.stage_properties w.fresh (List.get_mem _ p)).2.2.head_avoids_input
  shared_head := by
    intro p q i j hi hj heq
    obtain ⟨hs, _⟩ := FreshSequence.shared_head w.fresh
      (List.get_mem _ p) (List.get_mem _ q) hi hj heq
    exact w.indexed_pattern_injective (congrArg PatternStage.pattern hs)

/-- Every produced-label dependency follows the original stage order. -/
theorem dependency_increases (w : A.Layering labelType masks)
    {p q : Fin w.toPatternPartition.count} (h : w.toPatternPartition.Depends p q) :
    p.val < q.val := by
  obtain ⟨i, hi, j, hj, heq⟩ := h
  rcases Nat.lt_trichotomy p.val q.val with hpq | hpq | hqp
  · exact hpq
  · have hpq' : p = q := Fin.ext hpq
    subst q
    exact False.elim
      (w.toPatternPartition.head_avoids_input p i hi j hj heq)
  · have ha := (FreshSequence.pairwise_head_avoid w.fresh).rel_getElem_of_lt
      q.isLt p.isLt hqp
    exact False.elim (ha i hi j heq)

/-- Forgetting a layering produces an acyclic dependency graph. -/
theorem toPatternPartition_acyclic (w : A.Layering labelType masks) :
    Acyclic w.toPatternPartition.Depends := by
  have hpath {p q : Fin w.toPatternPartition.count}
      (h : Relation.TransGen w.toPatternPartition.Depends p q) : p.val < q.val := by
    induction h with
    | single h => exact w.dependency_increases h
    | tail _ h ih => exact Nat.lt_trans ih (w.dependency_increases h)
  intro p hp
  exact Nat.lt_irrefl p.val (hpath hp)

end Layering

/-- The unranked partition criterion: the rank is obtained from acyclicity
in the reverse direction and is not part of the certificate. -/
theorem layering_iff_acyclic_patternPartition
    (A : TypedArray (E := E) coordType varType)
    (labelType : L → Θ) (masks : Set (Finset C)) :
    Nonempty (A.Layering labelType masks) ↔
      ∃ w : A.PatternPartition labelType masks, Acyclic w.Depends := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.toPatternPartition, w.toPatternPartition_acyclic⟩
  · rintro ⟨w, hw⟩
    exact w.toLayering hw

end TypedArray

end GeneralUniformTuran
