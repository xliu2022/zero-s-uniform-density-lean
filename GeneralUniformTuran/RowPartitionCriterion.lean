module

public import GeneralUniformTuran.PartitionCriterion
public import Mathlib.Data.Fintype.EquivFin

/-!
# The rowwise partition criterion

The masks in this file are assigned to actual rows. They are not required
to agree on equal labeled patterns. That agreement is proved from (Q1),
(Q2), and acyclicity. The dependency graph includes the singleton blocks
of labels which never occur as heads.
-/

@[expose] public section

namespace GeneralUniformTuran
namespace TypedArray

universe uC uV uE uT uL

variable {C : Type uC} {V : Type uV} {E : Type uE}
variable {Θ : Type uT} {L : Type uL}
variable {coordType : C → Θ} {varType : V → Θ}

/-- A type-homogeneous variable partition and rowwise masks satisfying
(Q1) and (Q2). Every row has a head, as in the paper's assumption `t < N`.
No ordering or acyclicity is part of this structure. -/
structure RowPartition (A : TypedArray (E := E) coordType varType)
    (labelType : L → Θ) (masks : Set (Finset C)) where
  labeling : A.Labeling labelType
  input : E → Finset C
  input_mem : ∀ e, input e ∈ masks
  has_head : ∀ e, ∃ i, i ∉ input e
  head_injective : ∀ e i, i ∉ input e → ∀ j, j ∉ input e →
    labeling.pattern e i = labeling.pattern e j → i = j
  head_avoids_input : ∀ e i, i ∉ input e → ∀ j, j ∈ input e →
    labeling.pattern e i ≠ labeling.pattern e j
  shared_head : ∀ e f i j, i ∉ input e → j ∉ input f →
    labeling.pattern e i = labeling.pattern f j →
      input e = input f ∧ i = j ∧ labeling.pattern e = labeling.pattern f

namespace RowPartition

variable {A : TypedArray (E := E) coordType varType}
variable {labelType : L → Θ} {masks : Set (Finset C)}

/-- The set of head classes of one actual row. -/
def headBlock (w : A.RowPartition labelType masks) (e : E) : Set L :=
  {x | ∃ i, i ∉ w.input e ∧ w.labeling.pattern e i = x}

/-- A row produces a head class that another row uses as an input. -/
def Depends (w : A.RowPartition labelType masks) (e f : E) : Prop :=
  ∃ i, i ∉ w.input e ∧ ∃ j, j ∈ w.input f ∧
    w.labeling.pattern e i = w.labeling.pattern f j

/-- The dependency relation restricted to head blocks. -/
def HeadBlockDepends (w : A.RowPartition labelType masks) (B D : Set L) : Prop :=
  ∃ e f, B = w.headBlock e ∧ D = w.headBlock f ∧ w.Depends e f

/-- Actual head blocks and singleton classes which are never heads. -/
def IsBlock (w : A.RowPartition labelType masks) (B : Set L) : Prop :=
  (∃ e, B = w.headBlock e) ∨
    ∃ x, B = {x} ∧ (∃ v, w.labeling.label v = x) ∧
      ∀ e, x ∉ w.headBlock e

/-- The manuscript's block digraph. Every arc goes from the block of an
input class to the head block of its row. -/
def BlockDepends (w : A.RowPartition labelType masks) (B D : Set L) : Prop :=
  w.IsBlock B ∧ ∃ e, D = w.headBlock e ∧
    ∃ i, i ∈ w.input e ∧ w.labeling.pattern e i ∈ B

theorem headBlock_nonempty (w : A.RowPartition labelType masks) (e : E) :
    (w.headBlock e).Nonempty := by
  obtain ⟨i, hi⟩ := w.has_head e
  exact ⟨w.labeling.pattern e i, i, hi, rfl⟩

theorem data_eq_of_headBlock_eq (w : A.RowPartition labelType masks)
    {e f : E} (h : w.headBlock e = w.headBlock f) :
    w.input e = w.input f ∧ w.labeling.pattern e = w.labeling.pattern f := by
  obtain ⟨i, hi⟩ := w.has_head e
  have hmem : w.labeling.pattern e i ∈ w.headBlock f := h ▸ ⟨i, hi, rfl⟩
  obtain ⟨j, hj, heq⟩ := hmem
  obtain ⟨hm, _, hp⟩ := w.shared_head e f i j hi hj heq.symm
  exact ⟨hm, hp⟩

theorem depends_congr (w : A.RowPartition labelType masks)
    {e f e' f' : E} (he : w.headBlock e = w.headBlock e')
    (hf : w.headBlock f = w.headBlock f') :
    w.Depends e f ↔ w.Depends e' f' := by
  obtain ⟨hei, hep⟩ := w.data_eq_of_headBlock_eq he
  obtain ⟨hfi, hfp⟩ := w.data_eq_of_headBlock_eq hf
  simp only [Depends, hei, hep, hfi, hfp]

theorem headBlockDepends_of_depends (w : A.RowPartition labelType masks)
    {e f : E} (h : w.Depends e f) :
    w.HeadBlockDepends (w.headBlock e) (w.headBlock f) :=
  ⟨e, f, rfl, rfl, h⟩

theorem headBlockPath_of_rowPath (w : A.RowPartition labelType masks)
    {e f : E} (h : Relation.TransGen w.Depends e f) :
    Relation.TransGen w.HeadBlockDepends (w.headBlock e) (w.headBlock f) := by
  induction h with
  | single h => exact .single (w.headBlockDepends_of_depends h)
  | tail _ h ih => exact ih.tail (w.headBlockDepends_of_depends h)

theorem rowPath_of_headBlockPath (w : A.RowPartition labelType masks)
    {B D : Set L} (h : Relation.TransGen w.HeadBlockDepends B D) :
    ∀ e f, w.headBlock e = B → w.headBlock f = D →
      Relation.TransGen w.Depends e f := by
  induction h with
  | single h =>
      obtain ⟨a, b, ha, hb, hab⟩ := h
      intro e f he hf
      exact .single ((w.depends_congr (he.trans ha) (hf.trans hb)).mpr hab)
  | tail _ h ih =>
      obtain ⟨a, b, ha, hb, hab⟩ := h
      intro e f he hf
      exact (ih e a he ha.symm).tail
        ((w.depends_congr rfl (hf.trans hb)).mpr hab)

theorem headBlockPath_target (w : A.RowPartition labelType masks)
    {B D : Set L} (h : Relation.TransGen w.HeadBlockDepends B D) :
    ∃ e, D = w.headBlock e := by
  cases h with
  | single h => obtain ⟨_, f, _, hf, _⟩ := h; exact ⟨f, hf⟩
  | tail _ h => obtain ⟨_, f, _, hf, _⟩ := h; exact ⟨f, hf⟩

theorem acyclic_headBlock_iff_rows (w : A.RowPartition labelType masks) :
    Acyclic w.HeadBlockDepends ↔ Acyclic w.Depends := by
  constructor
  · intro h e he
    exact h (w.headBlock e) (w.headBlockPath_of_rowPath he)
  · intro h B hB
    obtain ⟨e, he⟩ := w.headBlockPath_target hB
    exact h e (w.rowPath_of_headBlockPath hB e e he.symm he.symm)

theorem blockDepends_of_headBlockDepends (w : A.RowPartition labelType masks)
    {B D : Set L} (h : w.HeadBlockDepends B D) : w.BlockDepends B D := by
  obtain ⟨e, f, rfl, rfl, i, hi, j, hj, heq⟩ := h
  exact ⟨Or.inl ⟨e, rfl⟩, f, rfl, j, hj, i, hi, heq⟩

theorem headBlockDepends_of_blockDepends (w : A.RowPartition labelType masks)
    {B D : Set L} (hB : ∃ e, B = w.headBlock e) (h : w.BlockDepends B D) :
    w.HeadBlockDepends B D := by
  obtain ⟨e, he⟩ := hB
  obtain ⟨_, f, hf, j, hj, hmem⟩ := h
  obtain ⟨i, hi, heq⟩ := he ▸ hmem
  exact ⟨e, f, he, hf, i, hi, j, hj, heq⟩

theorem blockPath_target (w : A.RowPartition labelType masks)
    {B D : Set L} (h : Relation.TransGen w.BlockDepends B D) :
    ∃ e, D = w.headBlock e := by
  cases h with
  | single h => obtain ⟨_, e, he, _⟩ := h; exact ⟨e, he⟩
  | tail _ h => obtain ⟨_, e, he, _⟩ := h; exact ⟨e, he⟩

theorem headBlockPath_of_blockPath (w : A.RowPartition labelType masks)
    {B D : Set L} (h : Relation.TransGen w.BlockDepends B D)
    (hB : ∃ e, B = w.headBlock e) :
    Relation.TransGen w.HeadBlockDepends B D := by
  induction h with
  | single h => exact .single (w.headBlockDepends_of_blockDepends hB h)
  | tail hp h ih =>
      exact ih.tail (w.headBlockDepends_of_blockDepends (w.blockPath_target hp) h)

theorem blockPath_of_headBlockPath (w : A.RowPartition labelType masks)
    {B D : Set L} (h : Relation.TransGen w.HeadBlockDepends B D) :
    Relation.TransGen w.BlockDepends B D := by
  induction h with
  | single h => exact .single (w.blockDepends_of_headBlockDepends h)
  | tail _ h ih => exact ih.tail (w.blockDepends_of_headBlockDepends h)

/-- Never-head singleton blocks have no incoming arcs, so adding them
does not change whether the graph has a directed cycle. -/
theorem acyclic_blocks_iff_headBlocks (w : A.RowPartition labelType masks) :
    Acyclic w.BlockDepends ↔ Acyclic w.HeadBlockDepends := by
  constructor
  · intro h B hB
    exact h B (w.blockPath_of_headBlockPath hB)
  · intro h B hB
    exact h B (w.headBlockPath_of_blockPath hB (w.blockPath_target hB))

theorem acyclic_blocks_iff_rows (w : A.RowPartition labelType masks) :
    Acyclic w.BlockDepends ↔ Acyclic w.Depends :=
  w.acyclic_blocks_iff_headBlocks.trans w.acyclic_headBlock_iff_rows

/-- Equal complete row patterns must have equal masks. If the masks
differed, (Q2) would force the two head blocks to be disjoint and there
would be a dependency in both directions. -/
theorem input_eq_of_pattern_eq (w : A.RowPartition labelType masks)
    (hacyclic : Acyclic w.Depends) {e f : E}
    (hp : w.labeling.pattern e = w.labeling.pattern f) :
    w.input e = w.input f := by
  classical
  by_contra hne
  have heads_are_inputs {a b : E}
      (hp' : w.labeling.pattern a = w.labeling.pattern b)
      (hne' : w.input a ≠ w.input b) (i : C) (hi : i ∉ w.input a) :
      i ∈ w.input b := by
    by_contra hib
    exact hne' (w.shared_head a b i i hi hib (congrFun hp' i)).1
  obtain ⟨i, hi⟩ := w.has_head e
  obtain ⟨j, hj⟩ := w.has_head f
  have hef : w.Depends e f :=
    ⟨i, hi, i, heads_are_inputs hp hne i hi, congrFun hp i⟩
  have hfe : w.Depends f e :=
    ⟨j, hj, j, heads_are_inputs hp.symm (Ne.symm hne) j hj, congrFun hp.symm j⟩
  exact hacyclic e ((Relation.TransGen.single hef).tail hfe)

/-- Collapse equal row patterns to obtain the finite pattern certificate.
Only the finiteness of the actual row family is needed. -/
theorem exists_acyclic_patternPartition [Fintype E]
    (w : A.RowPartition labelType masks) (hacyclic : Acyclic w.Depends) :
    ∃ p : A.PatternPartition labelType masks, Acyclic p.Depends := by
  classical
  let pats : Finset (C → L) := Finset.univ.image w.labeling.pattern
  let enum : Fin pats.card ≃ ↥pats := pats.equivFin.symm
  have hrep_exists (p : Fin pats.card) :
      ∃ e, w.labeling.pattern e = (enum p).val := by
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp (enum p).property
    exact ⟨e, he⟩
  choose rep hrep using hrep_exists
  let P : A.PatternPartition labelType masks := {
    labeling := w.labeling
    count := pats.card
    pattern := fun p => (enum p).val
    pattern_injective := fun p q h => enum.injective (Subtype.ext h)
    input := fun p => w.input (rep p)
    input_mem := fun p => w.input_mem (rep p)
    covers := by
      intro e
      have hm : w.labeling.pattern e ∈ pats :=
        Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
      let q : ↥pats := ⟨w.labeling.pattern e, hm⟩
      exact ⟨pats.equivFin q, congrArg Subtype.val (pats.equivFin.symm_apply_apply q)⟩
    occurs := fun p => ⟨rep p, hrep p⟩
    head_injective := by
      intro p i hi j hj heq
      exact w.head_injective (rep p) i hi j hj (by simpa only [hrep] using heq)
    head_avoids_input := by
      intro p i hi j hj heq
      exact w.head_avoids_input (rep p) i hi j hj (by simpa only [hrep] using heq)
    shared_head := by
      intro p q i j hi hj heq
      obtain ⟨_, _, hpq⟩ := w.shared_head (rep p) (rep q) i j hi hj
        (by simpa only [hrep] using heq)
      apply enum.injective
      apply Subtype.ext
      simpa only [hrep] using hpq
  }
  have hedge {p q : Fin P.count} (h : P.Depends p q) :
      w.Depends (rep p) (rep q) := by
    obtain ⟨i, hi, j, hj, heq⟩ := h
    exact ⟨i, hi, j, hj, by simpa only [P, hrep] using heq⟩
  have hpath {p q : Fin P.count} (h : Relation.TransGen P.Depends p q) :
      Relation.TransGen w.Depends (rep p) (rep q) := by
    induction h with
    | single h => exact .single (hedge h)
    | tail _ h ih => exact ih.tail (hedge h)
  exact ⟨P, fun p hp => hacyclic (rep p) (hpath hp)⟩

theorem toLayering [Fintype E] (w : A.RowPartition labelType masks)
    (hacyclic : Acyclic w.BlockDepends) : Nonempty (A.Layering labelType masks) := by
  obtain ⟨p, hp⟩ := w.exists_acyclic_patternPartition
    (w.acyclic_blocks_iff_rows.mp hacyclic)
  exact p.toLayering hp

end RowPartition

namespace PatternPartition

variable {A : TypedArray (E := E) coordType varType}
variable {labelType : L → Θ} {masks : Set (Finset C)}

/-- The unique pattern index of one actual row. -/
noncomputable def rowIndex (w : A.PatternPartition labelType masks) (e : E) :
    Fin w.count := Classical.choose (w.covers e)

theorem rowIndex_pattern (w : A.PatternPartition labelType masks) (e : E) :
    w.pattern (w.rowIndex e) = w.labeling.pattern e :=
  Classical.choose_spec (w.covers e)

/-- Give each actual row the mask of its complete pattern. -/
noncomputable def toRowPartition (w : A.PatternPartition labelType masks)
    (hheads : ∀ I ∈ masks, ∃ i, i ∉ I) : A.RowPartition labelType masks where
  labeling := w.labeling
  input := fun e => w.input (w.rowIndex e)
  input_mem := fun e => w.input_mem (w.rowIndex e)
  has_head := fun e => hheads _ (w.input_mem (w.rowIndex e))
  head_injective := by
    intro e i hi j hj heq
    exact w.head_injective (w.rowIndex e) i hi j hj
      (by simpa only [rowIndex_pattern] using heq)
  head_avoids_input := by
    intro e i hi j hj heq
    exact w.head_avoids_input (w.rowIndex e) i hi j hj
      (by simpa only [rowIndex_pattern] using heq)
  shared_head := by
    intro e f i j hi hj heq
    have heq' : w.pattern (w.rowIndex e) i = w.pattern (w.rowIndex f) j := by
      simpa only [rowIndex_pattern] using heq
    have hidx := w.shared_head (w.rowIndex e) (w.rowIndex f) i j hi hj heq'
    have hj' : j ∉ w.input (w.rowIndex e) := by rw [hidx]; exact hj
    rw [← hidx] at heq'
    refine ⟨congrArg w.input hidx, w.head_injective (w.rowIndex e) i hi j hj' heq', ?_⟩
    simpa only [rowIndex_pattern] using congrArg w.pattern hidx

theorem toRowPartition_acyclic_rows (w : A.PatternPartition labelType masks)
    (hacyclic : Acyclic w.Depends) (hheads : ∀ I ∈ masks, ∃ i, i ∉ I) :
    Acyclic (w.toRowPartition hheads).Depends := by
  have hedge {e f : E} (h : (w.toRowPartition hheads).Depends e f) :
      w.Depends (w.rowIndex e) (w.rowIndex f) := by
    obtain ⟨i, hi, j, hj, heq⟩ := h
    exact ⟨i, hi, j, hj, by simpa only [toRowPartition, rowIndex_pattern] using heq⟩
  have hpath {e f : E}
      (h : Relation.TransGen (w.toRowPartition hheads).Depends e f) :
      Relation.TransGen w.Depends (w.rowIndex e) (w.rowIndex f) := by
    induction h with
    | single h => exact .single (hedge h)
    | tail _ h ih => exact ih.tail (hedge h)
  intro e he
  exact hacyclic (w.rowIndex e) (hpath he)

theorem toRowPartition_acyclic_blocks (w : A.PatternPartition labelType masks)
    (hacyclic : Acyclic w.Depends) (hheads : ∀ I ∈ masks, ∃ i, i ∉ I) :
    Acyclic (w.toRowPartition hheads).BlockDepends :=
  (w.toRowPartition hheads).acyclic_blocks_iff_rows.mpr
    (w.toRowPartition_acyclic_rows hacyclic hheads)

end PatternPartition

/-- The manuscript's partition criterion, with actual rowwise masks and
the full block digraph, including never-head singleton classes. -/
theorem layering_iff_acyclic_rowPartition [Fintype E]
    (A : TypedArray (E := E) coordType varType)
    (labelType : L → Θ) (masks : Set (Finset C))
    (hheads : ∀ I ∈ masks, ∃ i, i ∉ I) :
    Nonempty (A.Layering labelType masks) ↔
      ∃ w : A.RowPartition labelType masks, Acyclic w.BlockDepends := by
  constructor
  · rintro ⟨w⟩
    let p := w.toPatternPartition
    exact ⟨p.toRowPartition hheads,
      p.toRowPartition_acyclic_blocks w.toPatternPartition_acyclic hheads⟩
  · rintro ⟨w, hw⟩
    exact w.toLayering hw

end TypedArray
end GeneralUniformTuran
