module

public import GeneralUniformTuran.TypedArray

/-!
# The exposure order forced by fresh heads

At a cut of a fresh sequence, expose all labels that are never heads and all
heads produced in the prefix. Every earlier pattern is then determined. In
the next pattern the exposed coordinates are exactly its inputs. These
statements are derived from freshness; they are not assumptions on a chosen
stage assignment. The prefix formulation also covers unused and initial
labels without assigning arbitrary numerical stage indices.
-/

@[expose] public section

namespace GeneralUniformTuran

universe uC uV uE uT uL

variable {C : Type uC} {V : Type uV} {E : Type uE}
  {Θ : Type uT} {L : Type uL}

namespace FreshSequence

variable {coordType : C → Θ} {labelType : L → Θ}
  {masks : Set (Finset C)}

/-- Every listed pattern retains its own separation between heads and inputs. -/
theorem head_avoids_own_input {seen : Set L} {stages : List (PatternStage C L)}
    (h : FreshSequence coordType labelType masks seen stages)
    {s : PatternStage C L} (hs : s ∈ stages)
    {i j : C} (hi : i ∉ s.input) (hj : j ∈ s.input) :
    s.pattern i ≠ s.pattern j := by
  induction stages generalizing seen with
  | nil => exact False.elim (List.not_mem_nil hs)
  | cons t ts ih =>
      obtain ⟨_, _, hfresh, hrest⟩ := h
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hfresh.head_avoids_input i hi j hj
      · exact ih hrest hs

/-- A head in a suffix differs from every coordinate label in its prefix. -/
theorem head_avoids_prefix {seen : Set L} {before after : List (PatternStage C L)}
    (h : FreshSequence coordType labelType masks seen (before ++ after))
    {s t : PatternStage C L} (hs : s ∈ after) (ht : t ∈ before)
    {i : C} (hi : i ∉ s.input) (j : C) : s.pattern i ≠ t.pattern j := by
  induction before generalizing seen with
  | nil => exact False.elim (List.not_mem_nil ht)
  | cons u us ih =>
      obtain ⟨_, _, _, hrest⟩ := h
      rcases List.mem_cons.mp ht with rfl | ht
      · intro heq
        exact head_avoids_initial hrest (List.mem_append.mpr (Or.inr hs)) hi
          (Or.inr ⟨j, heq.symm⟩)
      · exact ih hrest ht

/-- If a current input label is ever a head, its producer lies in the strict
prefix. It cannot be a current or a future head. -/
theorem input_head_in_prefix {seen : Set L}
    {before after : List (PatternStage C L)} {s t : PatternStage C L}
    (h : FreshSequence coordType labelType masks seen (before ++ s :: after))
    (ht : t ∈ before ++ s :: after)
    {i j : C} (hi : i ∉ t.input) (hj : j ∈ s.input)
    (heq : t.pattern i = s.pattern j) : t ∈ before := by
  rcases List.mem_append.mp ht with ht | ht
  · exact ht
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact False.elim
        (head_avoids_own_input h (List.mem_append.mpr (Or.inr (List.mem_cons_self)))
          hi hj heq)
    · have h' : FreshSequence coordType labelType masks seen ((before ++ [s]) ++ after) := by
        simpa only [List.append_assoc, List.singleton_append] using h
      exact False.elim (head_avoids_prefix h' ht
        (List.mem_append.mpr (Or.inr (List.mem_singleton_self s))) hi j heq)

end FreshSequence

namespace LayeringExposure

/-- All labels produced as heads somewhere in the indicated list. -/
def headLabels (stages : List (PatternStage C L)) : Set L :=
  {l | ∃ s ∈ stages, ∃ i, i ∉ s.input ∧ s.pattern i = l}

/-- After a prefix, initial labels and the heads of the prefix are exposed. -/
def oldLabels (stages before : List (PatternStage C L)) : Set L :=
  (headLabels stages)ᶜ ∪ headLabels before

variable {coordType : C → Θ} {labelType : L → Θ}
  {masks : Set (Finset C)}

/-- Every coordinate of every earlier pattern is already exposed. -/
theorem earlier_pattern_old {seen : Set L}
    {before after : List (PatternStage C L)}
    (h : FreshSequence coordType labelType masks seen (before ++ after))
    {s : PatternStage C L} (hs : s ∈ before) (i : C) :
    s.pattern i ∈ oldLabels (before ++ after) before := by
  classical
  by_cases hhead : s.pattern i ∈ headLabels (before ++ after)
  · obtain ⟨t, ht, j, hj, heq⟩ := hhead
    rcases List.mem_append.mp ht with ht | ht
    · exact Or.inr ⟨t, ht, j, hj, heq⟩
    · exact False.elim (FreshSequence.head_avoids_prefix h ht hs hj i heq)
  · exact Or.inl hhead

/-- Every current input has already been exposed. -/
theorem input_old {seen : Set L} {before after : List (PatternStage C L)}
    {s : PatternStage C L}
    (h : FreshSequence coordType labelType masks seen (before ++ s :: after))
    {i : C} (hi : i ∈ s.input) :
    s.pattern i ∈ oldLabels (before ++ s :: after) before := by
  classical
  by_cases hhead : s.pattern i ∈ headLabels (before ++ s :: after)
  · obtain ⟨t, ht, j, hj, heq⟩ := hhead
    exact Or.inr ⟨t, FreshSequence.input_head_in_prefix h ht hj hi heq, j, hj, heq⟩
  · exact Or.inl hhead

/-- Every current head is still unexposed. -/
theorem head_not_old {seen : Set L} {before after : List (PatternStage C L)}
    {s : PatternStage C L}
    (h : FreshSequence coordType labelType masks seen (before ++ s :: after))
    {i : C} (hi : i ∉ s.input) :
    s.pattern i ∉ oldLabels (before ++ s :: after) before := by
  intro hold
  rcases hold with hnever | ⟨t, ht, j, hj, heq⟩
  · exact hnever ⟨s, List.mem_append.mpr (Or.inr List.mem_cons_self), i, hi, rfl⟩
  · exact FreshSequence.head_avoids_prefix h List.mem_cons_self ht hi j heq.symm

/-- At the current stage the unexposed coordinates are exactly its heads. -/
theorem current_not_old_iff_head {seen : Set L}
    {before after : List (PatternStage C L)} {s : PatternStage C L}
    (h : FreshSequence coordType labelType masks seen (before ++ s :: after)) (i : C) :
    s.pattern i ∉ oldLabels (before ++ s :: after) before ↔ i ∉ s.input := by
  constructor
  · intro hnot hi
    exact hnot (input_old h hi)
  · exact head_not_old h

/-- Equivalently, exactly the current input coordinates are already exposed. -/
theorem current_old_iff_input {seen : Set L}
    {before after : List (PatternStage C L)} {s : PatternStage C L}
    (h : FreshSequence coordType labelType masks seen (before ++ s :: after)) (i : C) :
    s.pattern i ∈ oldLabels (before ++ s :: after) before ↔ i ∈ s.input := by
  classical
  exact not_iff_not.mp (current_not_old_iff_head h i)

/-- An actual face variable is exposed according to its label. -/
noncomputable def oldVariables [Fintype V] (label : V → L)
    (stages before : List (PatternStage C L)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => label v ∈ oldLabels stages before)

@[simp] theorem mem_oldVariables [Fintype V] (label : V → L)
    (stages before : List (PatternStage C L)) (v : V) :
    v ∈ oldVariables label stages before ↔ label v ∈ oldLabels stages before := by
  classical
  simp [oldVariables]

end LayeringExposure

namespace TypedArray.Layering

variable {coordType : C → Θ} {varType : V → Θ}
  {A : TypedArray (E := E) coordType varType}
  {labelType : L → Θ} {masks : Set (Finset C)}

/-- For an actual row of the current type, membership in the exposed variable
set is exactly membership in the input mask. -/
theorem current_row_old_iff_input [Fintype V] (w : A.Layering labelType masks)
    (e : E) {before after : List (PatternStage C L)} {s : PatternStage C L}
    (hstages : w.stages = before ++ s :: after)
    (hpattern : w.labeling.pattern e = s.pattern) (i : C) :
    A.row e i ∈ LayeringExposure.oldVariables w.labeling.label w.stages before ↔
      i ∈ s.input := by
  rw [LayeringExposure.mem_oldVariables, hstages]
  change w.labeling.pattern e i ∈
    LayeringExposure.oldLabels (before ++ s :: after) before ↔ _
  rw [hpattern]
  exact LayeringExposure.current_old_iff_input (hstages ▸ w.fresh) i

/-- All coordinates of a row whose pattern lies in the prefix have been exposed. -/
theorem earlier_row_old [Fintype V] (w : A.Layering labelType masks)
    (e : E) {before after : List (PatternStage C L)} {s : PatternStage C L}
    (hstages : w.stages = before ++ after) (hs : s ∈ before)
    (hpattern : w.labeling.pattern e = s.pattern) (i : C) :
    A.row e i ∈ LayeringExposure.oldVariables w.labeling.label w.stages before := by
  rw [LayeringExposure.mem_oldVariables, hstages]
  change w.labeling.pattern e i ∈ LayeringExposure.oldLabels (before ++ after) before
  rw [hpattern]
  exact LayeringExposure.earlier_pattern_old (hstages ▸ w.fresh) hs i

end TypedArray.Layering
end GeneralUniformTuran
