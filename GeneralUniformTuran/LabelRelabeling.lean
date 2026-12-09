module

public import GeneralUniformTuran.TypedArray
public import Mathlib.Data.Fintype.EquivFin

/-!
# Changing the names of labels

An injective, type-preserving renaming preserves the full layering witness,
including the ordering of distinct complete patterns. In particular, finite
tree colors can be numbered by natural numbers without changing the face
layering condition used in the main statement.
-/

@[expose] public section

namespace GeneralUniformTuran

universe uC uV uE uT uL uL' uK

variable {C : Type uC} {V : Type uV} {E : Type uE} {Θ : Type uT}
variable {L : Type uL} {L' : Type uL'} {K : Type uK}

namespace PatternStage

def mapLabels (f : L ↪ L') (s : PatternStage C L) : PatternStage C L' :=
  ⟨fun i => f (s.pattern i), s.input⟩

theorem mapLabels_addToSeen (f : L ↪ L') (s : PatternStage C L) (seen : Set L) :
    (s.mapLabels f).addToSeen (f '' seen) = f '' s.addToSeen seen := by
  ext x
  simp only [addToSeen, mapLabels, Set.mem_union, Set.mem_image, Set.mem_range]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨y, Or.inl hy, rfl⟩
    · exact ⟨s.pattern i, Or.inr ⟨i, rfl⟩, rfl⟩
  · rintro ⟨y, hy | ⟨i, rfl⟩, rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨i, rfl⟩

theorem IsFresh.mapLabels (f : L ↪ L') {s : PatternStage C L} {seen : Set L}
    (h : s.IsFresh seen) : (s.mapLabels f).IsFresh (f '' seen) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj heq
    exact h.head_injective i hi j hj (f.injective heq)
  · intro i hi j hj heq
    exact h.head_avoids_input i hi j hj (f.injective heq)
  · intro i hi
    rintro ⟨x, hx, heq⟩
    have hxi : x = s.pattern i := f.injective heq
    exact h.head_avoids_seen i hi (hxi ▸ hx)

end PatternStage

namespace FreshSequence

variable {coordType : C → Θ} {labelType : L → Θ} {labelType' : L' → Θ}
variable {masks : Set (Finset C)}

theorem mapLabels (f : L ↪ L') (hf : ∀ x, labelType' (f x) = labelType x)
    {seen : Set L} {stages : List (PatternStage C L)}
    (h : FreshSequence coordType labelType masks seen stages) :
    FreshSequence coordType labelType' masks (f '' seen)
      (stages.map (PatternStage.mapLabels f)) := by
  induction stages generalizing seen with
  | nil => trivial
  | cons s ss ih =>
      obtain ⟨hm, ht, hlocal, hrest⟩ := h
      refine ⟨hm, ?_, hlocal.mapLabels f, ?_⟩
      · intro i
        exact (hf (s.pattern i)).trans (ht i)
      · rw [s.mapLabels_addToSeen f seen]
        exact ih hrest

end FreshSequence

namespace TypedArray.Layering

variable {coordType : C → Θ} {varType : V → Θ}
variable {labelType : L → Θ} {labelType' : L' → Θ}
variable {A : TypedArray (E := E) coordType varType} {masks : Set (Finset C)}

def mapLabels (w : A.Layering labelType masks) (f : L ↪ L')
    (hf : ∀ x, labelType' (f x) = labelType x) : A.Layering labelType' masks where
  labeling :=
    { label := fun v => f (w.labeling.label v)
      wellTyped := fun v => (hf (w.labeling.label v)).trans (w.labeling.wellTyped v) }
  stages := w.stages.map (PatternStage.mapLabels f)
  distinct := by
    have hinj : Function.Injective (fun p : C → L => fun i => f (p i)) := by
      intro p q hpq
      funext i
      exact f.injective (congrFun hpq i)
    simpa only [List.map_map, Function.comp_def, PatternStage.mapLabels] using
      w.distinct.map hinj
  covers := by
    intro e
    obtain ⟨s, hs, heq⟩ := w.covers e
    refine ⟨s.mapLabels f, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
    funext i
    exact congrArg f (congrFun heq i)
  occurs := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    obtain ⟨e, heq⟩ := w.occurs t ht
    refine ⟨e, ?_⟩
    funext i
    exact congrArg f (congrFun heq i)
  fresh := by
    simpa only [Set.image_empty] using FreshSequence.mapLabels f hf w.fresh

/-- Number finite colors while retaining their type tags. -/
noncomputable def numberColors [Fintype K]
    (w : A.Layering (Prod.fst : Θ × K → Θ) masks) :
    A.Layering (Prod.fst : Θ × ℕ → Θ) masks := by
  let f : Θ × K ↪ Θ × ℕ :=
    { toFun := fun x => (x.1, (Fintype.equivFin K x.2).val)
      inj' := by
        intro x y hxy
        apply Prod.ext
        · exact congrArg (fun z : Θ × ℕ => z.1) hxy
        · apply (Fintype.equivFin K).injective
          apply Fin.ext
          exact congrArg (fun z : Θ × ℕ => z.2) hxy }
  exact w.mapLabels f (fun _ => rfl)

end TypedArray.Layering
end GeneralUniformTuran
