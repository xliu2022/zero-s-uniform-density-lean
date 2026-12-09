module

public import GeneralUniformTuran.TypedArray

/-!
# Positive-completion palettes and the greedy admission theorem

The positivity hypothesis is stated as the existence of a completion for every
typed input. For finite nonempty color alphabets this is precisely the strict
positivity of the minimum completion degree. No numerical lower bound is needed
for the greedy argument.
-/

@[expose] public section

namespace GeneralUniformTuran

universe uC uV uE uT uL uK

variable {C : Type uC} {V : Type uV} {E : Type uE}
variable {Θ : Type uT} {L : Type uL} {K : Type uK}

/-- A palette consists of allowed, correctly typed complete tuples. -/
structure TypedPalette (coordType : C → Θ) (colorType : K → Θ) where
  allowed : Set (C → K)
  wellTyped : ∀ p ∈ allowed, WellTyped coordType colorType p

namespace TypedPalette

variable {coordType : C → Θ} {colorType : K → Θ}

/-- Each allowed input assignment has at least one complete extension.
The arbitrary values outside the input mask do not constrain the extension. -/
def HasPositiveCompletion (P : TypedPalette coordType colorType)
    (masks : Set (Finset C)) : Prop :=
  ∀ I ∈ masks, ∀ a : C → K, WellTyped coordType colorType a →
    ∃ b ∈ P.allowed, ∀ i ∈ I, b i = a i

end TypedPalette

namespace TypedArray

variable {coordType : C → Θ} {varType : V → Θ} {colorType : K → Θ}

/-- A single type-preserving color is chosen for each actual variable. -/
def Admits (A : TypedArray (E := E) coordType varType)
    (P : TypedPalette coordType colorType) : Prop :=
  ∃ χ : V → K, (∀ v, colorType (χ v) = varType v) ∧
    ∀ e, (fun i => χ (A.row e i)) ∈ P.allowed

end TypedArray

namespace PatternStage

variable {coordType : C → Θ} {labelType : L → Θ} {colorType : K → Θ}

/-- Completing one stage changes only its fresh head labels. -/
theorem extend_coloring (s : PatternStage C L) {seen : Set L}
    (htyped : WellTyped coordType labelType s.pattern) (hfresh : s.IsFresh seen)
    (P : TypedPalette coordType colorType) {masks : Set (Finset C)}
    (hP : P.HasPositiveCompletion masks) (hmask : s.input ∈ masks)
    (f : L → K) (hf : ∀ x, colorType (f x) = labelType x) :
    ∃ g : L → K, (∀ x, colorType (g x) = labelType x) ∧
      (∀ x ∈ seen, g x = f x) ∧ (fun i => g (s.pattern i)) ∈ P.allowed := by
  classical
  have ha : WellTyped coordType colorType (fun i => f (s.pattern i)) := by
    intro i
    exact (hf (s.pattern i)).trans (htyped i)
  obtain ⟨b, hb, hinput⟩ := hP s.input hmask (fun i => f (s.pattern i)) ha
  let head (x : L) : Prop := ∃ i, i ∉ s.input ∧ s.pattern i = x
  let g (x : L) : K := if hx : head x then b (Classical.choose hx) else f x
  have g_head (i : C) (hi : i ∉ s.input) : g (s.pattern i) = b i := by
    have hx : head (s.pattern i) := ⟨i, hi, rfl⟩
    have hc := Classical.choose_spec hx
    have heq : Classical.choose hx = i :=
      hfresh.head_injective _ hc.1 i hi hc.2
    simp only [g, dite_eq_left hx, heq]
  have g_input (i : C) (hi : i ∈ s.input) : g (s.pattern i) = b i := by
    have hx : ¬ head (s.pattern i) := by
      rintro ⟨j, hj, hji⟩
      exact hfresh.head_avoids_input j hj i hi hji
    simp only [g, dite_eq_right hx]
    exact (hinput i hi).symm
  have g_pattern : (fun i => g (s.pattern i)) = b := by
    funext i
    by_cases hi : i ∈ s.input
    · exact g_input i hi
    · exact g_head i hi
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : head x
    · have hc := Classical.choose_spec hx
      simp only [g, dite_eq_left hx]
      calc
        colorType (b (Classical.choose hx)) = coordType (Classical.choose hx) :=
          P.wellTyped b hb _
        _ = labelType (s.pattern (Classical.choose hx)) := (htyped _).symm
        _ = labelType x := congrArg labelType hc.2
    · simp only [g, dite_eq_right hx]
      exact hf x
  · intro x hx
    have hn : ¬ head x := by
      rintro ⟨i, hi, hix⟩
      exact hfresh.head_avoids_seen i hi (hix.symm ▸ hx)
    simp only [g, dite_eq_right hn]
  · rw [g_pattern]
    exact hb

end PatternStage

namespace FreshSequence

variable {coordType : C → Θ} {labelType : L → Θ} {colorType : K → Θ}

/-- A finite fresh-head sequence can be realized without changing any color
already fixed on the initial set of labels. -/
theorem admits_preserving {masks : Set (Finset C)}
    (P : TypedPalette coordType colorType) (hP : P.HasPositiveCompletion masks)
    {seen : Set L} {stages : List (PatternStage C L)}
    (h : FreshSequence coordType labelType masks seen stages)
    (f : L → K) (hf : ∀ x, colorType (f x) = labelType x) :
    ∃ g : L → K, (∀ x, colorType (g x) = labelType x) ∧
      (∀ x ∈ seen, g x = f x) ∧
      ∀ s ∈ stages, (fun i => g (s.pattern i)) ∈ P.allowed := by
  induction stages generalizing seen f with
  | nil =>
      refine ⟨f, hf, ?_, ?_⟩
      · intro x hx
        rfl
      · intro s hs
        exact False.elim (List.not_mem_nil hs)
  | cons s ss ih =>
      obtain ⟨hmask, htyped, hfresh, hrest⟩ := h
      obtain ⟨f', hf', hkeep, hcurrent⟩ :=
        s.extend_coloring htyped hfresh P hP hmask f hf
      obtain ⟨g, hg, hkeep', hfuture⟩ := ih hrest f' hf'
      refine ⟨g, hg, ?_, ?_⟩
      · intro x hx
        exact (hkeep' x (Or.inl hx)).trans (hkeep x hx)
      · intro t ht
        rcases List.mem_cons.mp ht with hts | ht
        · subst t
          have heq : (fun i => g (s.pattern i)) = (fun i => f' (s.pattern i)) := by
            funext i
            exact hkeep' (s.pattern i) (Or.inr ⟨i, rfl⟩)
          rw [heq]
          exact hcurrent
        · exact hfuture t ht

end FreshSequence

namespace TypedArray.Layering

variable {coordType : C → Θ} {varType : V → Θ}
variable {labelType : L → Θ} {colorType : K → Θ}
variable {A : TypedArray (E := E) coordType varType} {masks : Set (Finset C)}

/-- The greedy palette lemma (Lemma 2.1 in the manuscript).
Surjectivity of `colorType` says that every type has an available color. -/
theorem admits (w : A.Layering labelType masks)
    (P : TypedPalette coordType colorType) (hP : P.HasPositiveCompletion masks)
    (hcolors : Function.Surjective colorType) : A.Admits P := by
  classical
  let f (x : L) : K := Classical.choose (hcolors (labelType x))
  have hf : ∀ x, colorType (f x) = labelType x := by
    intro x
    exact Classical.choose_spec (hcolors (labelType x))
  obtain ⟨g, hg, _, hstages⟩ := FreshSequence.admits_preserving P hP w.fresh f hf
  refine ⟨fun v => g (w.labeling.label v), ?_, ?_⟩
  · intro v
    exact (hg (w.labeling.label v)).trans (w.labeling.wellTyped v)
  · intro e
    obtain ⟨s, hs, heq⟩ := w.covers e
    have hallowed := hstages s hs
    rw [heq] at hallowed
    exact hallowed

end TypedArray.Layering

end GeneralUniformTuran
