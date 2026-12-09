module

public import GeneralUniformTuran.FaceLayered
public import GeneralUniformTuran.LayeringStages
public import GeneralUniformTuran.ProductExposure

/-!
# Freezing the actual face variables of a layered hypergraph

The finite spaces and laws are indexed by actual proper faces, not by their
abstract labels. The layering decides which actual coordinates are exposed.
For a current edge, supported input completion gives its genuine conditional
marginal in the remaining product law. Every earlier edge, and the event that
all earlier edges succeed, is determined by the old coordinates.
-/

@[expose] public section

namespace GeneralUniformTuran.LayeredProductModel

open UniformTuran UniformTuran.Probability ProductExposure
open scoped Classical

noncomputable section

variable {r n : ℕ} (F : UHypergraph r (Fin n))

/-- The distinct proper coordinate faces of one edge occupy distinct actual
face variables, including when the coordinates have different ranks. -/
def orderedFaceEmbedding (e : {e // e ∈ F.edges}) :
    ProperCoordinate r ↪ ActualFace r n where
  toFun := orderedFace F e
  inj' := by
    intro A B h
    apply Subtype.ext
    exact Finset.map_injective _ (congrArg Subtype.val h)

@[simp] theorem orderedFaceEmbedding_apply (e : {e // e ∈ F.edges})
    (A : ProperCoordinate r) : orderedFaceEmbedding F e A = orderedFace F e A := rfl

/-- The values inspected by a single indexed edge kernel. -/
abbrev EdgeValues (Cell : ActualFace r n → Type*) (e : {e // e ∈ F.edges}) :=
  (A : ProperCoordinate r) → Cell (orderedFace F e A)

/-- Each edge has its own event rule on its actual proper-face variables. -/
abbrev Kernels (Cell : ActualFace r n → Type*) :=
  (e : {e // e ∈ F.edges}) → EdgeValues F Cell e → Prop

def rowValues {Cell : ActualFace r n → Type*} (e : {e // e ∈ F.edges})
    (x : (A : ActualFace r n) → Cell A) : EdgeValues F Cell e :=
  fun A => x (orderedFace F e A)

def edgeEvent {Cell : ActualFace r n → Type*} (kernel : Kernels F Cell)
    (e : {e // e ∈ F.edges}) (x : (A : ActualFace r n) → Cell A) : Prop :=
  kernel e (rowValues F e x)

variable {F}
variable {L : Type*} {labelType : L → Fin r}
  {masks : Set (Finset (ProperCoordinate r))}

/-- The exposed coordinates are actual faces carrying initial or earlier head labels. -/
def exposedFaces (w : (faceArray F).Layering labelType masks)
    (before : List (PatternStage (ProperCoordinate r) L)) : Finset (ActualFace r n) :=
  LayeringExposure.oldVariables w.labeling.label w.stages before

abbrev OldValues (Cell : ActualFace r n → Type*)
    (w : (faceArray F).Layering labelType masks)
    (before : List (PatternStage (ProperCoordinate r) L)) :=
  Old (β := Cell) (exposedFaces w before)

abbrev FutureValues (Cell : ActualFace r n → Type*)
    (w : (faceArray F).Layering labelType masks)
    (before : List (PatternStage (ProperCoordinate r) L)) :=
  Future (β := Cell) (exposedFaces w before)

/-- Freshness identifies the local input mask with the actual exposed faces. -/
theorem current_input_iff_exposed (w : (faceArray F).Layering labelType masks)
    (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after)
    (hpattern : w.labeling.pattern e = s.pattern) (A : ProperCoordinate r) :
    A ∈ s.input ↔ orderedFace F e A ∈ exposedFaces w before :=
  (w.current_row_old_iff_input e hstages hpattern A).symm

/-- The input of a current edge is read from its actual exposed face variables. -/
def currentInput {Cell : ActualFace r n → Type*}
    (w : (faceArray F).Layering labelType masks) (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after)
    (hpattern : w.labeling.pattern e = s.pattern) (old : OldValues Cell w before) :
    Old (β := fun A => Cell (orderedFace F e A)) s.input :=
  fun A => old (inputEmbedding (exposedFaces w before) s.input
    (orderedFaceEmbedding F e) (current_input_iff_exposed w e hstages hpattern) A)

section Current

variable {Cell : ActualFace r n → Type*} [∀ A, Fintype (Cell A)]

/-- A supported old atom induces a supported input for every current edge. -/
theorem current_input_weight_pos (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (w : (faceArray F).Layering labelType masks) (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after)
    (hpattern : w.labeling.pattern e = s.pattern) (old : OldValues Cell w before)
    (hold : 0 < (oldLaw μ (exposedFaces w before)).weight old) :
    0 < (oldLaw (fun A => μ (orderedFace F e A)) s.input).weight
      (currentInput w e hstages hpattern old) :=
  frozen_input_weight_pos μ (exposedFaces w before) s.input (orderedFaceEmbedding F e)
    (current_input_iff_exposed w e hstages hpattern) old hold

/-- Averaging a current actual edge after exposure is exactly averaging over
its head faces with their original, possibly different, probability laws. -/
theorem current_edge_prob_eq (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (kernel : Kernels F Cell) (w : (faceArray F).Layering labelType masks)
    (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after)
    (hpattern : w.labeling.pattern e = s.pattern) (old : OldValues Cell w before) :
    (futureLaw μ (exposedFaces w before)).prob (fun future =>
      edgeEvent F kernel e (assemble (exposedFaces w before) old future)) =
      (futureLaw (fun A => μ (orderedFace F e A)) s.input).prob (fun heads =>
        kernel e (assemble s.input (currentInput w e hstages hpattern old) heads)) :=
  prob_frozen_kernel_eq μ (exposedFaces w before) s.input (orderedFaceEmbedding F e)
    (current_input_iff_exposed w e hstages hpattern) old (kernel e)

/-- Supported-input completion gives the actual conditional marginal of a
current edge on every positive-mass old atom. -/
theorem current_edge_prob_ge (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (kernel : Kernels F Cell) (w : (faceArray F).Layering labelType masks)
    (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after)
    (hpattern : w.labeling.pattern e = s.pattern) (old : OldValues Cell w before)
    (hold : 0 < (oldLaw μ (exposedFaces w before)).weight old) (ρ : ℝ)
    (hcomplete : ∀ input,
      0 < (oldLaw (fun A => μ (orderedFace F e A)) s.input).weight input →
        ρ ≤ (futureLaw (fun A => μ (orderedFace F e A)) s.input).prob
          (fun heads => kernel e (assemble s.input input heads))) :
    ρ ≤ (futureLaw μ (exposedFaces w before)).prob (fun future =>
      edgeEvent F kernel e (assemble (exposedFaces w before) old future)) :=
  prob_frozen_kernel_ge μ (exposedFaces w before) s.input (orderedFaceEmbedding F e)
    (current_input_iff_exposed w e hstages hpattern) old hold (kernel e) ρ hcomplete

end Current

section Earlier

variable {Cell : ActualFace r n → Type*}

/-- Every proper face of an earlier edge belongs to the actual exposed block. -/
theorem earlier_face_exposed (w : (faceArray F).Layering labelType masks)
    (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ after) (hs : s ∈ before)
    (hpattern : w.labeling.pattern e = s.pattern) (A : ProperCoordinate r) :
    orderedFace F e A ∈ exposedFaces w before :=
  w.earlier_row_old e hstages hs hpattern A

/-- An earlier edge's entire local value vector can be read from old variables. -/
def earlierValues (w : (faceArray F).Layering labelType masks) (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ after) (hs : s ∈ before)
    (hpattern : w.labeling.pattern e = s.pattern) (old : OldValues Cell w before) :
    EdgeValues F Cell e :=
  fun A => old ⟨orderedFace F e A, earlier_face_exposed w e hstages hs hpattern A⟩

/-- Changing unexposed variables cannot change the input vector of an earlier edge. -/
theorem earlier_values_assemble (w : (faceArray F).Layering labelType masks)
    (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ after) (hs : s ∈ before)
    (hpattern : w.labeling.pattern e = s.pattern)
    (old : OldValues Cell w before) (future : FutureValues Cell w before) :
    rowValues F e (assemble (exposedFaces w before) old future) =
      earlierValues w e hstages hs hpattern old := by
  funext A
  exact assemble_old (exposedFaces w before) old future
    ⟨orderedFace F e A, earlier_face_exposed w e hstages hs hpattern A⟩

/-- The event for an earlier edge is determined entirely by the old assignment. -/
theorem earlier_edge_assemble (kernel : Kernels F Cell)
    (w : (faceArray F).Layering labelType masks) (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ after) (hs : s ∈ before)
    (hpattern : w.labeling.pattern e = s.pattern)
    (old : OldValues Cell w before) (future : FutureValues Cell w before) :
    edgeEvent F kernel e (assemble (exposedFaces w before) old future) =
      kernel e (earlierValues w e hstages hs hpattern old) :=
  congrArg (kernel e) (earlier_values_assemble w e hstages hs hpattern old future)

/-- Success on every edge whose complete pattern occurs in the prefix. -/
def prefixSuccess (kernel : Kernels F Cell)
    (w : (faceArray F).Layering labelType masks)
    (before : List (PatternStage (ProperCoordinate r) L))
    (x : (A : ActualFace r n) → Cell A) : Prop :=
  ∀ (e : {e // e ∈ F.edges}) (s : PatternStage (ProperCoordinate r) L),
    s ∈ before → w.labeling.pattern e = s.pattern → edgeEvent F kernel e x

/-- Success on all actual edges of the current complete pattern. -/
def stageSuccess (kernel : Kernels F Cell)
    (w : (faceArray F).Layering labelType masks)
    (s : PatternStage (ProperCoordinate r) L)
    (x : (A : ActualFace r n) → Cell A) : Prop :=
  ∀ e : {e // e ∈ F.edges}, w.labeling.pattern e = s.pattern → edgeEvent F kernel e x

@[simp] theorem prefixSuccess_nil (kernel : Kernels F Cell)
    (w : (faceArray F).Layering labelType masks) (x : (A : ActualFace r n) → Cell A) :
    prefixSuccess kernel w [] x := by
  intro e s hs
  exact False.elim (List.not_mem_nil hs)

/-- Appending a pattern adds exactly its current requirements. -/
theorem prefixSuccess_append_singleton_iff (kernel : Kernels F Cell)
    (w : (faceArray F).Layering labelType masks)
    (before : List (PatternStage (ProperCoordinate r) L))
    (s : PatternStage (ProperCoordinate r) L) (x : (A : ActualFace r n) → Cell A) :
    prefixSuccess kernel w (before ++ [s]) x ↔
      prefixSuccess kernel w before x ∧ stageSuccess kernel w s x := by
  constructor
  · intro h
    constructor
    · intro e t ht hpattern
      exact h e t (List.mem_append.mpr (Or.inl ht)) hpattern
    · intro e hpattern
      exact h e s (List.mem_append.mpr (Or.inr (List.mem_singleton_self s))) hpattern
  · rintro ⟨hold, hcurrent⟩ e t ht hpattern
    rcases List.mem_append.mp ht with ht | ht
    · exact hold e t ht hpattern
    · have heq : t = s := List.mem_singleton.mp ht
      exact hcurrent e (heq ▸ hpattern)

/-- At the full prefix, the requirement is success on every edge of the array. -/
theorem prefixSuccess_full_iff (kernel : Kernels F Cell)
    (w : (faceArray F).Layering labelType masks) (x : (A : ActualFace r n) → Cell A) :
    prefixSuccess kernel w w.stages x ↔ ∀ e, edgeEvent F kernel e x := by
  constructor
  · intro h e
    obtain ⟨s, hs, hpattern⟩ := w.covers e
    exact h e s hs hpattern.symm
  · intro h e s _ _
    exact h e

/-- The same success event evaluated directly on the exposed product space. -/
def oldPrefixSuccess (kernel : Kernels F Cell)
    (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    (hstages : w.stages = before ++ after) (old : OldValues Cell w before) : Prop :=
  ∀ (e : {e // e ∈ F.edges}) (s : PatternStage (ProperCoordinate r) L)
    (hs : s ∈ before) (hpattern : w.labeling.pattern e = s.pattern),
      kernel e (earlierValues w e hstages hs hpattern old)

/-- A whole prefix of successful edges is an event of the old coordinates. -/
theorem prefixSuccess_assemble_iff_old (kernel : Kernels F Cell)
    (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    (hstages : w.stages = before ++ after)
    (old : OldValues Cell w before) (future : FutureValues Cell w before) :
    prefixSuccess kernel w before (assemble (exposedFaces w before) old future) ↔
      oldPrefixSuccess kernel w hstages old := by
  constructor
  · intro h e s hs hpattern
    have he := h e s hs hpattern
    rwa [earlier_edge_assemble kernel w e hstages hs hpattern old future] at he
  · intro h e s hs hpattern
    rw [earlier_edge_assemble kernel w e hstages hs hpattern old future]
    exact h e s hs hpattern

/-- A later continuation cannot destroy any successful requirement in the prefix. -/
theorem prefixSuccess_preserved (kernel : Kernels F Cell)
    (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    (hstages : w.stages = before ++ after)
    (old : OldValues Cell w before) (future future' : FutureValues Cell w before)
    (h : prefixSuccess kernel w before (assemble (exposedFaces w before) old future)) :
    prefixSuccess kernel w before (assemble (exposedFaces w before) old future') :=
  (prefixSuccess_assemble_iff_old kernel w hstages old future').mpr
    ((prefixSuccess_assemble_iff_old kernel w hstages old future).mp h)

end Earlier

/-- The success probability through the prefix is exactly its probability in
the exposed product law. This supplies the old-event probability in induction. -/
theorem prob_prefixSuccess_eq_old {Cell : ActualFace r n → Type*}
    [∀ A, Fintype (Cell A)] (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (kernel : Kernels F Cell) (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    (hstages : w.stages = before ++ after) :
    (FinLaw.pi μ).prob (prefixSuccess kernel w before) =
      (oldLaw μ (exposedFaces w before)).prob (oldPrefixSuccess kernel w hstages) := by
  rw [prob_pi_split μ (exposedFaces w before), FinLaw.prob_eq_expect]
  apply FinLaw.expect_congr
  intro old
  rw [(futureLaw μ (exposedFaces w before)).prob_congr
    (fun future => prefixSuccess_assemble_iff_old kernel w hstages old future)]
  by_cases h : oldPrefixSuccess kernel w hstages old <;> simp [h]

/-- The empty-stage base case has success probability one in the actual model. -/
@[simp] theorem prob_prefixSuccess_nil {Cell : ActualFace r n → Type*}
    [∀ A, Fintype (Cell A)] (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (kernel : Kernels F Cell) (w : (faceArray F).Layering labelType masks) :
    (FinLaw.pi μ).prob (prefixSuccess kernel w []) = 1 := by
  have hp := (FinLaw.pi μ).prob_congr (p := prefixSuccess kernel w [])
    (q := fun _ => True) (fun x => ⟨fun _ => trivial, fun _ => prefixSuccess_nil kernel w x⟩)
  simpa using hp

/-- A current-stage continuation estimate yields the multiplicative lower
bound for the actual extended-prefix event. Earlier success cannot be lost. -/
theorem prob_prefixSuccess_step_ge {Cell : ActualFace r n → Type*}
    [∀ A, Fintype (Cell A)] (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (kernel : Kernels F Cell) (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (α δ : ℝ) (hδ : 0 ≤ δ)
    (hold : α ≤ (FinLaw.pi μ).prob (prefixSuccess kernel w before))
    (hcontinue : ∀ old : OldValues Cell w before,
      0 < (oldLaw μ (exposedFaces w before)).weight old →
        oldPrefixSuccess kernel w hstages old →
          δ ≤ (futureLaw μ (exposedFaces w before)).prob (fun future =>
            stageSuccess kernel w s (assemble (exposedFaces w before) old future))) :
    α * δ ≤ (FinLaw.pi μ).prob (prefixSuccess kernel w (before ++ [s])) := by
  rw [prob_prefixSuccess_eq_old μ kernel w hstages] at hold
  calc
    α * δ ≤ (oldLaw μ (exposedFaces w before)).prob
        (oldPrefixSuccess kernel w hstages) * δ := mul_le_mul_of_nonneg_right hold hδ
    _ = δ * (oldLaw μ (exposedFaces w before)).prob
        (oldPrefixSuccess kernel w hstages) := mul_comm _ _
    _ ≤ _ := by
      apply prob_ge_of_continuation μ (exposedFaces w before)
        (oldPrefixSuccess kernel w hstages)
      intro old hmass hsuccess
      have hf (future : FutureValues Cell w before) :
          prefixSuccess kernel w (before ++ [s]) (assemble (exposedFaces w before) old future) ↔
            stageSuccess kernel w s (assemble (exposedFaces w before) old future) := by
        rw [prefixSuccess_append_singleton_iff,
          prefixSuccess_assemble_iff_old kernel w hstages old future]
        exact and_iff_right hsuccess
      rw [(futureLaw μ (exposedFaces w before)).prob_congr hf]
      exact hcontinue old hmass hsuccess

end
end GeneralUniformTuran.LayeredProductModel
