module

public import GeneralUniformTuran.LayeredProductModel
public import GeneralUniformTuran.HeadShadowGeometry

/-!
# Head-block independence of the actual frozen edge kernels

The kernels initially inspect all proper faces of their edges. After fixing
the old coordinates, each family of current-pattern edges can be reconstructed
from its actual unexposed head shadow. This reconstruction is proved equal to
the original kernels. Disjoint head shadows therefore give mutual independence
of the entire frozen edge-event vectors, with heterogeneous face spaces and laws.
-/

@[expose] public section

namespace GeneralUniformTuran.LayeredHeadIndependence

open UniformTuran UniformTuran.Probability ProductExposure LayeredProductModel
open scoped Classical

noncomputable section

variable {r n : ℕ} {F : UHypergraph r (Fin n)}
  {L : Type*} {labelType : L → Fin r}
  {masks : Set (Finset (ProperCoordinate r))}

/-- The actual head faces of an edge family, on the carrier of unexposed variables. -/
def futureBlock (w : (faceArray F).Layering labelType masks)
    (before : List (PatternStage (ProperCoordinate r) L))
    (s : PatternStage (ProperCoordinate r) L) (E : Finset {e // e ∈ F.edges}) :
    Finset {A : ActualFace r n // A ∉ exposedFaces w before} :=
  Finset.univ.filter (fun A =>
    A.val ∈ HeadShadowGeometry.shadow F (Finset.univ \ s.input) E)

@[simp] theorem mem_futureBlock (w : (faceArray F).Layering labelType masks)
    (before : List (PatternStage (ProperCoordinate r) L))
    (s : PatternStage (ProperCoordinate r) L) (E : Finset {e // e ∈ F.edges})
    (A : {A : ActualFace r n // A ∉ exposedFaces w before}) :
    A ∈ futureBlock w before s E ↔
      A.val ∈ HeadShadowGeometry.shadow F (Finset.univ \ s.input) E := by
  simp [futureBlock]

/-- Freshness, together with the family's common current pattern, implies that
none of its actual head faces has been exposed. -/
theorem shadow_not_exposed (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (E : Finset {e // e ∈ F.edges})
    (hpattern : ∀ e ∈ E, w.labeling.pattern e = s.pattern)
    {A : ActualFace r n}
    (hA : A ∈ HeadShadowGeometry.shadow F (Finset.univ \ s.input) E) :
    A ∉ exposedFaces w before := by
  obtain ⟨e, he, B, hB, rfl⟩ := (HeadShadowGeometry.mem_shadow F _ E A).mp hA
  intro hold
  exact (Finset.mem_sdiff.mp hB).2
    ((current_input_iff_exposed w e hstages (hpattern e he) B).mpr hold)

/-- Passing to the unexposed carrier loses no current head coordinates. -/
theorem futureBlock_image_val (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (E : Finset {e // e ∈ F.edges})
    (hpattern : ∀ e ∈ E, w.labeling.pattern e = s.pattern) :
    (futureBlock w before s E).image Subtype.val =
      HeadShadowGeometry.shadow F (Finset.univ \ s.input) E := by
  ext A
  constructor
  · intro hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact (mem_futureBlock w before s E B).mp hB
  · intro hA
    let B : {A : ActualFace r n // A ∉ exposedFaces w before} :=
      ⟨A, shadow_not_exposed w hstages E hpattern hA⟩
    exact Finset.mem_image.mpr
      ⟨B, (mem_futureBlock w before s E B).mpr hA, rfl⟩

/-- The head coordinate of an edge is an actual coordinate in its family's
remaining block, with its original dependent value type. -/
def familyHeadCoordinate (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (E : Finset {e // e ∈ F.edges})
    (hpattern : ∀ e ∈ E, w.labeling.pattern e = s.pattern)
    (e : E) (A : {A : ProperCoordinate r // A ∉ s.input}) :
    futureBlock w before s E := by
  have hshadow : orderedFace F e.val A.val ∈
      HeadShadowGeometry.shadow F (Finset.univ \ s.input) E :=
    (HeadShadowGeometry.mem_shadow F _ E _).mpr
      ⟨e.val, e.property, A.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, A.property⟩, rfl⟩
  exact ⟨⟨orderedFace F e.val A.val,
    shadow_not_exposed w hstages E hpattern hshadow⟩,
    (mem_futureBlock w before s E _).mpr hshadow⟩

@[simp] theorem familyHeadCoordinate_val (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (E : Finset {e // e ∈ F.edges})
    (hpattern : ∀ e ∈ E, w.labeling.pattern e = s.pattern)
    (e : E) (A : {A : ProperCoordinate r // A ∉ s.input}) :
    (familyHeadCoordinate w hstages E hpattern e A).val.val = orderedFace F e.val A.val := rfl

/-- Reconstruct a full local value vector from the fixed old assignment and
the family's actual head block. No head-only kernel is supplied as an input. -/
def frozenFamilyValues {Cell : ActualFace r n → Type*}
    (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (E : Finset {e // e ∈ F.edges})
    (hpattern : ∀ e ∈ E, w.labeling.pattern e = s.pattern) (old : OldValues Cell w before)
    (heads : (A : futureBlock w before s E) → Cell A.val.val)
    (e : E) : EdgeValues F Cell e.val :=
  fun A => if hA : A ∈ s.input then
    old ⟨orderedFace F e.val A,
      (current_input_iff_exposed w e.val hstages (hpattern e.val e.property) A).mp hA⟩
  else heads (familyHeadCoordinate w hstages E hpattern e ⟨A, hA⟩)

/-- The reconstruction is pointwise identical to the original edge's full
input vector in the ambient product model with old coordinates frozen. -/
theorem frozenFamilyValues_restrict {Cell : ActualFace r n → Type*}
    (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (E : Finset {e // e ∈ F.edges})
    (hpattern : ∀ e ∈ E, w.labeling.pattern e = s.pattern)
    (old : OldValues Cell w before) (future : FutureValues Cell w before) (e : E) :
    frozenFamilyValues w hstages E hpattern old (fun A => future A.val) e =
      rowValues F e.val (assemble (exposedFaces w before) old future) := by
  funext A
  by_cases hA : A ∈ s.input
  · have hold : orderedFace F e.val A ∈ exposedFaces w before :=
      (current_input_iff_exposed w e.val hstages (hpattern e.val e.property) A).mp hA
    simp [frozenFamilyValues, hA, rowValues, assemble, hold]
  · have hfuture : orderedFace F e.val A ∉ exposedFaces w before :=
      fun h => hA ((current_input_iff_exposed w e.val hstages (hpattern e.val e.property) A).mpr h)
    simp [frozenFamilyValues, hA, rowValues, assemble, hfuture, familyHeadCoordinate]

/-- The full vector of original edge events, decoded from the family's head block. -/
def frozenFamilyEvents {Cell : ActualFace r n → Type*} (kernel : Kernels F Cell)
    (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (E : Finset {e // e ∈ F.edges})
    (hpattern : ∀ e ∈ E, w.labeling.pattern e = s.pattern) (old : OldValues Cell w before)
    (heads : (A : futureBlock w before s E) → Cell A.val.val) : E → Prop :=
  fun e => kernel e.val (frozenFamilyValues w hstages E hpattern old heads e)

/-- Whole event vectors, not only individual marginal probabilities, agree. -/
theorem frozenFamilyEvents_restrict {Cell : ActualFace r n → Type*}
    (kernel : Kernels F Cell) (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (E : Finset {e // e ∈ F.edges})
    (hpattern : ∀ e ∈ E, w.labeling.pattern e = s.pattern)
    (old : OldValues Cell w before) (future : FutureValues Cell w before) :
    frozenFamilyEvents kernel w hstages E hpattern old (fun A => future A.val) =
      fun e : E => edgeEvent F kernel e.val (assemble (exposedFaces w before) old future) := by
  funext e
  exact congrArg (kernel e.val) (frozenFamilyValues_restrict w hstages E hpattern old future e)

/-- Actual disjoint shadows remain disjoint on the carrier of future variables. -/
theorem futureBlocks_disjoint_of_shadows
    (w : (faceArray F).Layering labelType masks)
    (before : List (PatternStage (ProperCoordinate r) L))
    (s : PatternStage (ProperCoordinate r) L) (E E' : Finset {e // e ∈ F.edges})
    (hdisjoint : Disjoint (HeadShadowGeometry.shadow F (Finset.univ \ s.input) E)
      (HeadShadowGeometry.shadow F (Finset.univ \ s.input) E')) :
    Disjoint (futureBlock w before s E) (futureBlock w before s E') := by
  apply Finset.disjoint_left.mpr
  intro A hA hA'
  exact Finset.disjoint_left.mp hdisjoint
    ((mem_futureBlock w before s E A).mp hA)
    ((mem_futureBlock w before s E' A).mp hA')

/-- Once old values are fixed, disjoint remaining head blocks make the entire
vectors of the original full-face kernel events mutually independent. -/
theorem independent_frozen_edge_families {Cell : ActualFace r n → Type*}
    [∀ A, Fintype (Cell A)] (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (kernel : Kernels F Cell) (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (old : OldValues Cell w before)
    {κ : Type*} [Fintype κ] (E : κ → Finset {e // e ∈ F.edges})
    (hpattern : ∀ i, ∀ e ∈ E i, w.labeling.pattern e = s.pattern)
    (hblocks : ∀ i j, i ≠ j → Disjoint (futureBlock w before s (E i))
      (futureBlock w before s (E j))) :
    (futureLaw μ (exposedFaces w before)).Independent (fun i future =>
      fun e : E i => edgeEvent F kernel e.val (assemble (exposedFaces w before) old future)) := by
  have h := FinLaw.independent_pi_disjoint_functions
    (fun A : {A : ActualFace r n // A ∉ exposedFaces w before} => μ A.val)
    (fun i => futureBlock w before s (E i)) hblocks
    (fun i => frozenFamilyEvents kernel w hstages (E i) (hpattern i) old)
  simpa only [frozenFamilyEvents_restrict] using h

/-- The geometric disjointness of actual mixed-rank shadows is enough; no
independence or head-only rule is assumed about the original kernels. -/
theorem independent_frozen_edge_families_of_shadows {Cell : ActualFace r n → Type*}
    [∀ A, Fintype (Cell A)] (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (kernel : Kernels F Cell) (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (old : OldValues Cell w before)
    {κ : Type*} [Fintype κ] (E : κ → Finset {e // e ∈ F.edges})
    (hpattern : ∀ i, ∀ e ∈ E i, w.labeling.pattern e = s.pattern)
    (hshadows : ∀ i j, i ≠ j →
      Disjoint (HeadShadowGeometry.shadow F (Finset.univ \ s.input) (E i))
        (HeadShadowGeometry.shadow F (Finset.univ \ s.input) (E j))) :
    (futureLaw μ (exposedFaces w before)).Independent (fun i future =>
      fun e : E i => edgeEvent F kernel e.val (assemble (exposedFaces w before) old future)) := by
  apply independent_frozen_edge_families μ kernel w hstages old E hpattern
  intro i j hij
  exact futureBlocks_disjoint_of_shadows w before s (E i) (E j) (hshadows i j hij)

/-- Boolean indicator vectors inherit the same mutual independence. -/
theorem independent_frozen_indicator_families_of_shadows {Cell : ActualFace r n → Type*}
    [∀ A, Fintype (Cell A)] (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (kernel : Kernels F Cell) (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) (old : OldValues Cell w before)
    {κ : Type*} [Fintype κ] (E : κ → Finset {e // e ∈ F.edges})
    (hpattern : ∀ i, ∀ e ∈ E i, w.labeling.pattern e = s.pattern)
    (hshadows : ∀ i j, i ≠ j →
      Disjoint (HeadShadowGeometry.shadow F (Finset.univ \ s.input) (E i))
        (HeadShadowGeometry.shadow F (Finset.univ \ s.input) (E j))) :
    (futureLaw μ (exposedFaces w before)).Independent (fun i future =>
      fun e : E i => decide (edgeEvent F kernel e.val
        (assemble (exposedFaces w before) old future))) :=
  (independent_frozen_edge_families_of_shadows μ kernel w hstages old E hpattern hshadows).comp
    (fun i (events : E i → Prop) => fun e => decide (events e))

/-- Only current-pattern edges in the specified vertex-position class. Other
patterns in the ambient layered hypergraph remain unrestricted. -/
def currentPositionClass (w : (faceArray F).Layering labelType masks)
    (s : PatternStage (ProperCoordinate r) L) (v : Fin n) (i : ℕ) :
    Finset {e // e ∈ F.edges} :=
  (HeadShadowGeometry.positionClass F v i).filter (fun e => w.labeling.pattern e = s.pattern)

@[simp] theorem mem_currentPositionClass (w : (faceArray F).Layering labelType masks)
    (s : PatternStage (ProperCoordinate r) L) (v : Fin n) (i : ℕ)
    (e : {e // e ∈ F.edges}) :
    e ∈ currentPositionClass w s v i ↔
      (v ∈ e.val ∧ vertexRank e.val v = i) ∧ w.labeling.pattern e = s.pattern := by
  simp [currentPositionClass, HeadShadowGeometry.positionClass]

/-- Freshness makes a current head label unique against every coordinate,
including inputs. No global common-pattern hypothesis on the host is needed. -/
theorem current_head_label_unique (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after) :
    ∀ A ∈ Finset.univ \ s.input, ∀ B, s.pattern A = s.pattern B → A = B := by
  have hs : s ∈ w.stages := by
    rw [hstages]
    exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  intro A hA B heq
  have hhead : A ∉ s.input := (Finset.mem_sdiff.mp hA).2
  by_cases hB : B ∈ s.input
  · exact False.elim (FreshSequence.head_avoids_own_input w.fresh hs hhead hB heq)
  · exact (FreshSequence.shared_head w.fresh hs hs hhead hB heq).2

/-- The actual mixed-rank shadows of distinct current position classes are
disjoint, derived from upward closure and the given layering. -/
theorem current_positionClass_shadows_disjoint
    (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after)
    (hup : HeadShadowGeometry.UpwardClosed (Finset.univ \ s.input))
    (v : Fin n) {i j : ℕ} (hij : i ≠ j) :
    Disjoint
      (HeadShadowGeometry.shadow F (Finset.univ \ s.input) (currentPositionClass w s v i))
      (HeadShadowGeometry.shadow F (Finset.univ \ s.input) (currentPositionClass w s v j)) := by
  refine HeadShadowGeometry.shadows_disjoint_of_common_pattern F _ hup
    w.labeling.label s.pattern (current_head_label_unique w hstages)
    (currentPositionClass w s v i) (currentPositionClass w s v j) ?_ ?_ v i j hij ?_ ?_
  · intro e he A
    exact congrFun ((mem_currentPositionClass w s v i e).mp he).2 A
  · intro e he A
    exact congrFun ((mem_currentPositionClass w s v j e).mp he).2 A
  · intro e he
    exact ((mem_currentPositionClass w s v i e).mp he).1
  · intro e he
    exact ((mem_currentPositionClass w s v j e).mp he).1

/-- For every fixed old assignment, the original kernels on the current
position classes have mutually independent whole event vectors. All shadow
disjointness and all head-only reconstructions are proved internally. -/
theorem independent_frozen_position_classes {Cell : ActualFace r n → Type*}
    [∀ A, Fintype (Cell A)] (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (kernel : Kernels F Cell) (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after)
    (hup : HeadShadowGeometry.UpwardClosed (Finset.univ \ s.input))
    (old : OldValues Cell w before) (v : Fin n) :
    (futureLaw μ (exposedFaces w before)).Independent (fun i : Fin r => fun future =>
      fun e : currentPositionClass w s v i.val =>
        edgeEvent F kernel e.val (assemble (exposedFaces w before) old future)) := by
  apply independent_frozen_edge_families_of_shadows μ kernel w hstages old
    (fun i : Fin r => currentPositionClass w s v i.val)
  · intro i e he
    exact ((mem_currentPositionClass w s v i.val e).mp he).2
  · intro i j hij
    exact current_positionClass_shadows_disjoint w hstages hup v
      (fun h => hij (Fin.ext h))

/-- The Boolean indicator-vector version for use in random-hypergraph splitting. -/
theorem independent_frozen_position_indicator_classes {Cell : ActualFace r n → Type*}
    [∀ A, Fintype (Cell A)] (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (kernel : Kernels F Cell) (w : (faceArray F).Layering labelType masks)
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after)
    (hup : HeadShadowGeometry.UpwardClosed (Finset.univ \ s.input))
    (old : OldValues Cell w before) (v : Fin n) :
    (futureLaw μ (exposedFaces w before)).Independent (fun i : Fin r => fun future =>
      fun e : currentPositionClass w s v i.val =>
        decide (edgeEvent F kernel e.val (assemble (exposedFaces w before) old future))) :=
  (independent_frozen_position_classes μ kernel w hstages hup old v).comp
    (fun i (events : currentPositionClass w s v i.val → Prop) => fun e => decide (events e))

end
end GeneralUniformTuran.LayeredHeadIndependence
