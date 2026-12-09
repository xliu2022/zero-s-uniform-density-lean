module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Zero Turán density under general coordinate tests

Theorem 1.1 of Heng Li and Xizhi Liu characterizes which finite hypergraphs are
forced by every positive density tested on a prescribed family of coordinate
sets. The density is the supremum over actual finite hosts avoiding the target.

The finite criterion permits an order of the vertices and one label for each
actual proper face. Each distinct edge pattern chooses a coordinate permutation.
Outside its tested input downset, labels are distinct, avoid its input labels,
and have not occurred in an earlier pattern. The theorem equates this criterion
with zero density for each test family of proper subsets and each nonempty edge set.
-/

@[expose] public section

namespace UniformTuran

/-- An `r`-uniform hypergraph on the vertex type `V`. Each edge is an `r`-set. -/
structure UHypergraph (r : ℕ) (V : Type*) [DecidableEq V] where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = r

namespace UHypergraph

variable {r : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- A copy maps all vertices injectively and sends every edge to an edge. -/
def ContainsCopy (F : UHypergraph r V) (H : UHypergraph r W) : Prop :=
  ∃ f : V ↪ W, ∀ e ∈ F.edges, e.map f ∈ H.edges

/-- Relabel the vertices along an embedding. -/
def map (H : UHypergraph r V) (f : V ↪ W) : UHypergraph r W where
  edges := H.edges.image (fun e => e.map f)
  uniform := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    simpa using H.uniform e' he'

end UHypergraph

/-- The vertex set of an injective ordered tuple. -/
def tupleImage {r : ℕ} {V : Type*} (x : Fin r ↪ V) : Finset V := Finset.univ.map x

end UniformTuran

namespace GeneralUniformTuran

open UniformTuran

/-- A family of coordinate sets on which arbitrary test relations may be prescribed. -/
abbrev TestSystem (r : ℕ) := Finset (Finset (Fin r))

namespace TestSystem

variable {r : ℕ} {V : Type*}

/-- One relation for each tested set of positions. -/
abbrev Relations (S : TestSystem r) (V : Type*) := ∀ U : S, Finset (U.val → V)

variable [Fintype V] [DecidableEq V]

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The accepted distinct ordered tuples. -/
def domain (S : TestSystem r) (Q : Relations S V) : Finset (Fin r ↪ V) :=
  Finset.univ.filter fun x => ∀ U : S, (fun i : U.val => x i.val) ∈ Q U

/-- Accepted ordered tuples that form edges of the host. -/
def edgeDomain (H : UniformTuran.UHypergraph r V)
    (S : TestSystem r) (Q : Relations S V) : Finset (Fin r ↪ V) :=
  (domain S Q).filter fun x => UniformTuran.tupleImage x ∈ H.edges

end
end TestSystem

variable {r : ℕ}

/-- Lower density on every allowed set of distinct ordered tuples. -/
def Dense {V : Type*} [Fintype V] [DecidableEq V]
    (S : TestSystem r) (d eta : ℝ) (H : UHypergraph r V) : Prop :=
  ∀ Q : TestSystem.Relations S V,
    d * (TestSystem.domain S Q).card - eta * (Fintype.card V : ℝ) ^ r ≤
      (TestSystem.edgeDomain H S Q).card

/-- Positions in an ordered edge. -/
abbrev Coordinate (r : ℕ) := Finset (Fin r)

/-- A finite family of coordinate tests. -/
abbrev TestFamily (r : ℕ) := Finset (Coordinate r)

/-- A nonempty proper subset of all positions. -/
def IsProperFace (A : Coordinate r) : Prop :=
  A.Nonempty ∧ A ≠ Finset.univ

/-- Every member of the test family is a proper subset. -/
def ProperTests (S : TestFamily r) : Prop :=
  ∀ A ∈ S, A ≠ Finset.univ

/-- Inputs are subsets of one of the tests, together with the empty set. -/
def Downset (S : TestFamily r) (A : Coordinate r) : Prop :=
  A = ∅ ∨ ∃ T ∈ S, A ⊆ T

instance isProperFaceDecidable (A : Coordinate r) : Decidable (IsProperFace A) :=
  inferInstanceAs (Decidable (A.Nonempty ∧ A ≠ Finset.univ))

instance downsetDecidable (S : TestFamily r) (A : Coordinate r) : Decidable (Downset S A) :=
  inferInstanceAs (Decidable (A = ∅ ∨ ∃ T ∈ S, A ⊆ T))

theorem isProperFace_iff_nonempty_card_lt (A : Coordinate r) :
    IsProperFace A ↔ A.Nonempty ∧ A.card < r := by
  have hcard : A.card < r ↔ A ≠ Finset.univ := by
    simpa using A.card_lt_iff_ne_univ
  exact and_congr_right (fun _ => hcard.symm)

/-- Relabel a coordinate set by a permutation of the positions. -/
def permuteCoordinate (σ : Equiv.Perm (Fin r)) (A : Coordinate r) : Coordinate r :=
  A.map σ.toEmbedding

/-- Relabel every test using the same permutation. -/
def permuteTests (σ : Equiv.Perm (Fin r)) (S : TestFamily r) : TestFamily r :=
  S.image (permuteCoordinate σ)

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

/-- One label for each actual face, shared by all of its occurrences. -/
structure Labeling (A : TypedArray (E := E) coordType varType)
    (labelType : L → Θ) where
  label : V → L
  wellTyped : ∀ v, labelType (label v) = varType v

namespace Labeling

variable {A : TypedArray (E := E) coordType varType} {labelType : L → Θ}

/-- The complete labeled pattern of one row. -/
def pattern (f : A.Labeling labelType) (e : E) : C → L :=
  fun i => f.label (A.row e i)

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

end PatternStage

/-- At each stage the permitted input is fixed and fresh head labels are introduced. -/
def FreshSequence (coordType : C → Θ) (labelType : L → Θ)
    (masks : Set (Finset C)) (seen : Set L) : List (PatternStage C L) → Prop
  | [] => True
  | s :: ss => s.input ∈ masks ∧ WellTyped coordType labelType s.pattern ∧
      s.IsFresh seen ∧ FreshSequence coordType labelType masks (s.addToSeen seen) ss

namespace TypedArray

variable {coordType : C → Θ} {varType : V → Θ}

/-- Each distinct edge pattern occurs exactly once in the ordered list of stages. -/
structure Layering (A : TypedArray (E := E) coordType varType)
    (labelType : L → Θ) (masks : Set (Finset C)) where
  labeling : A.Labeling labelType
  stages : List (PatternStage C L)
  distinct : (stages.map PatternStage.pattern).Nodup
  covers : ∀ e, ∃ s ∈ stages, s.pattern = labeling.pattern e
  occurs : ∀ s ∈ stages, ∃ e, labeling.pattern e = s.pattern
  fresh : FreshSequence coordType labelType masks ∅ stages

end TypedArray

open scoped Classical

noncomputable section

/-- Nonempty proper coordinate faces of an ordered edge. -/
abbrev ProperCoordinate (r : ℕ) := {A : Coordinate r // IsProperFace A}

/-- Actual nonempty faces of size below the uniformity, including unused faces. -/
abbrev ActualFace (r n : ℕ) :=
  {A : Finset (Fin n) // A.Nonempty ∧ A.card < r}

/-- The size of a coordinate face. -/
def coordinateArity {r : ℕ} (A : ProperCoordinate r) : Fin r :=
  ⟨A.val.card, (isProperFace_iff_nonempty_card_lt A.val).mp A.property |>.2⟩

/-- The size of an actual face. -/
def actualFaceArity {r n : ℕ} (A : ActualFace r n) : Fin r :=
  ⟨A.val.card, A.property.2⟩

/-- The actual face occupying the indicated positions of an increasing edge. -/
def orderedFace {r n : ℕ} (F : UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (A : ProperCoordinate r) : ActualFace r n :=
  ⟨A.val.map (e.val.orderEmbOfFin (F.uniform e.val e.property)).toEmbedding,
    by simpa using A.property.1,
    by simpa using (isProperFace_iff_nonempty_card_lt A.val).mp A.property |>.2⟩

@[simp] theorem orderedFace_arity {r n : ℕ} (F : UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (A : ProperCoordinate r) :
    actualFaceArity (orderedFace F e A) = coordinateArity A := by
  apply Fin.ext
  simp [actualFaceArity, orderedFace, coordinateArity]

/-- The typed array whose variables are actual faces and whose rows are edges. -/
def faceArray {r n : ℕ} (F : UHypergraph r (Fin n)) :
    TypedArray (E := {e // e ∈ F.edges})
      (@coordinateArity r) (@actualFaceArity r n) where
  row := orderedFace F
  wellTyped e A := orderedFace_arity F e A

/-- The input downset, restricted to the proper-coordinate carrier. -/
def faceInputMask {r : ℕ} (S : TestFamily r) : Finset (ProperCoordinate r) :=
  Finset.univ.filter (fun A => Downset S A.val)

/-- Each stage may permute the coordinate positions of the same test family. -/
def permutedInputMasks {r : ℕ} (S : TestFamily r) :
    Set (Finset (ProperCoordinate r)) :=
  {I | ∃ σ : Equiv.Perm (Fin r), I = faceInputMask (permuteTests σ S)}

/-- Face layering for the natural vertex order on `Fin n`. -/
def LayeredInOrder {r n : ℕ} (S : TestFamily r)
    (F : UHypergraph r (Fin n)) : Prop :=
  Nonempty ((faceArray F).Layering
    (Prod.fst : Fin r × ℕ → Fin r) (permutedInputMasks S))

/-- The manuscript's face-layering condition, allowing every vertex order. -/
def FaceLayered {r n : ℕ} (S : TestFamily r)
    (F : UHypergraph r (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), LayeredInOrder S (F.map σ.toEmbedding)

end
end GeneralUniformTuran

open GeneralUniformTuran UniformTuran UniformTuran.UHypergraph

/-- Theorem 1.1. For every proper test family, zero uniform Turán density of a
single forbidden hypergraph is equivalent to a layering of its actual faces. -/
theorem ZeroSUniformDensity.characterization (r : ℕ) (hr : 2 ≤ r)
    (S : TestSystem r) (hS : ProperTests S) (n : ℕ)
    (F : UHypergraph r (Fin n)) (hF : F.edges.Nonempty) :
    sSup {d : ℝ | d ∈ Set.Icc 0 1 ∧
      ∀ η : ℝ, 0 < η → ∀ n₀ : ℕ, ∃ m : ℕ, n₀ ≤ m ∧
        ∃ H : UHypergraph r (Fin m), ¬ ContainsCopy F H ∧ Dense S d η H} = 0 ↔
      FaceLayered S F := by
  sorry
