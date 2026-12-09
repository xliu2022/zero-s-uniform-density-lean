module

public import GeneralUniformTuran.FaceLayered
public import GeneralUniformTuran.Foundations.Density

/-!
# Actual input cylinders are tests of the original family

Fixing arbitrary conditions on every input face requires no stronger density
notion. A test on `T ∈ S` checks all nonempty proper coordinate faces contained
in `T`. The resulting accepted injective tuples are exactly those satisfying
all the input conditions. No condition is imposed on uncovered positions.
-/

@[expose] public section

namespace GeneralUniformTuran.InputCylinder

open UniformTuran

noncomputable section

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- One condition on the actual vertex assignment to each proper face. -/
abbrev Conditions (r : ℕ) (V : Type*) :=
  (A : ProperCoordinate r) → (A.val → V) → Prop

/-- Put every condition supported inside `T` into the original `T` test. -/
def relations (S : TestFamily r) (P : Conditions r V) : TestSystem.Relations S V :=
  fun T => Finset.univ.filter (fun x =>
    ∀ A : ProperCoordinate r, ∀ hAT : A.val ⊆ T.val,
      P A (fun i => x ⟨i.val, hAT i.property⟩))

/-- The actual injective tuples satisfying all prescribed input-face conditions. -/
def cylinder (S : TestFamily r) (P : Conditions r V) : Finset (Fin r ↪ V) :=
  Finset.univ.filter (fun x =>
    ∀ A ∈ faceInputMask S, P A (fun i => x i.val))

omit [DecidableEq V] in
@[simp] theorem mem_cylinder (S : TestFamily r) (P : Conditions r V)
    (x : Fin r ↪ V) :
    x ∈ cylinder S P ↔ ∀ A ∈ faceInputMask S, P A (fun i => x i.val) := by
  simp [cylinder]

/-- The equality is exact, including the empty test family and positions not
contained in any test. The construction does not insert singleton tests. -/
theorem domain_relations (S : TestFamily r) (P : Conditions r V) :
    TestSystem.domain S (relations S P) = cylinder S P := by
  ext x
  simp only [TestSystem.mem_domain, relations, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_cylinder]
  constructor
  · intro h A hA
    have hdown : Downset S A.val := (mem_faceInputMask S A).mp hA
    rcases hdown with hempty | ⟨T, hT, hAT⟩
    · exact False.elim (A.property.1.ne_empty hempty)
    · exact h ⟨T, hT⟩ A hAT
  · intro h T A hAT
    exact h A ((mem_faceInputMask S A).mpr (Or.inr ⟨T.val, T.property, hAT⟩))

theorem edgeDomain_relations (S : TestFamily r) (P : Conditions r V)
    (H : UHypergraph r V) :
    TestSystem.edgeDomain H S (relations S P) =
      (cylinder S P).filter (fun x => tupleImage x ∈ H.edges) := by
  simp only [TestSystem.edgeDomain, domain_relations]

/-- Native density supplies the actual input-cylinder edge count. -/
theorem dense_cylinder_lower {S : TestFamily r} {H : UHypergraph r V}
    {d η : ℝ} (hH : Dense S d η H) (P : Conditions r V) :
    d * (cylinder S P).card - η * (Fintype.card V : ℝ) ^ r ≤
      (((cylinder S P).filter (fun x => tupleImage x ∈ H.edges)).card : ℝ) := by
  simpa only [domain_relations, edgeDomain_relations] using hH (relations S P)

/-- A fixed assignment of input colors is one concrete cylinder. The color
spaces can differ from face to face. -/
def colorConditions {Color : ProperCoordinate r → Type*}
    (color : (A : ProperCoordinate r) → (A.val → V) → Color A)
    (a : (A : ProperCoordinate r) → Color A) : Conditions r V :=
  fun A x => color A x = a A

theorem dense_colorCylinder_lower {S : TestFamily r} {H : UHypergraph r V}
    {d η : ℝ} (hH : Dense S d η H) {Color : ProperCoordinate r → Type*}
    (color : (A : ProperCoordinate r) → (A.val → V) → Color A)
    (a : (A : ProperCoordinate r) → Color A) :
    d * (cylinder S (colorConditions color a)).card - η * (Fintype.card V : ℝ) ^ r ≤
      (((cylinder S (colorConditions color a)).filter
        (fun x => tupleImage x ∈ H.edges)).card : ℝ) :=
  dense_cylinder_lower hH (colorConditions color a)

end

end GeneralUniformTuran.InputCylinder
