module

public import GeneralUniformTuran.DensityInvariance
public import GeneralUniformTuran.Foundations.Density

/-!
# Identification with the uploaded survey's native density

The two imported `Foundations` files are copied without modification from
the user's Stage 10 archive.  Their tests are indexed by members of `S`,
whereas the present development uses relations indexed by all coordinates.
Restriction and extension identify the accepted tuple sets exactly.
Consequently the finite-host density conditions, admissible densities,
and suprema agree for every test family, with no properness assumption.

See `docs/SURVEY_REUSE.md` for source hashes and the import closure.
-/

@[expose] public section

open scoped Classical

namespace GeneralUniformTuran

open UniformTuran UniformTuran.UHypergraph

namespace SurveyDensityBridge

noncomputable section

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Forget relations on coordinate sets outside the tested family. -/
def restrictRelations (S : TestFamily r) (G : TestRelations r V) :
    TestSystem.Relations S V := fun I => G I.val

/-- Extend a survey relation system by unrestricted tests outside its family. -/
def extendRelations (S : TestSystem r) (Q : TestSystem.Relations S V) :
    TestRelations r V :=
  fun I => if hI : I ∈ S then Q ⟨I, hI⟩ else Finset.univ

omit [Fintype V] in
@[simp] theorem orderedTupleImage_eq_tupleImage (x : Fin r ↪ V) :
    orderedTupleImage x = UniformTuran.tupleImage x := rfl

theorem domain_restrict (S : TestFamily r) (G : TestRelations r V) :
    TestSystem.domain S (restrictRelations S G) = testTupleSet S G := by
  ext x
  simp only [TestSystem.mem_domain, mem_testTupleSet, restrictRelations]
  constructor
  · intro h I hI
    exact h ⟨I, hI⟩
  · intro h I
    exact h I.val I.property

theorem testTupleSet_extend (S : TestSystem r) (Q : TestSystem.Relations S V) :
    testTupleSet S (extendRelations S Q) = TestSystem.domain S Q := by
  ext x
  simp only [mem_testTupleSet, TestSystem.mem_domain]
  constructor
  · intro h I
    simpa only [extendRelations, dite_eq_left I.property] using h I.val I.property
  · intro h I hI
    simpa only [extendRelations, dite_eq_left hI] using h ⟨I, hI⟩

theorem edgeDomain_restrict (S : TestFamily r) (H : UHypergraph r V)
    (G : TestRelations r V) :
    TestSystem.edgeDomain H S (restrictRelations S G) = testEdgeTupleSet S H G := by
  ext x
  simp only [TestSystem.mem_edgeDomain, domain_restrict, mem_testEdgeTupleSet,
    orderedTupleImage_eq_tupleImage]

theorem testEdgeTupleSet_extend (S : TestSystem r) (H : UHypergraph r V)
    (Q : TestSystem.Relations S V) :
    testEdgeTupleSet S H (extendRelations S Q) = TestSystem.edgeDomain H S Q := by
  simp only [testEdgeTupleSet, testTupleSet_extend, TestSystem.edgeDomain,
    orderedTupleImage_eq_tupleImage]

/-- Both finite-host definitions impose exactly the same inequalities. -/
theorem sDense_iff_dense (S : TestFamily r) (d eta : ℝ) (H : UHypergraph r V) :
    SDense S d eta H ↔ Dense S d eta H := by
  constructor
  · intro h Q
    simpa only [testTupleSet_extend, testEdgeTupleSet_extend] using
      h (extendRelations S Q)
  · intro h G
    simpa only [domain_restrict, edgeDomain_restrict] using
      h (restrictRelations S G)

theorem sAdmissible_iff_admissible (S : TestFamily r)
    (family : ForbiddenFamily r) (d : ℝ) :
    SAdmissible S family d ↔ Admissible S family d := by
  simp only [SAdmissible, Admissible, sDense_iff_dense]

/-- The original supremum equals the native supremum from the survey. -/
theorem sTuranDensity_eq_density (S : TestFamily r) (family : ForbiddenFamily r) :
    sTuranDensity S family = density S family := by
  unfold sTuranDensity density
  simp only [sAdmissible_iff_admissible]

theorem singleSTuranDensity_eq_density {n : ℕ} (S : TestFamily r)
    (F : UHypergraph r (Fin n)) :
    singleSTuranDensity S F = density S ({⟨n, F⟩} : ForbiddenFamily r) := by
  exact sTuranDensity_eq_density S _

/-- Both developments retain the same inclusion-maximal tested faces. -/
theorem maximalTests_eq_maximalFaces (S : TestFamily r) :
    maximalTests S = TestSystem.maximalFaces S := rfl

/-- The general downset invariance theorem also holds for the native density. -/
theorem density_eq_of_downset_eq {S T : TestFamily r}
    (hD : ∀ I, Downset S I ↔ Downset T I) (family : ForbiddenFamily r) :
    density S family = density T family := by
  simpa only [sTuranDensity_eq_density] using
    sTuranDensity_eq_of_downset_eq hD family

theorem density_permute (σ : Equiv.Perm (Fin r)) (S : TestFamily r)
    (family : ForbiddenFamily r) :
    density (permuteTests σ S) family = density S family := by
  simpa only [sTuranDensity_eq_density] using sTuranDensity_permute σ S family

/-- Zero native density is the usual quantified forcing statement,
with the survey's own finite-host `Dense` condition. -/
theorem density_singleton_eq_zero_iff_forces {m : ℕ}
    (S : TestFamily r) (F : UHypergraph r (Fin m)) (hF : F.edges.Nonempty) :
    density S ({⟨m, F⟩} : ForbiddenFamily r) = 0 ↔
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ eta : ℝ, 0 < eta ∧
        ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ H : UHypergraph r (Fin n),
          Dense S d eta H → ContainsCopy F H := by
  simpa only [singleSTuranDensity_eq_density, sDense_iff_dense] using
    singleSTuranDensity_eq_zero_iff S F hF

end

end SurveyDensityBridge

end GeneralUniformTuran
