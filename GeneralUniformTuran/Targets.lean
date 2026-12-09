module

public import GeneralUniformTuran.SurveyDensityBridge
public import GeneralUniformTuran.FaceLayered

/-!
# Exact target statement

This file records the exact desired proposition. Its proof is supplied by
`GeneralUniformTuran.characterization` in `Characterization.lean`, using both
implications proved from the host-based density definition. The definitions
here remain separate from their proofs.
-/

@[expose] public section

namespace GeneralUniformTuran

open UniformTuran

def LocalCharacterizationStatement : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ S : TestFamily r, ProperTests S →
    ∀ n : ℕ, ∀ F : UHypergraph r (Fin n), F.edges.Nonempty →
      (singleSTuranDensity S F = 0 ↔ FaceLayered S F)

/-- The main target is stated using the uploaded survey's original density.
This declaration is a proposition definition, not a proof of that proposition. -/
def CharacterizationStatement : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ S : TestSystem r, ProperTests S →
    ∀ n : ℕ, ∀ F : UHypergraph r (Fin n), F.edges.Nonempty →
      (density S ({⟨n, F⟩} : ForbiddenFamily r) = 0 ↔ FaceLayered S F)

/-- Identifying the two independently defined density parameters preserves
the exact target. This theorem does not prove either target proposition. -/
theorem characterizationStatement_iff_local :
    CharacterizationStatement ↔ LocalCharacterizationStatement := by
  simp only [CharacterizationStatement, LocalCharacterizationStatement,
    SurveyDensityBridge.singleSTuranDensity_eq_density]

end GeneralUniformTuran
