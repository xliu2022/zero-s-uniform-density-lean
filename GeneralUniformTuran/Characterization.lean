/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.NativeSufficiency
public import GeneralUniformTuran.MixedRankRealization
public import GeneralUniformTuran.Targets

/-!
# The general zero-density characterization

The density is the original finite-host supremum from the uploaded survey.
Necessity uses an actual random realization of a finite palette obstruction;
sufficiency uses the proved layered product embedding and strong regularity.
Neither implication assumes a realization, selector, or embedding certificate.

The equivalence below holds for every test family. In particular it proves
the exact original target, which restricts the tests to proper coordinate sets.
-/

@[expose] public section

namespace GeneralUniformTuran

open UniformTuran

/-- The native host-based density vanishes exactly for face-layered graphs. -/
theorem density_zero_iff_faceLayered {r n : ℕ} (hr : 2 ≤ r)
    (S : TestFamily r) (F : UHypergraph r (Fin n)) (hF : F.edges.Nonempty) :
    density S ({⟨n, F⟩} : ForbiddenFamily r) = 0 ↔ FaceLayered S F := by
  exact ⟨faceLayered_of_density_zero S F,
    NativeSufficiency.density_eq_zero_of_faceLayered S F hr hF⟩

/-- The same equivalence for the independently defined local density. -/
theorem singleSTuranDensity_zero_iff_faceLayered {r n : ℕ} (hr : 2 ≤ r)
    (S : TestFamily r) (F : UHypergraph r (Fin n)) (hF : F.edges.Nonempty) :
    singleSTuranDensity S F = 0 ↔ FaceLayered S F := by
  rw [SurveyDensityBridge.singleSTuranDensity_eq_density]
  exact density_zero_iff_faceLayered hr S F hF

/-- A proof of the exact target proposition, including its original
proper-test and nonempty-edge hypotheses. -/
theorem characterization : CharacterizationStatement := by
  intro r hr S _hS n F hF
  exact density_zero_iff_faceLayered hr S F hF

/-- The original local formulation is proved as well. -/
theorem localCharacterization : LocalCharacterizationStatement :=
  characterizationStatement_iff_local.mp characterization

end GeneralUniformTuran
