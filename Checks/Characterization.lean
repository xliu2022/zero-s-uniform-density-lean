module

import GeneralUniformTuran.Characterization

/-!
# Exact main-theorem and forcing statement checks

The first example expands the previously declared target proposition. The
second retains the asymptotic quantifiers and original native host density.
The last example checks the literal supremum definition on the left side.
-/

open GeneralUniformTuran UniformTuran UniformTuran.UHypergraph

noncomputable section

example : ∀ r : ℕ, 2 ≤ r → ∀ S : TestSystem r, ProperTests S →
    ∀ n : ℕ, ∀ F : UHypergraph r (Fin n), F.edges.Nonempty →
      (GeneralUniformTuran.density S ({⟨n, F⟩} : ForbiddenFamily r) = 0 ↔
        FaceLayered S F) :=
  characterization

example {r u : ℕ} (S : TestSystem r) (F : UHypergraph r (Fin u))
    (hr : 2 ≤ r) (hEdges : F.edges.Nonempty) (hF : FaceLayered S F) :
    ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ η : ℝ, 0 < η ∧
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ H : UHypergraph r (Fin n),
        (∀ Q : (I : S) → Finset (I.val → Fin n),
          d * (TestSystem.domain S Q).card - η * (n : ℝ) ^ r ≤
            (TestSystem.edgeDomain H S Q).card) → ContainsCopy F H := by
  intro d hd hd₁
  simpa only [GeneralUniformTuran.Dense, Fintype.card_fin] using
    NativeSufficiency.faceLayered_forces S F hr hEdges hF d hd hd₁

example {r u : ℕ} (hr : 2 ≤ r) (S : TestSystem r)
    (F : UHypergraph r (Fin u)) (hF : F.edges.Nonempty) :
    (sSup {d : ℝ | d ∈ Set.Icc 0 1 ∧
      ∀ η : ℝ, 0 < η → ∀ n₀ : ℕ,
        ∃ n : ℕ, n₀ ≤ n ∧ ∃ H : UHypergraph r (Fin n),
          FamilyFree ({⟨u, F⟩} : ForbiddenFamily r) H ∧
            ∀ Q : (I : S) → Finset (I.val → Fin n),
              d * (TestSystem.domain S Q).card - η * (n : ℝ) ^ r ≤
                (TestSystem.edgeDomain H S Q).card} = 0 ↔ FaceLayered S F) := by
  simpa only [GeneralUniformTuran.density, GeneralUniformTuran.Admissible,
    GeneralUniformTuran.Dense, Fintype.card_fin] using
    density_zero_iff_faceLayered hr S F hF

example : LocalCharacterizationStatement := localCharacterization

#print axioms GeneralUniformTuran.NativeSufficiency.faceLayered_forces
#print axioms GeneralUniformTuran.NativeSufficiency.density_eq_zero_of_faceLayered
#print axioms GeneralUniformTuran.density_zero_iff_faceLayered
#print axioms GeneralUniformTuran.characterization
#print axioms GeneralUniformTuran.localCharacterization

end
