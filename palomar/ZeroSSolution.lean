module

public import GeneralUniformTuran.Characterization

/-!
# Proof of the general zero-density characterization

The proof applies the two directions established in the substantive development
with the vertex count, proper tests and nonempty edge set of the paper.
-/

public section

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
  simpa only [GeneralUniformTuran.density, GeneralUniformTuran.Admissible,
    UniformTuran.familyFree_singleton, UHypergraph.IsFree] using
    GeneralUniformTuran.characterization r hr S hS n F hF
