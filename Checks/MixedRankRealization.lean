module

import GeneralUniformTuran.MixedRankRealization

/-!
# Expanded checks of the actual realization and necessary direction

The first check fixes a positive density before every error and host-size
lower bound. Its conclusion explicitly supplies an actual graph, an actual
typed face coloring, and the original all-test inequality. The second check
spells out ordinary forbidden-copy freeness without an order restriction.
The last check is the unconditional necessary implication for the native
host-based density. None has a realization or discrepancy hypothesis.
-/

open GeneralUniformTuran UniformTuran

example {r : ℕ} (S : TestSystem r) (P : FiniteFacePalette r)
    (hP : P.palette.HasPositiveCompletion (permutedInputMasks S)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ eta : ℝ, 0 < eta → ∀ n0 : ℕ,
        ∃ n : ℕ, n0 ≤ n ∧ ∃ H : UHypergraph r (Fin n),
          (∀ Q : TestSystem.Relations S (Fin n),
            d * (TestSystem.domain S Q).card - eta * (Fintype.card (Fin n) : ℝ)^r ≤
              (TestSystem.edgeDomain H S Q).card) ∧
          ∃ color : ActualFace r n → P.Color,
            (∀ A, P.colorType (color A) = actualFaceArity A) ∧
            ∀ e : {e // e ∈ H.edges},
              (fun A => color (orderedFace H e A)) ∈ P.palette.allowed := by
  obtain ⟨d, hd, hd1, hhosts⟩ := MixedRankRealization.paletteRealization S P hP
  refine ⟨d, hd, hd1, ?_⟩
  intro eta heta n0
  obtain ⟨n, hn, H, hdense, color, htyped, hedges⟩ := hhosts eta heta n0
  exact ⟨n, hn, H, hdense, color, htyped, hedges⟩

example {r m : ℕ} (S : TestSystem r) (F : UHypergraph r (Fin m))
    (hF : ¬ FaceLayered S F) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ eta : ℝ, 0 < eta → ∀ n0 : ℕ,
        ∃ n : ℕ, n0 ≤ n ∧ ∃ H : UHypergraph r (Fin n),
          (¬ ∃ f : Fin m ↪ Fin n, ∀ e ∈ F.edges, e.map f ∈ H.edges) ∧
          ∀ Q : TestSystem.Relations S (Fin n),
            d * (TestSystem.domain S Q).card - eta * (Fintype.card (Fin n) : ℝ)^r ≤
              (TestSystem.edgeDomain H S Q).card := by
  obtain ⟨P, hP, hexcludes⟩ := exists_finite_palette_obstruction S F hF
  obtain ⟨d, hd, hd1, hhosts⟩ := MixedRankRealization.paletteRealization S P hP
  refine ⟨d, hd, hd1, ?_⟩
  intro eta heta n0
  obtain ⟨n, hn, H, hdense, hcolor⟩ := hhosts eta heta n0
  exact ⟨n, hn, H,
    PaletteCopyTransfer.isFree_of_forbids_all_orders P.palette hexcludes hcolor, hdense⟩

example {r n : ℕ} (S : TestSystem r) (F : UHypergraph r (Fin n)) :
    density S ({⟨n, F⟩} : ForbiddenFamily r) = 0 → FaceLayered S F :=
  faceLayered_of_density_zero S F

