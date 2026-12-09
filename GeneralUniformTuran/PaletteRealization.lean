module

public import GeneralUniformTuran.FacePaletteObstruction
public import GeneralUniformTuran.PaletteCopyTransfer
public import GeneralUniformTuran.SurveyDensityBridge

/-!
# The random-realization interface and the necessity reduction

`PaletteRealization` below states a proposition about actual finite hosts.
This module proves its implication for the necessary direction. The genuine
mixed-rank random construction proving this interface, and the resulting
unconditional necessity theorem, are in `MixedRankRealization.lean`.
-/

@[expose] public section

namespace GeneralUniformTuran

open UniformTuran UniformTuran.UHypergraph

variable {r : ℕ}

/-- Arbitrarily large actual palette-colored hosts satisfying all the native
`S`-density tests, for one fixed positive density parameter. -/
def DensePaletteHosts (S : TestFamily r) (P : FiniteFacePalette r) (d : ℝ) : Prop :=
  ∀ eta : ℝ, 0 < eta → ∀ n0 : ℕ,
    ∃ n : ℕ, n0 ≤ n ∧ ∃ H : UHypergraph r (Fin n),
      Dense S d eta H ∧ (faceArray H).Admits P.palette

/-- The random-realization interface. The palette is finite
and has positive completion for every permitted mask. The quantifier order
chooses `d` before the error and the host-size lower bound. -/
def PaletteRealization (S : TestFamily r) : Prop :=
  ∀ P : FiniteFacePalette r, P.palette.HasPositiveCompletion (permutedInputMasks S) →
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ DensePaletteHosts S P d

/-- The finite obstruction and ordinary-copy transfer turn any realization
into actual admissible forbidden-free hosts. -/
theorem positive_density_of_not_faceLayered_of_realization {n : ℕ}
    (S : TestFamily r) (hreal : PaletteRealization S)
    (F : UHypergraph r (Fin n)) (hF : ¬ FaceLayered S F) :
    0 < density S ({⟨n, F⟩} : ForbiddenFamily r) := by
  obtain ⟨P, hP, hexcludes⟩ := exists_finite_palette_obstruction S F hF
  obtain ⟨d, hd, hd1, hhosts⟩ := hreal P hP
  have hadm : Admissible S ({⟨n, F⟩} : ForbiddenFamily r) d := by
    refine ⟨⟨hd.le, hd1⟩, ?_⟩
    intro eta heta n0
    obtain ⟨m, hm, H, hdense, hcolor⟩ := hhosts eta heta n0
    refine ⟨m, hm, H, ?_, hdense⟩
    rw [familyFree_singleton]
    exact PaletteCopyTransfer.isFree_of_forbids_all_orders P.palette hexcludes hcolor
  exact hd.trans_le (admissible_le_density hadm)

/-- The modular necessity reduction. Its visible `hreal` is discharged by
`MixedRankRealization.paletteRealization` in the unconditional theorem. -/
theorem faceLayered_of_density_zero_of_realization {n : ℕ}
    (S : TestFamily r) (hreal : PaletteRealization S)
    (F : UHypergraph r (Fin n))
    (hzero : density S ({⟨n, F⟩} : ForbiddenFamily r) = 0) : FaceLayered S F := by
  by_contra hF
  have hpos := positive_density_of_not_faceLayered_of_realization S hreal F hF
  rw [hzero] at hpos
  exact (lt_irrefl 0) hpos

end GeneralUniformTuran
