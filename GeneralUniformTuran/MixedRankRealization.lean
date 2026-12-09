module

public import GeneralUniformTuran.MixedRankRandomSlices
public import GeneralUniformTuran.MixedRankSliceBridge
public import GeneralUniformTuran.PaletteRealization

/-!
# Actual mixed-rank palette realization and unconditional necessity

The probability construction supplies one physical-face coloring satisfying
every conditional slice. Exact slicing and telescoping give the native
all-tests density of its actual host. A finite typed palette with positive
completion therefore has a fixed positive realized density, chosen before
the error and host-size lower bound. No realization or embedding axiom is used.

This completes the necessary direction of the zero-density characterization.
The converse is proved in `NativeSufficiency.lean`; `Characterization.lean`
combines the two directions.
-/

@[expose] public section

namespace GeneralUniformTuran.MixedRankRealization

open UniformTuran FinitePalette
open scoped Classical

noncomputable section

variable {r : ℕ}

/-- For every positive error, one order threshold works for all finite common
alphabets, palettes, probability weights and original test systems. -/
theorem exists_uniform_dense_threshold (r : ℕ) (eta : ℝ) (heta : 0 < eta) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      ∀ (C : Type*) [Fintype C] [Nonempty C],
      ∀ (P : FinitePalette (ProperCoordinate r) C) (w : C → ℝ)
        (_hw : IsProbabilityWeight w) (S : TestSystem r) (d : ℝ),
      (∀ σ : Equiv.Perm (Fin r), ∀ a : ProperCoordinate r → C,
        d ≤ conditionalValue P w (faceInputMask (permuteTests σ S)) a) →
      ∃ color : Finset (Fin n) → C, (∀ s, 0 < w (color s)) ∧
        Dense S d eta (MixedRankHost.graph P color) := by
  let ζ : ℝ := eta / ((MixedRankCounting.errorConstant r : ℝ) + 1)
  have hden : 0 < (MixedRankCounting.errorConstant r : ℝ) + 1 := by positivity
  have hζ : 0 < ζ := div_pos heta hden
  obtain ⟨N, hN, hwork⟩ := MixedRankRandomSlices.exists_uniform_order_threshold r ζ hζ
  refine ⟨N, hN, ?_⟩
  intro n hn C _ _ P w hw S d hd
  let fallback : C := Classical.choice (inferInstance : Nonempty C)
  obtain ⟨color, hsupport, hslice⟩ := hwork n hn C P w hw fallback
  have hdisc := MixedRankSliceBridge.completionDiscrepancy_of_centeredSums
    P S w hw color fallback (hN.trans_le hn) ζ hslice
  have hdense := MixedRankCounting.dense_of_completionDiscrepancy
    P S w color hζ.le hdisc hd
  have herr : (MixedRankCounting.errorConstant r : ℝ) * ζ ≤ eta := by
    dsimp only [ζ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    nlinarith [heta.le]
  exact ⟨color, hsupport, hdense.mono_error herr⟩

/-- A fixed conditional lower bound is realized by genuine arbitrarily large
hosts, with one consistent independent variable for each physical face. -/
theorem exists_dense_colored_host {C : Type*} [Fintype C] [Nonempty C]
    (P : FinitePalette (ProperCoordinate r) C) (w : C → ℝ)
    (hw : IsProbabilityWeight w) (S : TestSystem r) (d : ℝ)
    (hd : ∀ σ : Equiv.Perm (Fin r), ∀ a : ProperCoordinate r → C,
      d ≤ conditionalValue P w (faceInputMask (permuteTests σ S)) a)
    (eta : ℝ) (heta : 0 < eta) (n0 : ℕ) :
    ∃ n ≥ n0, ∃ color : Finset (Fin n) → C,
      (∀ s, 0 < w (color s)) ∧ Dense S d eta (MixedRankHost.graph P color) := by
  obtain ⟨N, _, hwork⟩ := exists_uniform_dense_threshold r eta heta
  obtain ⟨color, hs, hdense⟩ := hwork (max n0 N) (le_max_right _ _) C P w hw S d hd
  exact ⟨max n0 N, le_max_left _ _, color, hs, hdense⟩

/-- The formerly outstanding random-realization obligation is now proved.
The density is fixed by the finite palette before eta and n0 are quantified. -/
theorem paletteRealization (S : TestFamily r) : PaletteRealization S := by
  intro P hP
  obtain ⟨d, hd, hd1, hbound⟩ :=
    MixedRankAveraging.facePalette_uniform_bound P (permutedInputMasks S) hP
  refine ⟨d, hd, hd1, ?_⟩
  intro eta heta n0
  obtain ⟨n, hn, color, _hsupport, hdense⟩ := exists_dense_colored_host
    (MixedRankAlphabet.finitePalette P)
    (MixedRankAveraging.uniformWeight (MixedRankAlphabet.Alphabet P))
    MixedRankAveraging.uniformWeight_probability S d
    (fun σ a => hbound _ ⟨σ, rfl⟩ a) eta heta n0
  exact ⟨n, hn, MixedRankHost.graph (MixedRankAlphabet.finitePalette P) color,
    hdense, MixedRankHost.graph_admits P color⟩

end
end GeneralUniformTuran.MixedRankRealization

namespace GeneralUniformTuran

open UniformTuran

/-- An explicit finite obstruction has a genuinely positive native Turán
density. No random-host realization hypothesis remains. -/
theorem positive_density_of_not_faceLayered {r n : ℕ}
    (S : TestFamily r) (F : UHypergraph r (Fin n)) (hF : ¬ FaceLayered S F) :
    0 < density S ({⟨n, F⟩} : ForbiddenFamily r) :=
  positive_density_of_not_faceLayered_of_realization S
    (MixedRankRealization.paletteRealization S) F hF

/-- The necessary direction of the main theorem, for the original host-based
density. The finite characterization and actual random realization are both
proved prerequisites, not assumptions supplied by this declaration. -/
theorem faceLayered_of_density_zero {r n : ℕ}
    (S : TestFamily r) (F : UHypergraph r (Fin n))
    (hzero : density S ({⟨n, F⟩} : ForbiddenFamily r) = 0) : FaceLayered S F :=
  faceLayered_of_density_zero_of_realization S
    (MixedRankRealization.paletteRealization S) F hzero

end GeneralUniformTuran
