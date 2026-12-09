module

import GeneralUniformTuran.FacePaletteObstruction
import GeneralUniformTuran.FinitePalette
import GeneralUniformTuran.PaletteCopyTransfer

/-!
# Independently expanded finite-core statements

The first check uses numerical positive completion fractions and an arbitrary
finite color type. The second concludes exclusion of every ordinary injective
copy from an actual host coloring, with no order-preservation restriction.
-/

open GeneralUniformTuran UniformTuran

example {r n : ℕ} (S : TestFamily r) (F : UHypergraph r (Fin n)) :
    FaceLayered S F ↔
      ∀ (K : Type) [Fintype K] (colorType : K → Fin r),
        Function.Surjective colorType →
        ∀ P : TypedPalette (@coordinateArity r) colorType,
          (∃ δ : ℝ, 0 < δ ∧ ∀ I ∈ permutedInputMasks S,
            ∀ a : TypedInput (@coordinateArity r) colorType I, δ ≤ P.completionFraction a) →
          ∃ σ : Equiv.Perm (Fin n), (faceArray (F.map σ.toEmbedding)).Admits P := by
  constructor
  · rintro ⟨σ, hσ⟩ K _ colorType hcolors P hpositive
    exact ⟨σ, hσ.admits P
      ((P.hasPositiveCompletion_iff_uniform_fraction _ hcolors).mpr hpositive) hcolors⟩
  · intro hall
    apply (faceLayered_iff_admits_every_finite_palette S F).mpr
    intro P hP
    exact @hall P.Color P.colorFinite P.colorType P.colors_surjective P.palette
      ((P.palette.hasPositiveCompletion_iff_uniform_fraction _ P.colors_surjective).mp hP)

example {r n m : ℕ} {K : Type} {colorType : K → Fin r}
    (F : UHypergraph r (Fin n)) (H : UHypergraph r (Fin m))
    (P : TypedPalette (@coordinateArity r) colorType)
    (hexcludes : ∀ σ : Equiv.Perm (Fin n),
      ¬ (faceArray (F.map σ.toEmbedding)).Admits P)
    (color : ActualFace r m → K)
    (htyped : ∀ A, colorType (color A) = actualFaceArity A)
    (hedges : ∀ e : {e // e ∈ H.edges},
      (fun A => color (orderedFace H e A)) ∈ P.allowed) :
    ¬ ∃ f : Fin n ↪ Fin m, ∀ e ∈ F.edges, e.map f ∈ H.edges := by
  exact PaletteCopyTransfer.isFree_of_forbids_all_orders P hexcludes ⟨color, htyped, hedges⟩
