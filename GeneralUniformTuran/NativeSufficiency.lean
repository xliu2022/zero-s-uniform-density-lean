/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.NativeSufficiencyParameters
public import GeneralUniformTuran.NativeProductSelection
public import UniformTuran.StrongRegularity.RegularityConstruction

/-!
# Face layering forces a copy in every sufficiently large dense host

The finite product selector fixes its candidate size and positive success
probability first. Its cleanup budget then determines the initial cluster
count and the top regularity tolerance. Genuine strong regularity supplies
the partition bound, after which we choose the density error and arrange
divisibility by deleting a bounded number of vertices. The native product
model and regular-complex embedding yield an actual copy in the host.
-/

@[expose] public section

namespace GeneralUniformTuran.NativeSufficiency

open UniformTuran UniformTuran.UHypergraph UniformTuran.Regularity
open NativeSufficiencyParameters

noncomputable section

/-- Face layering implies the full finite-host forcing statement. Every
parameter is chosen before the host, and the regular partition and product
selection are supplied by their proved constructions. -/
theorem faceLayered_forces {r u : ℕ}
    (S : TestFamily r) (F : UHypergraph r (Fin u)) (hr : 2 ≤ r)
    (hEdges : F.edges.Nonempty) (hF : FaceLayered S F)
    (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ H : UHypergraph r (Fin n), Dense S d η H → ContainsCopy F H := by
  have hru : r ≤ u := by
    obtain ⟨e, he⟩ := hEdges
    have hc := Finset.card_le_univ e
    simpa only [F.uniform e he, Fintype.card_fin] using hc
  obtain ⟨N, α, hα, hselection⟩ :=
    AuxiliaryProduct.exists_native_product_selection S F hF hr d hd hd₁
  obtain ⟨σ, hσ, hσone, hσembedding, s, hrs, hcluster⟩ :=
    exists_cluster_parameters u r N (by omega) hd hα
  let ε : ℕ → (ℕ → ℕ) → ℝ := lowTolerance u r
  let tests : ℕ → (ℕ → ℕ) → ℕ := fun _ a => embeddingRequiredTests u r (d / 2) a
  have hε : ∀ t a, (∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) →
      0 < ε t a ∧ ε t a ≤ 1 := by
    intro t a ha
    exact ⟨lowTolerance_pos u r t a ha, lowTolerance_le_one u r t a⟩
  have htests : ∀ t a, (∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) →
      1 ≤ tests t a := by
    intro t a ha
    exact embeddingRequiredTests_pos u r (by positivity) a ha
  obtain ⟨T, k, hsT, hpartition⟩ :=
    StrongRegularity.partitionExistence r hr s hr hrs σ hσ hσone ε hε tests htests
  have hT : 0 < T := by omega
  let η' := d * AddressDensityBounds.fraction T r (r - 1) / 16
  have hη' : 0 < η' :=
    div_pos (mul_pos hd (AddressDensityBounds.fraction_pos hT r (r - 1))) (by norm_num)
  have hD : 0 < s * T.factorial := Nat.mul_pos (by omega) (Nat.factorial_pos T)
  obtain ⟨η, hη, n₀, hrestrict⟩ :=
    exists_dense_divisible_restriction r (by omega) (s * T.factorial) hD k hη'
  refine ⟨η, hη, n₀, ?_⟩
  intro n hn H hH
  obtain ⟨n', hkn', hdiv, f, hdense⟩ := hrestrict n hn
  have hH' : Dense S d η' (H.induced f) := hdense S d hd.le H hH
  obtain ⟨t, m, a, hst, htT, hm, ha, e, P, hlow, hbad⟩ :=
    hpartition n' hkn' hdiv (H.induced f)
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hapos : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ r - 1 → 0 < a ℓ :=
    fun ℓ hℓ hℓr => (ha ℓ hℓ hℓr).1
  have hlabels : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ r - 1 → a ℓ ≤ T :=
    fun ℓ hℓ hℓr => (ha ℓ hℓ hℓr).2
  have htpos : 0 < t := by omega
  have hrt : r ≤ t := hrs.trans hst
  have hεpos : 0 < ε t a := (hε t a hapos).1
  have hdenseSigma : Dense S d η' ((H.induced f).induced e.toEmbedding) :=
    dense_induced_equiv hH' hd.le e
  have hdenseProduct : Dense S d η'
      (((H.induced f).induced e.toEmbedding).map
        (Equiv.sigmaEquivProd (Fin t) (Fin m)).toEmbedding) :=
    dense_map_equiv hdenseSigma hd.le (Equiv.sigmaEquivProd (Fin t) (Fin m))
  have hsuccess := hselection t a (Fin m) P ((H.induced f).induced e.toEmbedding)
    (ε := ε t a) (μ := 1 / 100) (η := η') (M := r) (T := T)
    hlow hεpos.le (by norm_num) le_rfl hapos (lowTolerance_le_local u r t a)
    le_rfl hT htT hlabels hdenseProduct htpos hrt (hcluster t hst).1 le_rfl
  have hcopy : ContainsCopy F (H.induced f) :=
    NativeSelectedEmbedding.containsCopy_original_of_positive_product_selection
      P F (H.induced f) e.toEmbedding hr hru htpos hrt hapos
      hd hεpos.le hlow (le_refl r) (le_refl (1 / 100 : ℝ))
      (lowTolerance_le_local u r t a) (lowTolerance_le_global u r t a)
      (lowTolerance_le_embedding u r t a) hσ.le hσembedding (le_refl _)
      hbad hsuccess (hcluster t hst).2
  exact containsCopy_trans hcopy (containsCopy_induced H f)

/-- The native density of a face-layered forbidden hypergraph is zero. -/
theorem density_eq_zero_of_faceLayered {r u : ℕ}
    (S : TestFamily r) (F : UHypergraph r (Fin u)) (hr : 2 ≤ r)
    (hEdges : F.edges.Nonempty) (hF : FaceLayered S F) :
    density S ({⟨u, F⟩} : ForbiddenFamily r) = 0 := by
  apply (SurveyDensityBridge.density_singleton_eq_zero_iff_forces S F hEdges).mpr
  exact faceLayered_forces S F hr hEdges hF

/-- The same zero-density conclusion in the manuscript's original notation. -/
theorem singleSTuranDensity_eq_zero_of_faceLayered {r u : ℕ}
    (S : TestFamily r) (F : UHypergraph r (Fin u)) (hr : 2 ≤ r)
    (hEdges : F.edges.Nonempty) (hF : FaceLayered S F) :
    singleSTuranDensity S F = 0 := by
  rw [SurveyDensityBridge.singleSTuranDensity_eq_density]
  exact density_eq_zero_of_faceLayered S F hr hEdges hF

end

end GeneralUniformTuran.NativeSufficiency
