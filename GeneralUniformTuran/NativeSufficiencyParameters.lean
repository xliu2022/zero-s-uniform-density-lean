/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.DensityRestriction
public import UniformTuran.Regularity.EmbeddingTheorem

/-!
# Parameters for the native sufficiency argument

The cluster count controls both repeated clusters and the loss in the local
density average. The top regularity error is chosen before the lower label
counts. Finally, deleting fewer than a fixed number of vertices arranges the
divisibility required by strong regularity, even when the tests leave some
positions uncovered.
-/

@[expose] public section

namespace GeneralUniformTuran.NativeSufficiencyParameters

open UniformTuran UniformTuran.UHypergraph UniformTuran.Regularity

noncomputable section

/-- One lower tolerance serves local completion, global cleanup, and the
final embedding theorem. Its label counts are chosen by regularity later. -/
def lowTolerance (n r t : ℕ) (a : ℕ → ℕ) : ℝ :=
  min (embeddingLowTolerance n r a)
    (min (AddressCounting.uniformTolerance a t (r - 1) (1 / 4))
      (AddressCounting.uniformTolerance a r (r - 1) (1 / 100)))

theorem lowTolerance_pos (n r t : ℕ) (a : ℕ → ℕ)
    (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k) :
    0 < lowTolerance n r t a :=
  lt_min (embeddingLowTolerance_pos n r a ha)
    (lt_min (AddressCounting.uniformTolerance_pos a t (r - 1) (by norm_num) ha)
      (AddressCounting.uniformTolerance_pos a r (r - 1) (by norm_num) ha))

theorem lowTolerance_le_one (n r t : ℕ) (a : ℕ → ℕ) :
    lowTolerance n r t a ≤ 1 :=
  (min_le_left _ _).trans (embeddingLowTolerance_le_one n r a)

theorem lowTolerance_le_embedding (n r t : ℕ) (a : ℕ → ℕ) :
    lowTolerance n r t a ≤ embeddingLowTolerance n r a := min_le_left _ _

theorem lowTolerance_le_global (n r t : ℕ) (a : ℕ → ℕ) :
    lowTolerance n r t a ≤ AddressCounting.uniformTolerance a t (r - 1) (1 / 4) :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem lowTolerance_le_local (n r t : ℕ) (a : ℕ → ℕ) :
    lowTolerance n r t a ≤ AddressCounting.uniformTolerance a r (r - 1) (1 / 100) :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- The selector's positive probability leaves a strict margin after both
native cleanup losses, uniformly for every later cluster count `t ≥ s`. -/
theorem exists_cluster_parameters (n r N : ℕ) (hr : 0 < r)
    {d α : ℝ} (hd : 0 < d) (hα : 0 < α) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ σ ≤ embeddingSigma n r (d / 2) ∧
      ∃ s : ℕ, r ≤ s ∧ ∀ t : ℕ, s ≤ t →
        (r : ℝ) ^ 2 / t ≤ d / 32 ∧
          (N : ℝ) ^ 2 / t + (N.choose r : ℝ) * (2 * σ) < α := by
  let σ := min (embeddingSigma n r (d / 2))
    (α / (8 * ((N.choose r : ℝ) + 1)))
  have hσ : 0 < σ := lt_min (embeddingSigma_pos n r (by positivity)) (by positivity)
  have hσemb : σ ≤ embeddingSigma n r (d / 2) := min_le_left _ _
  have hσone : σ ≤ 1 := hσemb.trans (embeddingSigma_le_one n r (by positivity))
  have hbad : (N.choose r : ℝ) * (2 * σ) < α / 4 := by
    have hsmall : σ ≤ α / (8 * ((N.choose r : ℝ) + 1)) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0 < 8 * ((N.choose r : ℝ) + 1))).mp hsmall
    nlinarith
  obtain ⟨s, hs⟩ := exists_nat_gt
    (max (r : ℝ) (max (32 * (r : ℝ) ^ 2 / d) (4 * (N : ℝ) ^ 2 / α)))
  have hrs : r ≤ s := by
    have : (r : ℝ) ≤ s := (le_max_left _ _).trans hs.le
    exact_mod_cast this
  refine ⟨σ, hσ, hσone, hσemb, s, hrs, ?_⟩
  intro t hst
  have ht : (0 : ℝ) < t := by exact_mod_cast hr.trans_le (hrs.trans hst)
  have hstR : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hlocal : 32 * (r : ℝ) ^ 2 / d ≤ t :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hs.le.trans hstR))
  have hcollision : 4 * (N : ℝ) ^ 2 / α ≤ t :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hs.le.trans hstR))
  refine ⟨?_, ?_⟩
  · apply (div_le_iff₀ ht).mpr
    have h := (div_le_iff₀ hd).mp hlocal
    nlinarith
  · have hcoll : (N : ℝ) ^ 2 / t ≤ α / 4 := by
      apply (div_le_iff₀ ht).mpr
      have h := (div_le_iff₀ hα).mp hcollision
      nlinarith
    linarith

/-- An equinumerous relabeling preserves general density, including test
families which do not cover all positions. -/
theorem dense_induced_equiv {r : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {S : TestSystem r} {d η : ℝ} {H : UHypergraph r W}
    (hH : Dense S d η H) (hd : 0 ≤ d) (e : V ≃ W) :
    Dense S d η (H.induced e.toEmbedding) := by
  apply DensityRestriction.dense_induced hH hd e.toEmbedding
  rw [Fintype.card_congr e]
  simp

/-- Relabeling by an equivalence is restriction along its inverse. -/
theorem map_equiv_eq_induced_symm {r : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : UHypergraph r V) (e : V ≃ W) :
    H.map e.toEmbedding = H.induced e.symm.toEmbedding := by
  apply ext_edges
  ext E
  simp only [mem_map, mem_induced]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨by simpa using H.uniform A hA, ?_⟩
    simpa only [Finset.map_map, Function.Embedding.equiv_toEmbedding_trans_symm_toEmbedding,
      Finset.map_refl] using hA
  · rintro ⟨_hE, hE⟩
    refine ⟨E.map e.symm.toEmbedding, hE, ?_⟩
    simp only [Finset.map_map, Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding,
      Finset.map_refl]

theorem dense_map_equiv {r : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {S : TestSystem r} {d η : ℝ} {H : UHypergraph r V}
    (hH : Dense S d η H) (hd : 0 ≤ d) (e : V ≃ W) :
    Dense S d η (H.map e.toEmbedding) := by
  rw [map_equiv_eq_induced_symm]
  exact dense_induced_equiv hH hd e.symm

/-- The numerical cost of rounding down to a multiple of `D` is absorbed by
a smaller initial density error. The bounds are chosen before the host. -/
theorem exists_divisible_restriction_error (r : ℕ) (hr : 0 < r)
    (D : ℕ) (hD : 0 < D) (k : ℕ) {η' : ℝ} (hη' : 0 < η') :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ m : ℕ, k ≤ m ∧ D ∣ m ∧ m ≤ n ∧
        η * (n : ℝ) ^ r + r * ((n : ℝ) - m) * (n : ℝ) ^ (r - 1) ≤
          η' * (m : ℝ) ^ r := by
  let η := η' / (2 * 2 ^ r)
  have hη : 0 < η := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge ((r : ℝ) * D / η)
  refine ⟨η, hη, max (2 * max k D) K, ?_⟩
  intro n hn
  let m := D * (n / D)
  have hmle : m ≤ n := Nat.mul_div_le _ _
  have hmod : n % D < D := Nat.mod_lt n hD
  have hsum : m + n % D = n := Nat.div_add_mod n D
  have hnlarge : 2 * max k D ≤ n := (le_max_left _ _).trans hn
  have hnk : 2 * k ≤ n := (Nat.mul_le_mul_left 2 (le_max_left k D)).trans hnlarge
  have hnD : 2 * D ≤ n := (Nat.mul_le_mul_left 2 (le_max_right k D)).trans hnlarge
  have hkm : k ≤ m := by omega
  have hn2 : n ≤ 2 * m := by omega
  have hgap : n - m ≤ D := by omega
  have hbudget : (r : ℝ) * D ≤ η * n := by
    have hKn : K ≤ n := (le_max_right _ _).trans hn
    have hbound : (r : ℝ) * D / η ≤ n := hK.trans (by exact_mod_cast hKn)
    have h := (div_le_iff₀ hη).mp hbound
    linarith
  have hgapR : (n : ℝ) - m ≤ D := by
    have : (n : ℝ) ≤ m + D := by exact_mod_cast (show n ≤ m + D by omega)
    linarith
  have hpow : (n : ℝ) ^ r ≤ (2 * m : ℝ) ^ r :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn2) r
  have hpower : (n : ℝ) * (n : ℝ) ^ (r - 1) = (n : ℝ) ^ r := by
    rw [← pow_succ']
    congr 1
    omega
  refine ⟨m, hkm, ⟨n / D, rfl⟩, hmle, ?_⟩
  calc
    η * (n : ℝ) ^ r + r * ((n : ℝ) - m) * (n : ℝ) ^ (r - 1)
        ≤ η * (n : ℝ) ^ r + ((r : ℝ) * D) * (n : ℝ) ^ (r - 1) := by
      gcongr
    _ ≤ η * (n : ℝ) ^ r + (η * n) * (n : ℝ) ^ (r - 1) := by
      gcongr
    _ = 2 * η * (n : ℝ) ^ r := by rw [mul_assoc, hpower]; ring
    _ ≤ 2 * η * (2 * m : ℝ) ^ r :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = η' * (m : ℝ) ^ r := by
      dsimp [η]
      rw [mul_pow]
      field_simp

/-- Every sufficiently large general uniformly dense host has a large
induced host of the required divisible order and prescribed density error. -/
theorem exists_dense_divisible_restriction (r : ℕ) (hr : 0 < r)
    (D : ℕ) (hD : 0 < D) (k : ℕ) {η' : ℝ} (hη' : 0 < η') :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ m : ℕ, k ≤ m ∧ D ∣ m ∧ ∃ f : Fin m ↪ Fin n,
        ∀ (S : TestSystem r) (d : ℝ), 0 ≤ d → ∀ H : UHypergraph r (Fin n),
          Dense S d η H → Dense S d η' (H.induced f) := by
  obtain ⟨η, hη, n₀, hsize⟩ := exists_divisible_restriction_error r hr D hD k hη'
  refine ⟨η, hη, n₀, ?_⟩
  intro n hn
  obtain ⟨m, hkm, hDm, hmn, herror⟩ := hsize n hn
  refine ⟨m, hkm, hDm, Fin.castLEEmb hmn, ?_⟩
  intro S d hd H hH
  apply DensityRestriction.dense_induced_of_vertex_loss hH hd (Fin.castLEEmb hmn)
  simpa only [Fintype.card_fin] using herror

end

end GeneralUniformTuran.NativeSufficiencyParameters
