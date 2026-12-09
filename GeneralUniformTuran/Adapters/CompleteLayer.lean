/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Foundations.Density
public import GeneralUniformTuran.Adapters.OrderedCounting
public import UniformTuran.CoordinateConversionOne
public import UniformTuran.Main

/-!
# Complete layers and the existing uniform Turán density

General test domains retain the manuscript's injective ordered tuples. The
complete layer is identified with the older coordinate-test definition by
explicit changes of index subtype. Exact factorial counting gives the reverse
implication to the old one-auxiliary-graph test; the already proved coordinate
model conversion gives the forward asymptotic implication, including `j = 1`.

The resulting equality transfers the existing arbitrary-family `N⁻ᴺ` gap to
the manuscript's general test density. No gap or realization hypothesis is
introduced as a parameter.
-/

public section

namespace GeneralUniformTuran

open UniformTuran

noncomputable section

variable {r j : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

namespace TestSystem

/-- Re-index complete-layer relations by the old cardinality subtype. -/
def toCoordinateFamily (Q : Relations (layer r j) V) : CoordinateFamily r j V :=
  fun I => Q ⟨I.val, mem_layer.mpr I.property⟩

/-- Re-index old face relations by membership in the actual complete layer. -/
def ofCoordinateFamily (G : CoordinateFamily r j V) : Relations (layer r j) V :=
  fun I => G ⟨I.val, mem_layer.mp I.property⟩

theorem domain_layer_eq_coordinateTupleSet (Q : Relations (layer r j) V) :
    domain (layer r j) Q = coordinateTupleSet (toCoordinateFamily Q) := by
  ext x
  simp only [mem_domain, mem_coordinateTupleSet]
  constructor
  · intro h I
    exact h ⟨I.val, mem_layer.mpr I.property⟩
  · intro h I
    exact h ⟨I.val, mem_layer.mp I.property⟩

theorem domain_ofCoordinateFamily (G : CoordinateFamily r j V) :
    domain (layer r j) (ofCoordinateFamily G) = coordinateTupleSet G := by
  rw [domain_layer_eq_coordinateTupleSet]
  rfl

theorem edgeDomain_layer_eq_coordinateEdgeTupleSet (H : UHypergraph r V)
    (Q : Relations (layer r j) V) :
    edgeDomain H (layer r j) Q = coordinateEdgeTupleSet H (toCoordinateFamily Q) := by
  rw [edgeDomain, domain_layer_eq_coordinateTupleSet]
  rfl

theorem edgeDomain_ofCoordinateFamily (H : UHypergraph r V)
    (G : CoordinateFamily r j V) :
    edgeDomain H (layer r j) (ofCoordinateFamily G) = coordinateEdgeTupleSet H G := by
  rw [edgeDomain, domain_ofCoordinateFamily]
  rfl

end TestSystem

/-- This is an exact equivalence of two ordered finite-host definitions.
The later equivalence with a single unordered test is asymptotic. -/
theorem dense_layer_iff_coordinateDense (H : UHypergraph r V) (d eta : ℝ) :
    Dense (TestSystem.layer r j) d eta H ↔ CoordinateDense j d eta H := by
  constructor
  · intro h G
    have hG := h (TestSystem.ofCoordinateFamily G)
    simpa only [TestSystem.domain_ofCoordinateFamily,
      TestSystem.edgeDomain_ofCoordinateFamily] using hG
  · intro h Q
    have hQ := h (TestSystem.toCoordinateFamily Q)
    simpa only [TestSystem.domain_layer_eq_coordinateTupleSet,
      TestSystem.edgeDomain_layer_eq_coordinateEdgeTupleSet] using hQ

/-- Complete-layer and conventional admissibility have the same density
parameter, the same arbitrary forbidden family, and all positive tolerances.
At level one the forward construction may pass to an induced subhypergraph. -/
theorem admissible_layer_iff_uniformAdmissible
    (hj : 1 ≤ j) (hjr : j ≤ r) (family : ForbiddenFamily r) (d : ℝ) :
    Admissible (TestSystem.layer r j) family d ↔ UniformTuran.Admissible j family d := by
  constructor
  · rintro ⟨hd, hmodels⟩
    refine ⟨hd, ?_⟩
    intro eta heta N
    obtain ⟨n, hn, H, hfree, hdense⟩ := hmodels eta heta N
    exact ⟨n, hn, H, hfree, coordinateDense_to_uniformDense heta.le
      ((dense_layer_iff_coordinateDense H d eta).mp hdense)⟩
  · intro hd
    refine ⟨hd.1, ?_⟩
    intro eta heta N
    obtain ⟨n, hn, H, hfree, hdense⟩ :=
      admissible_coordinate_models_of_one_le hj hjr hd eta heta N
    exact ⟨n, hn, H, hfree, (dense_layer_iff_coordinateDense H d eta).mpr hdense⟩

/-- The complete-layer parameter identity for arbitrary forbidden families.
No nonempty-edge assumption is required merely to identify the two suprema. -/
theorem density_layer_eq_uniformTuranDensity
    (hj : 1 ≤ j) (hjr : j ≤ r) (family : ForbiddenFamily r) :
    density (TestSystem.layer r j) family = uniformTuranDensity j family := by
  unfold density uniformTuranDensity
  congr 1
  ext d
  exact admissible_layer_iff_uniformAdmissible hj hjr family d

/-- The gap used in mainV3, Theorem 1.1(iv), expressed in the manuscript's
general ordered-test density. Forbidden families may be infinite or empty. -/
theorem intermediate_layer_gap
    (hr : 4 ≤ r) (hj : 1 ≤ j) (hjr : j ≤ r - 3)
    (family : ForbiddenFamily r) (hfamily : HasEdges family) :
    density (TestSystem.layer r j) family = 0 ∨
      (r.choose (j + 1) : ℝ)⁻¹ ^ (r.choose (j + 1)) ≤
        density (TestSystem.layer r j) family := by
  rw [density_layer_eq_uniformTuranDensity hj (by omega)]
  exact uniformTuranDensity_gap hr hj hjr family hfamily

/-- The numerical gap is genuinely excluded for each admissible family. -/
theorem intermediate_layer_density_not_mem_gap
    (hr : 4 ≤ r) (hj : 1 ≤ j) (hjr : j ≤ r - 3)
    (family : ForbiddenFamily r) (hfamily : HasEdges family) :
    density (TestSystem.layer r j) family ∉
      Set.Ioo 0 ((r.choose (j + 1) : ℝ)⁻¹ ^ (r.choose (j + 1))) := by
  rcases intermediate_layer_gap hr hj hjr family hfamily with hzero | hlower
  · intro h
    exact (ne_of_gt h.1) hzero
  · intro h
    exact (not_lt_of_ge hlower) h.2

/-- The exclusion half of mainV3, Theorem 1.1(iv), as a spectrum inclusion.
This does not assert realization of the positive interval. -/
theorem intermediate_layer_spectrum_subset
    (hr : 4 ≤ r) (hj : 1 ≤ j) (hjr : j ≤ r - 3) :
    spectrum (TestSystem.layer r j) ⊆
      ({0} : Set ℝ) ∪
        Set.Icc ((r.choose (j + 1) : ℝ)⁻¹ ^ (r.choose (j + 1))) 1 := by
  rintro a ⟨family, hfamily, rfl⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc]
  rcases intermediate_layer_gap hr hj hjr family hfamily with hzero | hlower
  · exact Or.inl hzero
  · exact Or.inr ⟨hlower, density_le_one _ family hfamily⟩

end

end GeneralUniformTuran
