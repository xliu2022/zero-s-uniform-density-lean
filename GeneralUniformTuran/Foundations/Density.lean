module

public import GeneralUniformTuran.Foundations.TestSystem

/-!
# General uniform Turán density

This is the supremum over densities realized by actual finite forbidden-free
hosts. Forbidden families may be infinite or empty. No palette or extremal
characterization is built into the definition.

Formalization author and maintainer: Xizhi Liu.
-/

@[expose] public section

namespace GeneralUniformTuran

open UniformTuran

variable {r : ℕ}

/-- Lower density on every allowed set of distinct ordered tuples. -/
def Dense {V : Type*} [Fintype V] [DecidableEq V]
    (S : TestSystem r) (d eta : ℝ) (H : UHypergraph r V) : Prop :=
  ∀ Q : TestSystem.Relations S V,
    d * (TestSystem.domain S Q).card - eta * (Fintype.card V : ℝ) ^ r ≤
      (TestSystem.edgeDomain H S Q).card

theorem Dense.mono_density {V : Type*} [Fintype V] [DecidableEq V]
    {S : TestSystem r} {d d' eta : ℝ} {H : UHypergraph r V}
    (h : Dense S d eta H) (hd : d' ≤ d) : Dense S d' eta H := by
  intro Q
  exact le_trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) _) (h Q)

theorem Dense.mono_error {V : Type*} [Fintype V] [DecidableEq V]
    {S : TestSystem r} {d eta eta' : ℝ} {H : UHypergraph r V}
    (h : Dense S d eta H) (he : eta ≤ eta') : Dense S d eta' H := by
  intro Q
  exact le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right he (by positivity)) _) (h Q)

theorem dense_zero {V : Type*} [Fintype V] [DecidableEq V]
    (S : TestSystem r) (H : UHypergraph r V) {eta : ℝ} (heta : 0 ≤ eta) :
    Dense S 0 eta H := by
  intro Q
  simp only [zero_mul, zero_sub]
  exact le_trans (neg_nonpos.mpr (mul_nonneg heta (by positivity)))
    (Nat.cast_nonneg _)

/-- Stronger supported tests imply every weaker test, on the same host and
with exactly the same density and error. -/
theorem Dense.of_support {V : Type*} [Fintype V] [DecidableEq V]
    {S T : TestSystem r} {d eta : ℝ} {H : UHypergraph r V}
    (hH : Dense T d eta H) (hST : TestSystem.SupportedBy S T) :
    Dense S d eta H := by
  intro Q
  simpa only [TestSystem.domain_lift Q hST, TestSystem.edgeDomain_lift H Q hST]
    using hH (Q.lift T)

theorem dense_iff_of_same_support {V : Type*} [Fintype V] [DecidableEq V]
    (H : UHypergraph r V) {S T : TestSystem r}
    (hST : TestSystem.SupportedBy S T) (hTS : TestSystem.SupportedBy T S)
    (d eta : ℝ) : Dense S d eta H ↔ Dense T d eta H :=
  ⟨fun h => h.of_support hTS, fun h => h.of_support hST⟩

/-- Removing all non-maximal test faces changes no finite-host condition. -/
theorem dense_maximalFaces_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : UHypergraph r V) (S : TestSystem r) (d eta : ℝ) :
    Dense (TestSystem.maximalFaces S) d eta H ↔ Dense S d eta H :=
  dense_iff_of_same_support H
    (TestSystem.maximalFaces_supportedBy S) (TestSystem.supportedBy_maximalFaces S) d eta

/-- With no restrictions, the single test is all distinct ordered tuples. -/
theorem dense_empty_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : UHypergraph r V) (d eta : ℝ) :
    Dense (∅ : TestSystem r) d eta H ↔
      d * (Fintype.card (Fin r ↪ V) : ℝ) - eta * (Fintype.card V : ℝ) ^ r ≤
        (TestSystem.edgeTuples H).card := by
  constructor
  · intro h
    simpa using h (TestSystem.Relations.full ∅)
  · intro h Q
    simpa using h

/-- The single empty-face test has the same content as no restrictions.
The nonnegative error makes the possible empty test automatic. -/
theorem dense_singleton_empty_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : UHypergraph r V) (d eta : ℝ) (heta : 0 ≤ eta) :
    Dense ({∅} : TestSystem r) d eta H ↔ Dense (∅ : TestSystem r) d eta H := by
  constructor
  · intro h
    exact h.of_support (TestSystem.supportedBy_of_subset (Finset.empty_subset _))
  · intro h Q
    rcases TestSystem.domain_singleton_empty_cases Q with hQ | hQ
    · have hE : TestSystem.edgeDomain H {∅} Q = ∅ := by
        simp only [TestSystem.edgeDomain, hQ, Finset.filter_empty]
      simp only [hQ, hE, Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg heta (by positivity))
    · have hE : TestSystem.edgeDomain H {∅} Q = TestSystem.edgeTuples H := by
        simp only [TestSystem.edgeDomain, hQ, TestSystem.edgeTuples]
      simpa only [hQ, hE, Finset.card_univ] using (dense_empty_iff H d eta).mp h

/-- A density admissible for the exact mainV3 definition. -/
def Admissible (S : TestSystem r) (family : ForbiddenFamily r) (d : ℝ) : Prop :=
  d ∈ Set.Icc (0 : ℝ) 1 ∧
  ∀ eta : ℝ, 0 < eta → ∀ n0 : ℕ,
    ∃ n : ℕ, n0 ≤ n ∧ ∃ H : UHypergraph r (Fin n),
      FamilyFree family H ∧ Dense S d eta H

noncomputable def density (S : TestSystem r) (family : ForbiddenFamily r) : ℝ :=
  sSup {d : ℝ | Admissible S family d}

/-- The spectrum of arbitrary forbidden families whose members have edges. -/
def spectrum (S : TestSystem r) : Set ℝ :=
  {d | ∃ family : ForbiddenFamily r, HasEdges family ∧ density S family = d}

theorem admissible_singleton_empty_iff (family : ForbiddenFamily r) (d : ℝ) :
    Admissible ({∅} : TestSystem r) family d ↔
      Admissible (∅ : TestSystem r) family d := by
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    intro eta heta n0
    obtain ⟨n, hn, H, hfree, hdense⟩ := h eta heta n0
    exact ⟨n, hn, H, hfree, (dense_singleton_empty_iff H d eta heta.le).mp hdense⟩
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    intro eta heta n0
    obtain ⟨n, hn, H, hfree, hdense⟩ := h eta heta n0
    exact ⟨n, hn, H, hfree, (dense_singleton_empty_iff H d eta heta.le).mpr hdense⟩

theorem density_singleton_empty (family : ForbiddenFamily r) :
    density ({∅} : TestSystem r) family = density (∅ : TestSystem r) family := by
  unfold density
  congr 1
  ext d
  exact admissible_singleton_empty_iff family d

theorem spectrum_singleton_empty :
    spectrum ({∅} : TestSystem r) = spectrum (∅ : TestSystem r) := by
  ext d
  simp only [spectrum, Set.mem_ofPred_eq, density_singleton_empty]

theorem admissible_zero (S : TestSystem r) (family : ForbiddenFamily r)
    (hfamily : HasEdges family) : Admissible S family 0 := by
  refine ⟨by simp, ?_⟩
  intro eta heta n0
  exact ⟨n0, le_rfl, UHypergraph.empty r (Fin n0),
    UniformTuran.familyFree_empty family hfamily n0, dense_zero S _ heta.le⟩

theorem admissible_bddAbove (S : TestSystem r) (family : ForbiddenFamily r) :
    BddAbove {d : ℝ | Admissible S family d} := by
  refine ⟨1, ?_⟩
  intro d hd
  exact hd.1.2

theorem admissible_le_density {S : TestSystem r} {family : ForbiddenFamily r} {d : ℝ}
    (hd : Admissible S family d) : d ≤ density S family :=
  le_csSup (admissible_bddAbove S family) hd

theorem density_nonneg (S : TestSystem r) (family : ForbiddenFamily r)
    (hfamily : HasEdges family) : 0 ≤ density S family :=
  admissible_le_density (admissible_zero S family hfamily)

theorem density_le_one (S : TestSystem r) (family : ForbiddenFamily r)
    (hfamily : HasEdges family) : density S family ≤ 1 := by
  apply csSup_le ⟨0, admissible_zero S family hfamily⟩
  intro d hd
  exact hd.1.2

theorem admissible_of_support {S T : TestSystem r}
    {family : ForbiddenFamily r} {d : ℝ} (hd : Admissible T family d)
    (hST : TestSystem.SupportedBy S T) : Admissible S family d := by
  refine ⟨hd.1, ?_⟩
  intro eta heta n0
  obtain ⟨n, hn, H, hfree, hdense⟩ := hd.2 eta heta n0
  exact ⟨n, hn, H, hfree, hdense.of_support hST⟩

theorem admissible_iff_of_same_support {S T : TestSystem r}
    (hST : TestSystem.SupportedBy S T) (hTS : TestSystem.SupportedBy T S)
    (family : ForbiddenFamily r) (d : ℝ) :
    Admissible S family d ↔ Admissible T family d :=
  ⟨fun h => admissible_of_support h hTS, fun h => admissible_of_support h hST⟩

theorem density_le_of_support {S T : TestSystem r}
    (hST : TestSystem.SupportedBy S T) (family : ForbiddenFamily r)
    (hfamily : HasEdges family) : density T family ≤ density S family := by
  apply csSup_le_csSup (admissible_bddAbove S family)
    ⟨0, admissible_zero T family hfamily⟩
  intro d hd
  exact admissible_of_support hd hST

theorem density_eq_of_same_support {S T : TestSystem r}
    (hST : TestSystem.SupportedBy S T) (hTS : TestSystem.SupportedBy T S)
    (family : ForbiddenFamily r) : density S family = density T family := by
  unfold density
  congr 1
  ext d
  exact admissible_iff_of_same_support hST hTS family d

theorem density_maximalFaces (S : TestSystem r) (family : ForbiddenFamily r) :
    density (TestSystem.maximalFaces S) family = density S family :=
  density_eq_of_same_support (TestSystem.maximalFaces_supportedBy S)
    (TestSystem.supportedBy_maximalFaces S) family

theorem spectrum_maximalFaces (S : TestSystem r) :
    spectrum (TestSystem.maximalFaces S) = spectrum S := by
  ext d
  simp only [spectrum, Set.mem_ofPred_eq, density_maximalFaces]

theorem admissible_antitone_family {S : TestSystem r}
    {small large : ForbiddenFamily r} (hsub : small ⊆ large) {d : ℝ}
    (hd : Admissible S large d) : Admissible S small d := by
  refine ⟨hd.1, ?_⟩
  intro eta heta n0
  obtain ⟨n, hn, H, hfree, hdense⟩ := hd.2 eta heta n0
  exact ⟨n, hn, H, UniformTuran.familyFree_mono hsub hfree, hdense⟩

theorem density_antitone_family (S : TestSystem r)
    {small large : ForbiddenFamily r} (hsub : small ⊆ large)
    (hlarge : HasEdges large) : density S large ≤ density S small := by
  apply csSup_le_csSup (admissible_bddAbove S small)
    ⟨0, admissible_zero S large hlarge⟩
  intro d hd
  exact admissible_antitone_family hsub hd

end GeneralUniformTuran
