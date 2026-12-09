module

public import GeneralUniformTuran.TestSystem
public import UniformTuran.UniformDensity

/-!
# Density tested by an arbitrary family of coordinate sets

This is the ordered injective-tuple definition from the manuscript. The
supremum is defined independently of the face-layered characterization.
The elementary supremum arguments extend `UniformTuran.UniformDensity`.
-/

@[expose] public section

open scoped Classical

namespace GeneralUniformTuran

open UniformTuran UniformTuran.UHypergraph

noncomputable section

variable {r : ℕ}

/-- Relations on all coordinate sets; only the sets in the test family are used. -/
abbrev TestRelations (r : ℕ) (V : Type*) [Fintype V] :=
  (I : Coordinate r) → Finset (I → V)

/-- The unordered edge underlying an injective ordered tuple. -/
def orderedTupleImage {V : Type*} [DecidableEq V] (x : Fin r ↪ V) : Finset V :=
  Finset.univ.map x

@[simp] theorem orderedTupleImage_card {V : Type*} [DecidableEq V]
    (x : Fin r ↪ V) : (orderedTupleImage x).card = r := by
  simp [orderedTupleImage]

/-- The injective tuples accepted by a coordinate test system. -/
def testTupleSet {V : Type*} [Fintype V] [DecidableEq V]
    (S : TestFamily r) (G : TestRelations r V) : Finset (Fin r ↪ V) :=
  Finset.univ.filter (fun x => ∀ I ∈ S, (fun i : I => x i.val) ∈ G I)

@[simp] theorem mem_testTupleSet {V : Type*} [Fintype V] [DecidableEq V]
    {S : TestFamily r} {G : TestRelations r V} {x : Fin r ↪ V} :
    x ∈ testTupleSet S G ↔ ∀ I ∈ S, (fun i : I => x i.val) ∈ G I := by
  simp [testTupleSet]

/-- Accepted tuples whose underlying set is an actual host edge. -/
def testEdgeTupleSet {V : Type*} [Fintype V] [DecidableEq V]
    (S : TestFamily r) (H : UHypergraph r V) (G : TestRelations r V) :
    Finset (Fin r ↪ V) :=
  (testTupleSet S G).filter (fun x => orderedTupleImage x ∈ H.edges)

@[simp] theorem mem_testEdgeTupleSet {V : Type*} [Fintype V] [DecidableEq V]
    {S : TestFamily r} {H : UHypergraph r V} {G : TestRelations r V}
    {x : Fin r ↪ V} :
    x ∈ testEdgeTupleSet S H G ↔
      x ∈ testTupleSet S G ∧ orderedTupleImage x ∈ H.edges := by
  simp only [testEdgeTupleSet, Finset.mem_filter]

/-- The manuscript's `(d,η,S)`-density condition, normalized by `|V|^r`. -/
def SDense {V : Type*} [Fintype V] [DecidableEq V]
    (S : TestFamily r) (d eta : ℝ) (H : UHypergraph r V) : Prop :=
  ∀ G : TestRelations r V,
    d * (testTupleSet S G).card - eta * (Fintype.card V : ℝ) ^ r ≤
      (testEdgeTupleSet S H G).card

theorem sDense_mono_density {V : Type*} [Fintype V] [DecidableEq V]
    {S : TestFamily r} {H : UHypergraph r V} {d d' eta : ℝ}
    (h : SDense S d eta H) (hd : d' ≤ d) : SDense S d' eta H := by
  intro G
  have hmul := mul_le_mul_of_nonneg_right hd
    (show (0 : ℝ) ≤ (testTupleSet S G).card by positivity)
  exact le_trans (sub_le_sub_right hmul _) (h G)

theorem sDense_mono_error {V : Type*} [Fintype V] [DecidableEq V]
    {S : TestFamily r} {H : UHypergraph r V} {d eta eta' : ℝ}
    (h : SDense S d eta H) (he : eta ≤ eta') : SDense S d eta' H := by
  intro G
  have hmul := mul_le_mul_of_nonneg_right he
    (show (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ r by positivity)
  exact le_trans (sub_le_sub_left hmul _) (h G)

theorem sDense_zero {V : Type*} [Fintype V] [DecidableEq V]
    (S : TestFamily r) (H : UHypergraph r V) {eta : ℝ} (heta : 0 ≤ eta) :
    SDense S 0 eta H := by
  intro G
  have hpow : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ r := by positivity
  have hcard : (0 : ℝ) ≤ (testEdgeTupleSet S H G).card := by positivity
  simp only [zero_mul, zero_sub]
  exact le_trans (neg_nonpos.mpr (mul_nonneg heta hpow)) hcard

/-- Removing tests weakens the density requirement. -/
theorem sDense_of_tests_subset {V : Type*} [Fintype V] [DecidableEq V]
    {S T : TestFamily r} {H : UHypergraph r V} {d eta : ℝ}
    (hST : S ⊆ T) (h : SDense T d eta H) : SDense S d eta H := by
  intro G
  let G' : TestRelations r V := fun I => if I ∈ S then G I else Finset.univ
  have htuples : testTupleSet T G' = testTupleSet S G := by
    ext x
    simp only [mem_testTupleSet]
    constructor
    · intro hx I hI
      simpa [G', hI] using hx I (hST hI)
    · intro hx I _
      by_cases hI : I ∈ S
      · simpa [G', hI] using hx I hI
      · simp [G', hI]
  have hedges : testEdgeTupleSet T H G' = testEdgeTupleSet S H G := by
    simp only [testEdgeTupleSet, htuples]
  simpa only [htuples, hedges] using h G'

/-- Asymptotically attainable density, using actual finite free hosts. -/
def SAdmissible (S : TestFamily r) (family : ForbiddenFamily r) (d : ℝ) : Prop :=
  d ∈ Set.Icc (0 : ℝ) 1 ∧
  ∀ eta : ℝ, 0 < eta → ∀ n0 : ℕ,
    ∃ n : ℕ, n0 ≤ n ∧ ∃ H : UHypergraph r (Fin n),
      FamilyFree family H ∧ SDense S d eta H

/-- The original host-based Turán density; no palette property enters this definition. -/
def sTuranDensity (S : TestFamily r) (family : ForbiddenFamily r) : ℝ :=
  sSup {d : ℝ | SAdmissible S family d}

def singleSTuranDensity {n : ℕ} (S : TestFamily r)
    (F : UHypergraph r (Fin n)) : ℝ :=
  sTuranDensity S {⟨n, F⟩}

theorem sAdmissible_zero (S : TestFamily r) (family : ForbiddenFamily r)
    (hfamily : HasEdges family) : SAdmissible S family 0 := by
  refine ⟨by simp, ?_⟩
  intro eta heta n0
  exact ⟨n0, le_rfl, UHypergraph.empty r (Fin n0),
    familyFree_empty family hfamily n0, sDense_zero S _ heta.le⟩

theorem sAdmissible_bddAbove (S : TestFamily r) (family : ForbiddenFamily r) :
    BddAbove {d : ℝ | SAdmissible S family d} := by
  refine ⟨1, ?_⟩
  intro d hd
  exact hd.1.2

theorem sAdmissible_le_density {S : TestFamily r} {family : ForbiddenFamily r}
    {d : ℝ} (hd : SAdmissible S family d) : d ≤ sTuranDensity S family :=
  le_csSup (sAdmissible_bddAbove S family) hd

theorem sTuranDensity_nonneg (S : TestFamily r) (family : ForbiddenFamily r)
    (hfamily : HasEdges family) : 0 ≤ sTuranDensity S family :=
  sAdmissible_le_density (sAdmissible_zero S family hfamily)

theorem sTuranDensity_le_one (S : TestFamily r) (family : ForbiddenFamily r)
    (hfamily : HasEdges family) : sTuranDensity S family ≤ 1 := by
  apply csSup_le ⟨0, sAdmissible_zero S family hfamily⟩
  intro d hd
  exact hd.1.2

theorem sAdmissible_antitone_family {S : TestFamily r}
    {small large : ForbiddenFamily r} (hsub : small ⊆ large)
    {d : ℝ} (hd : SAdmissible S large d) : SAdmissible S small d := by
  refine ⟨hd.1, ?_⟩
  intro eta heta n0
  rcases hd.2 eta heta n0 with ⟨n, hn, H, hfree, hdense⟩
  exact ⟨n, hn, H, familyFree_mono hsub hfree, hdense⟩

theorem sTuranDensity_antitone_family {S : TestFamily r}
    {small large : ForbiddenFamily r} (hsub : small ⊆ large)
    (hlarge : HasEdges large) : sTuranDensity S large ≤ sTuranDensity S small := by
  apply csSup_le_csSup (sAdmissible_bddAbove S small)
    ⟨0, sAdmissible_zero S large hlarge⟩
  intro d hd
  exact sAdmissible_antitone_family hsub hd

/-- The finite-host forcing formulation, for a forbidden family. -/
def SForcesFamily (S : TestFamily r) (family : ForbiddenFamily r) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ eta : ℝ, 0 < eta ∧
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ H : UHypergraph r (Fin n),
      SDense S d eta H → ¬ FamilyFree family H

/-- Exact bridge from the supremum definition to finite forcing. -/
theorem sTuranDensity_eq_zero_iff_forcesFamily
    (S : TestFamily r) (family : ForbiddenFamily r) (hfamily : HasEdges family) :
    sTuranDensity S family = 0 ↔ SForcesFamily S family := by
  classical
  constructor
  · intro hzero d hd hd1
    by_contra h
    push Not at h
    have hadm : SAdmissible S family d := by
      refine ⟨⟨hd.le, hd1⟩, ?_⟩
      intro eta heta n0
      rcases h eta heta n0 with ⟨n, hn, H, hdense, hfree⟩
      exact ⟨n, hn, H, hfree, hdense⟩
    have hle := sAdmissible_le_density hadm
    rw [hzero] at hle
    exact (not_le_of_gt hd) hle
  · intro hforces
    apply le_antisymm _ (sTuranDensity_nonneg S family hfamily)
    apply csSup_le ⟨0, sAdmissible_zero S family hfamily⟩
    intro d hd
    by_contra hnot
    have hdpos : 0 < d := lt_of_not_ge hnot
    rcases hforces d hdpos hd.1.2 with ⟨eta, heta, n0, hforce⟩
    rcases hd.2 eta heta n0 with ⟨n, hn, H, hfree, hdense⟩
    exact hforce n hn H hdense hfree

/-- The exact single-forbidden-hypergraph formulation used by the main theorem. -/
theorem singleSTuranDensity_eq_zero_iff {m : ℕ}
    (S : TestFamily r) (F : UHypergraph r (Fin m)) (hF : F.edges.Nonempty) :
    singleSTuranDensity S F = 0 ↔
      ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ eta : ℝ, 0 < eta ∧
        ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ H : UHypergraph r (Fin n),
          SDense S d eta H → ContainsCopy F H := by
  classical
  have hfamily : HasEdges ({⟨m, F⟩} : ForbiddenFamily r) := by
    simpa [HasEdges] using hF
  rw [singleSTuranDensity, sTuranDensity_eq_zero_iff_forcesFamily _ _ hfamily]
  simp only [SForcesFamily, familyFree_singleton, IsFree, not_not]

end

end GeneralUniformTuran
