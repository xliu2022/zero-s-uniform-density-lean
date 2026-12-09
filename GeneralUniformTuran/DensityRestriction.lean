module

public import GeneralUniformTuran.SurveyDensityBridge
public import UniformTuran.InducedDensity

/-!
# Restricting general uniform density to fewer vertices

For a general test family, some positions may not occur in any test. Extending
the test relations by zero consequently need not keep every accepted tuple
inside the retained vertices. The extra tuples are counted explicitly here.
Deleting vertices costs at most the difference of the two ambient `r`th powers.
When the tests cover every position, the extra loss is zero.
-/

@[expose] public section

namespace GeneralUniformTuran.DensityRestriction

open UniformTuran UniformTuran.UHypergraph UniformTuran.CoordinateDensity

noncomputable section

variable {r : ℕ} {V W : Type*} [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

def mapRelations {S : TestSystem r} (f : V ↪ W) (Q : TestSystem.Relations S V) :
    TestSystem.Relations S W := fun I => (Q I).image (fun t i => f (t i))

@[simp] theorem tupleMap_mem_domain {S : TestSystem r}
    (f : V ↪ W) (Q : TestSystem.Relations S V) (x : Fin r ↪ V) :
    tupleMap f x ∈ TestSystem.domain S (mapRelations f Q) ↔
      x ∈ TestSystem.domain S Q := by
  simp only [TestSystem.mem_domain, mapRelations, Finset.mem_image]
  constructor
  · intro h I
    obtain ⟨u, hu, heq⟩ := h I
    have hx : u = fun i : I.val => x i.val := by
      funext i
      exact f.injective (congrFun heq i)
    simpa only [hx] using hu
  · intro h I
    exact ⟨fun i => x i.val, h I, rfl⟩

theorem map_domain_subset {S : TestSystem r}
    (f : V ↪ W) (Q : TestSystem.Relations S V) :
    (TestSystem.domain S Q).map (tupleMap f) ⊆
      TestSystem.domain S (mapRelations f Q) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact (tupleMap_mem_domain f Q y).mpr hy

@[simp] theorem tupleMap_mem_edgeDomain {S : TestSystem r}
    (H : UHypergraph r W) (f : V ↪ W) (Q : TestSystem.Relations S V)
    (x : Fin r ↪ V) :
    tupleMap f x ∈ TestSystem.edgeDomain H S (mapRelations f Q) ↔
      x ∈ TestSystem.edgeDomain (H.induced f) S Q := by
  simp only [TestSystem.mem_edgeDomain, tupleMap_mem_domain, mem_induced,
    tupleImage_tupleMap, tupleImage_card, true_and]

def outsideTuples (f : V ↪ W) : Finset (Fin r ↪ W) :=
  Finset.univ.filter (fun x => ¬ ∀ i, x i ∈ Set.range f)

omit [DecidableEq V] in
/-- The injection into arbitrary functions gives an upper bound uniform in
the test family, including tests which leave positions uncovered. -/
theorem outsideTuples_card_le (f : V ↪ W) :
    (outsideTuples (r := r) f).card ≤ Fintype.card W ^ r - Fintype.card V ^ r := by
  let post : (Fin r → V) ↪ (Fin r → W) :=
    ⟨fun x i => f (x i), fun x y h => funext (fun i => f.injective (congrFun h i))⟩
  let forget : (Fin r ↪ W) ↪ (Fin r → W) :=
    ⟨fun x => x, fun x y h => Function.Embedding.ext (fun i => congrFun h i)⟩
  let good : Finset (Fin r → W) := Finset.univ.map post
  have hsub : (outsideTuples (r := r) f).map forget ⊆ Finset.univ \ good := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hgood
    obtain ⟨z, _, hzy⟩ := Finset.mem_map.mp hgood
    apply (Finset.mem_filter.mp hy).2
    intro i
    exact ⟨z i, congrFun hzy i⟩
  have hcard := Finset.card_le_card hsub
  simpa only [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ good),
    Finset.card_univ, good, Fintype.card_fun, Fintype.card_fin] using hcard

omit [DecidableEq V] in
theorem outsideTuples_card_le_real (f : V ↪ W) :
    ((outsideTuples (r := r) f).card : ℝ) ≤
      (Fintype.card W : ℝ) ^ r - (Fintype.card V : ℝ) ^ r := by
  have hle : Fintype.card V ^ r ≤ Fintype.card W ^ r :=
    Nat.pow_le_pow_left (Fintype.card_le_of_injective f f.injective) r
  have hc := outsideTuples_card_le (r := r) f
  have hcast : ((outsideTuples (r := r) f).card : ℝ) ≤
      (Fintype.card W ^ r - Fintype.card V ^ r : ℕ) := by exact_mod_cast hc
  simpa only [Nat.cast_sub hle, Nat.cast_pow] using hcast

theorem edgeDomain_subset_map_union_outside {S : TestSystem r}
    (H : UHypergraph r W) (f : V ↪ W) (Q : TestSystem.Relations S V) :
    TestSystem.edgeDomain H S (mapRelations f Q) ⊆
      (TestSystem.edgeDomain (H.induced f) S Q).map (tupleMap f) ∪
        outsideTuples (r := r) f := by
  intro x hx
  by_cases hrange : ∀ i, x i ∈ Set.range f
  · obtain ⟨y, rfl⟩ := exists_tupleMap_eq f x hrange
    exact Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨y, (tupleMap_mem_edgeDomain H f Q y).mp hx, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrange⟩)

/-- Native general density survives arbitrary injective restriction with the
explicit vertex-deletion loss. No position-covering assumption is used. -/
theorem dense_induced {S : TestSystem r} {H : UHypergraph r W}
    {d η η' : ℝ} (hH : Dense S d η H) (hd : 0 ≤ d) (f : V ↪ W)
    (herror : η * (Fintype.card W : ℝ) ^ r +
      ((Fintype.card W : ℝ) ^ r - (Fintype.card V : ℝ) ^ r) ≤
        η' * (Fintype.card V : ℝ) ^ r) : Dense S d η' (H.induced f) := by
  intro Q
  have hdense := hH (mapRelations f Q)
  have hdomain : ((TestSystem.domain S Q).card : ℝ) ≤
      (TestSystem.domain S (mapRelations f Q)).card := by
    exact_mod_cast (show (TestSystem.domain S Q).card ≤
      (TestSystem.domain S (mapRelations f Q)).card by
        simpa only [Finset.card_map] using Finset.card_le_card (map_domain_subset f Q))
  have hedges : ((TestSystem.edgeDomain H S (mapRelations f Q)).card : ℝ) ≤
      (TestSystem.edgeDomain (H.induced f) S Q).card + (outsideTuples (r := r) f).card := by
    have hc := (Finset.card_le_card (edgeDomain_subset_map_union_outside H f Q)).trans
      (Finset.card_union_le _ _)
    simp only [Finset.card_map] at hc
    exact_mod_cast hc
  have hout := outsideTuples_card_le_real (r := r) f
  have hmul := mul_le_mul_of_nonneg_left hdomain hd
  linarith

/-- The original manuscript density definition has the same restriction rule. -/
theorem sDense_induced {S : TestFamily r} {H : UHypergraph r W}
    {d η η' : ℝ} (hH : SDense S d η H) (hd : 0 ≤ d) (f : V ↪ W)
    (herror : η * (Fintype.card W : ℝ) ^ r +
      ((Fintype.card W : ℝ) ^ r - (Fintype.card V : ℝ) ^ r) ≤
        η' * (Fintype.card V : ℝ) ^ r) : SDense S d η' (H.induced f) := by
  apply (SurveyDensityBridge.sDense_iff_dense _ _ _ _).mpr
  exact dense_induced ((SurveyDensityBridge.sDense_iff_dense _ _ _ _).mp hH) hd f herror

/-- The exact power difference has the manuscript's familiar linear bound in
the number of deleted vertices. The statement also covers rank zero. -/
theorem power_gap_le {M N : ℝ} (hM : 0 ≤ M) (hMN : M ≤ N) (r : ℕ) :
    N ^ r - M ^ r ≤ r * (N - M) * N ^ (r - 1) := by
  have h := (le_abs_self (N ^ r - M ^ r)).trans
    (abs_pow_sub_pow_le (a := N) (b := M) (n := r))
  simpa only [abs_of_nonneg (hM.trans hMN), abs_of_nonneg hM,
    abs_of_nonneg (sub_nonneg.mpr hMN), max_eq_left hMN, mul_comm (N - M) (r : ℝ)]
    using h

theorem dense_induced_of_vertex_loss {S : TestSystem r} {H : UHypergraph r W}
    {d η η' : ℝ} (hH : Dense S d η H) (hd : 0 ≤ d) (f : V ↪ W)
    (herror : η * (Fintype.card W : ℝ) ^ r +
      r * (Fintype.card W - Fintype.card V : ℝ) * (Fintype.card W : ℝ) ^ (r - 1) ≤
        η' * (Fintype.card V : ℝ) ^ r) : Dense S d η' (H.induced f) := by
  apply dense_induced hH hd f
  apply le_trans _ herror
  apply add_le_add le_rfl
  exact power_gap_le (Nat.cast_nonneg _) (by
    exact_mod_cast Fintype.card_le_of_injective f f.injective) r

/-- If every position is tested, accepted extended tuples cannot leave the
retained vertices, so no deletion term is needed. -/
theorem domain_map_of_cover {S : TestSystem r}
    (hcover : ∀ i : Fin r, ∃ I ∈ S, i ∈ I)
    (f : V ↪ W) (Q : TestSystem.Relations S V) :
    TestSystem.domain S (mapRelations f Q) =
      (TestSystem.domain S Q).map (tupleMap f) := by
  apply Finset.Subset.antisymm _ (map_domain_subset f Q)
  intro x hx
  have hrange : ∀ i, x i ∈ Set.range f := by
    intro i
    obtain ⟨I, hI, hi⟩ := hcover i
    have htest := TestSystem.mem_domain.mp hx ⟨I, hI⟩
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp htest
    exact ⟨u ⟨i, hi⟩, congrFun heq ⟨i, hi⟩⟩
  obtain ⟨y, rfl⟩ := exists_tupleMap_eq f x hrange
  exact Finset.mem_map.mpr ⟨y, (tupleMap_mem_domain f Q y).mp hx, rfl⟩

theorem edgeDomain_map_of_cover {S : TestSystem r}
    (hcover : ∀ i : Fin r, ∃ I ∈ S, i ∈ I)
    (H : UHypergraph r W) (f : V ↪ W) (Q : TestSystem.Relations S V) :
    TestSystem.edgeDomain H S (mapRelations f Q) =
      (TestSystem.edgeDomain (H.induced f) S Q).map (tupleMap f) := by
  ext x
  constructor
  · intro hx
    have hdom := (TestSystem.mem_edgeDomain.mp hx).1
    rw [domain_map_of_cover hcover] at hdom
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hdom
    exact Finset.mem_map.mpr ⟨y, (tupleMap_mem_edgeDomain H f Q y).mp hx, rfl⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact (tupleMap_mem_edgeDomain H f Q y).mpr hy

theorem dense_induced_of_cover {S : TestSystem r} {H : UHypergraph r W}
    (hcover : ∀ i : Fin r, ∃ I ∈ S, i ∈ I)
    {d η η' : ℝ} (hH : Dense S d η H) (f : V ↪ W)
    (herror : η * (Fintype.card W : ℝ) ^ r ≤ η' * (Fintype.card V : ℝ) ^ r) :
    Dense S d η' (H.induced f) := by
  intro Q
  have h := hH (mapRelations f Q)
  rw [domain_map_of_cover hcover, edgeDomain_map_of_cover hcover] at h
  simp only [Finset.card_map] at h
  exact (sub_le_sub_left herror _).trans h

end

end GeneralUniformTuran.DensityRestriction
