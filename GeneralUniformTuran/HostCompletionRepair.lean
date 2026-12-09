module

public import UniformTuran.Probability.Collisions
public import GeneralUniformTuran.Foundations.Density

/-!
# Numerical completion and global cleanup for the regular host

This file proves the probability estimates used after a regular partition has
been constructed. It does not assume a host embedding theorem as an input.
The geometric premises (the sizes of input cylinders and address cells) remain
explicit: the native density hypothesis must still be connected to them.

The two changes of sampling measure are kept separate. Near-equal cell sizes
turn a vertex-weighted density estimate into a uniform address estimate, and
turn an exceptional vertex mass into an exceptional address probability. The
last lemmas remove every prescribed bad event before choosing a successful
witness; they impose no independence on that witness.
-/

@[expose] public section

namespace GeneralUniformTuran.HostCompletionRepair

open UniformTuran.Probability
open scoped BigOperators Classical

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Removing the noncrossing part of a cylinder loses at most two of the
`d / 16` error budgets. All quantities are unnormalized vertex counts. -/
theorem crossing_count_lower {d x raw crossing error edges : ℝ}
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2)
    (hxsmall : x ≤ d / 32) (hcross : 0 ≤ crossing) (hsub : crossing ≤ raw)
    (hratio : (1 - x) * raw ≤ crossing)
    (herror : error ≤ (d / 16) * crossing)
    (hhost : d * crossing - (1 - d) * (raw - crossing) - error ≤ edges) :
    (7 * d / 8) * crossing ≤ edges := by
  have hraw : 0 ≤ raw := hcross.trans hsub
  have hrawTwo : raw ≤ 2 * crossing := by
    nlinarith [mul_le_mul_of_nonneg_right hxhalf hraw]
  have hloss : raw - crossing ≤ 2 * x * crossing := by
    nlinarith [mul_le_mul_of_nonneg_left hrawTwo hx]
  have hbudget : 2 * x * crossing ≤ (d / 16) * crossing := by
    nlinarith [mul_le_mul_of_nonneg_right hxsmall hcross]
  have hdiscount : (1 - d) * (raw - crossing) ≤ raw - crossing := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hsub)]
  nlinarith

/-- The density inequality on the raw test cylinder implies the required
count on any sufficiently large crossing subcylinder. The loss in host edges
is proved from the actual finite sets. -/
theorem dense_crossing_count_lower {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {S : TestSystem r} {H : UniformTuran.UHypergraph r V} {d η x : ℝ}
    (hH : Dense S d η H) (Q : TestSystem.Relations S V)
    (crossing : Finset (Fin r ↪ V)) (hsub : crossing ⊆ TestSystem.domain S Q)
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) (hxsmall : x ≤ d / 32)
    (hratio : (1 - x) * (TestSystem.domain S Q).card ≤ crossing.card)
    (herror : η * (Fintype.card V : ℝ) ^ r ≤ (d / 16) * crossing.card) :
    (7 * d / 8) * crossing.card ≤
      ((crossing.filter fun t => UniformTuran.tupleImage t ∈ H.edges).card : ℝ) := by
  have hcover : TestSystem.edgeDomain H S Q ⊆
      (crossing.filter fun t => UniformTuran.tupleImage t ∈ H.edges) ∪
        (TestSystem.domain S Q \ crossing) := by
    intro t ht
    obtain ⟨htRaw, htEdge⟩ := TestSystem.mem_edgeDomain.mp ht
    by_cases htCross : t ∈ crossing
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htCross, htEdge⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨htRaw, htCross⟩)
  have hcount : ((TestSystem.edgeDomain H S Q).card : ℝ) ≤
      (crossing.filter fun t => UniformTuran.tupleImage t ∈ H.edges).card +
        (TestSystem.domain S Q \ crossing).card := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hdiff : ((TestSystem.domain S Q \ crossing).card : ℝ) + crossing.card =
      (TestSystem.domain S Q).card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  apply crossing_count_lower hd hx hxhalf hxsmall (Nat.cast_nonneg _)
    (by exact_mod_cast Finset.card_le_card hsub) hratio herror
  have hdense := hH Q
  nlinarith

/-- A nearly constant weighting cannot hide a small unweighted mean.
The law may be arbitrary; uniform address sampling is a specialization. -/
theorem mean_lower_of_weighted_mean (μ : FinLaw Ω) (w f : Ω → ℝ)
    {b ε a : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (ha : 0 ≤ a)
    (hf : ∀ ω, 0 ≤ f ω)
    (hlo : ∀ ω, (1 - ε) * b ≤ w ω)
    (hhi : ∀ ω, w ω ≤ (1 + ε) * b)
    (hweighted : a * μ.expect w ≤ μ.expect (fun ω => w ω * f ω)) :
    (1 - ε) * a / (1 + ε) ≤ μ.expect f := by
  have hcompare : ((1 - ε) * a) * b ≤ ((1 + ε) * μ.expect f) * b := by
    calc
      _ = a * ((1 - ε) * b) := by ring
      _ ≤ a * μ.expect w :=
        mul_le_mul_of_nonneg_left (μ.const_le_expect hlo) ha
      _ ≤ μ.expect (fun ω => w ω * f ω) := hweighted
      _ ≤ μ.expect (fun ω => ((1 + ε) * b) * f ω) :=
        μ.expect_mono (fun ω => mul_le_mul_of_nonneg_right (hhi ω) (hf ω))
      _ = _ := by rw [μ.expect_const_mul]; ring
  have hden : 0 < 1 + ε := by linarith
  apply (div_le_iff₀ hden).mpr
  simpa only [mul_comm (μ.expect f)] using
    (mul_le_mul_iff_of_pos_right hb).mp hcompare

/-- The address-counting formulation uses ordinary sums of cell sizes. -/
theorem uniform_mean_lower_of_weighted_sum [Nonempty Ω] (w f : Ω → ℝ)
    {b ε a : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (ha : 0 ≤ a)
    (hf : ∀ ω, 0 ≤ f ω)
    (hlo : ∀ ω, (1 - ε) * b ≤ w ω)
    (hhi : ∀ ω, w ω ≤ (1 + ε) * b)
    (hweighted : a * (∑ ω, w ω) ≤ ∑ ω, w ω * f ω) :
    (1 - ε) * a / (1 + ε) ≤ (FinLaw.uniform Ω).expect f := by
  apply mean_lower_of_weighted_mean (FinLaw.uniform Ω) w f hb hε ha hf hlo hhi
  simp only [FinLaw.expect_uniform]
  simpa only [mul_left_comm a] using
    mul_le_mul_of_nonneg_left hweighted (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card Ω)))

/-- The numerical margin in the host argument: a weighted mean of `7d/8`
gives an unweighted mean of `3d/4` at counting error at most `1/100`. -/
theorem host_uniform_mean_lower [Nonempty Ω] (w f : Ω → ℝ)
    {b ε d : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hd : 0 ≤ d) (hf : ∀ ω, 0 ≤ f ω)
    (hlo : ∀ ω, (1 - ε) * b ≤ w ω)
    (hhi : ∀ ω, w ω ≤ (1 + ε) * b)
    (hweighted : (7 * d / 8) * (∑ ω, w ω) ≤ ∑ ω, w ω * f ω) :
    3 * d / 4 ≤ (FinLaw.uniform Ω).expect f := by
  have hmean := uniform_mean_lower_of_weighted_sum w f hb hε
    (by positivity : 0 ≤ 7 * d / 8) hf hlo hhi hweighted
  have hden : 0 < 1 + ε := by linarith
  apply le_trans _ hmean
  apply (le_div_iff₀ hden).mpr
  nlinarith [mul_le_mul_of_nonneg_right hεsmall hd]

/-- A bounded random variable with large mean exceeds a given threshold with
at least the excess mean. This version does not divide by the tail margin. -/
theorem excess_mean_le_superlevel_probability (μ : FinLaw Ω) (f : Ω → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hf : ∀ ω, f ω ≤ 1) :
    μ.expect f - a ≤ μ.prob (fun ω => a ≤ f ω) := by
  classical
  have h : μ.expect f ≤ μ.expect (fun ω => a + if a ≤ f ω then 1 else 0) := by
    apply μ.expect_mono
    intro ω
    by_cases hω : a ≤ f ω
    · simp only [hω, ite_true]
      linarith [hf ω]
    · simp only [hω, ite_false, add_zero]
      exact le_of_lt (lt_of_not_ge hω)
  rw [μ.expect_add, μ.expect_const] at h
  rw [μ.prob_eq_expect]
  linarith

/-- The actual probability of a good uniformly sampled address is at least
`d/4`. All weighted-density and cell-size premises are quantitative. -/
theorem good_address_probability [Nonempty Ω] (w f : Ω → ℝ)
    {b ε d : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hd : 0 ≤ d) (hf : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1)
    (hlo : ∀ ω, (1 - ε) * b ≤ w ω)
    (hhi : ∀ ω, w ω ≤ (1 + ε) * b)
    (hweighted : (7 * d / 8) * (∑ ω, w ω) ≤ ∑ ω, w ω * f ω) :
    d / 4 ≤ (FinLaw.uniform Ω).prob (fun ω => d / 2 ≤ f ω) := by
  have hmean := host_uniform_mean_lower w f hb hε hεsmall hd
    (fun ω => (hf ω).1) hlo hhi hweighted
  have htail := excess_mean_le_superlevel_probability (FinLaw.uniform Ω) f
    (by positivity : 0 ≤ d / 2) (fun ω => (hf ω).2)
  linarith

section ActualCells

variable {X : Type*} [DecidableEq X]

/-- The genuine relative density of an event inside a finite cell. -/
def cellDensity (event : X → Prop) (cell : Finset X) : ℝ :=
  (cell.filter event).card / (cell.card : ℝ)

omit [DecidableEq X] in
theorem cellDensity_mem_Icc (event : X → Prop) (cell : Finset X) :
    cellDensity event cell ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · unfold cellDensity
    positivity
  · unfold cellDensity
    apply div_le_one_of_le₀
    · exact_mod_cast Finset.card_filter_le cell event
    · positivity

omit [DecidableEq X] in
/-- Multiplying by cell size gives its actual marked count, even for an
empty cell. -/
theorem card_mul_cellDensity (event : X → Prop) (cell : Finset X) :
    (cell.card : ℝ) * cellDensity event cell = (cell.filter event).card := by
  by_cases hzero : cell.card = 0
  · have heq : cell = ∅ := Finset.card_eq_zero.mp hzero
    simp [cellDensity, heq]
  · unfold cellDensity
    have hzero' : (cell.card : ℝ) ≠ 0 := by exact_mod_cast hzero
    field_simp

/-- An actual disjoint partition has the expected exact cardinality. -/
theorem partition_card (cells : Ω → Finset X) (whole : Finset X)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (cells i) (cells j))
    (hcover : Finset.univ.biUnion cells = whole) :
    (∑ i, (cells i).card) = whole.card := by
  rw [← hcover, Finset.card_biUnion]
  intro i _ j _ hij
  exact hdisjoint i j hij

/-- Filtering a disjoint partition by a host-edge event preserves both
disjointness and the exact count. -/
theorem partition_filter_card (cells : Ω → Finset X) (whole : Finset X)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (cells i) (cells j))
    (hcover : Finset.univ.biUnion cells = whole) (event : X → Prop) :
    (∑ i, ((cells i).filter event).card) = (whole.filter event).card := by
  apply partition_card (fun i => (cells i).filter event) (whole.filter event)
  · intro i j hij
    exact (hdisjoint i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    rw [← hcover]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, he⟩
      exact ⟨⟨i, hi⟩, he⟩
    · rintro ⟨⟨i, hi⟩, he⟩
      exact ⟨i, hi, he⟩

/-- A real partition of the input cylinder supplies the weighted-average
premise; it is not an additional assumed probability estimate. -/
theorem good_cell_probability_of_partition [Nonempty Ω]
    (cells : Ω → Finset X) (whole : Finset X) (event : X → Prop)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (cells i) (cells j))
    (hcover : Finset.univ.biUnion cells = whole)
    {b ε d : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100) (hd : 0 ≤ d)
    (hlo : ∀ i, (1 - ε) * b ≤ (cells i).card)
    (hhi : ∀ i, ((cells i).card : ℝ) ≤ (1 + ε) * b)
    (hcount : (7 * d / 8) * whole.card ≤ ((whole.filter event).card : ℝ)) :
    d / 4 ≤ (FinLaw.uniform Ω).prob (fun i => d / 2 ≤ cellDensity event (cells i)) := by
  apply good_address_probability (fun i => (cells i).card)
    (fun i => cellDensity event (cells i)) hb hε hεsmall hd
    (fun i => cellDensity_mem_Icc event (cells i)) hlo hhi
  simp_rw [card_mul_cellDensity]
  have hwhole : (∑ i, ((cells i).card : ℝ)) = whole.card := by
    exact_mod_cast partition_card cells whole hdisjoint hcover
  have hedge : (∑ i, (((cells i).filter event).card : ℝ)) = (whole.filter event).card := by
    exact_mod_cast partition_filter_card cells whole hdisjoint hcover event
  rw [hwhole, hedge]
  exact hcount

end ActualCells

/-- Native all-tests density gives the good-completion probability once the
geometric address cells are shown to partition the crossing input cylinder.
Arbitrary test systems, including uncovered positions, are allowed. -/
theorem good_completion_probability_of_dense_partition
    {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Nonempty Ω]
    {S : TestSystem r} {H : UniformTuran.UHypergraph r V} {d η x b ε : ℝ}
    (hH : Dense S d η H) (Q : TestSystem.Relations S V)
    (crossing : Finset (Fin r ↪ V)) (cells : Ω → Finset (Fin r ↪ V))
    (hsub : crossing ⊆ TestSystem.domain S Q)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (cells i) (cells j))
    (hcover : Finset.univ.biUnion cells = crossing)
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) (hxsmall : x ≤ d / 32)
    (hratio : (1 - x) * (TestSystem.domain S Q).card ≤ crossing.card)
    (herror : η * (Fintype.card V : ℝ) ^ r ≤ (d / 16) * crossing.card)
    (hb : 0 < b) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hlo : ∀ i, (1 - ε) * b ≤ (cells i).card)
    (hhi : ∀ i, ((cells i).card : ℝ) ≤ (1 + ε) * b) :
    d / 4 ≤ (FinLaw.uniform Ω).prob (fun i =>
      d / 2 ≤ cellDensity (fun t => UniformTuran.tupleImage t ∈ H.edges) (cells i)) := by
  apply good_cell_probability_of_partition cells crossing
    (fun t => UniformTuran.tupleImage t ∈ H.edges) hdisjoint hcover
    hb hε hεsmall hd hlo hhi
  convert dense_crossing_count_lower hH Q crossing hsub hd hx hxhalf hxsmall hratio herror using 1
  exact congrArg (fun A : Finset (Fin r ↪ V) => (A.card : ℝ))
    (Finset.ext fun t => by simp only [Finset.mem_filter])

/-- A small weighted exceptional mass remains small after uniform address
sampling. The bound `2σ` includes the possible counting error. -/
theorem exceptional_probability_le_twice (μ : FinLaw Ω) (w : Ω → ℝ)
    (bad : Ω → Prop) {b ε σ : ℝ}
    (hb : 0 < b) (hεsmall : ε ≤ 1 / 100) (hσ : 0 ≤ σ)
    (hlo : ∀ ω, (1 - ε) * b ≤ w ω)
    (hhi : ∀ ω, w ω ≤ (1 + ε) * b)
    (hbad : μ.expect (fun ω => if bad ω then w ω else 0) ≤ σ * μ.expect w) :
    μ.prob bad ≤ 2 * σ := by
  classical
  have hcompare : ((1 - ε) * μ.prob bad) * b ≤ ((1 + ε) * σ) * b := by
    calc
      _ = μ.expect (fun ω => ((1 - ε) * b) * if bad ω then 1 else 0) := by
        rw [μ.expect_const_mul, ← μ.prob_eq_expect]
        ring
      _ ≤ μ.expect (fun ω => if bad ω then w ω else 0) := by
        apply μ.expect_mono
        intro ω
        by_cases hω : bad ω <;> simp [hω, hlo ω]
      _ ≤ σ * μ.expect w := hbad
      _ ≤ σ * ((1 + ε) * b) :=
        mul_le_mul_of_nonneg_left (μ.expect_le_const hhi) hσ
      _ = _ := by ring
  have hrel := (mul_le_mul_iff_of_pos_right hb).mp hcompare
  have hratio : 1 + ε ≤ 2 * (1 - ε) := by linarith
  have hpositive : 0 < 1 - ε := by linarith
  apply (mul_le_mul_iff_of_pos_left hpositive).mp
  calc
    (1 - ε) * μ.prob bad ≤ (1 + ε) * σ := hrel
    _ ≤ (2 * (1 - ε)) * σ := mul_le_mul_of_nonneg_right hratio hσ
    _ = (1 - ε) * (2 * σ) := by ring

/-- The preceding exceptional-address estimate, directly from sums of vertex
cell sizes, as supplied by a regular partition. -/
theorem uniform_exceptional_probability_le_twice [Nonempty Ω] (w : Ω → ℝ)
    (bad : Ω → Prop) {b ε σ : ℝ}
    (hb : 0 < b) (hεsmall : ε ≤ 1 / 100) (hσ : 0 ≤ σ)
    (hlo : ∀ ω, (1 - ε) * b ≤ w ω)
    (hhi : ∀ ω, w ω ≤ (1 + ε) * b)
    (hbad : (∑ ω, if bad ω then w ω else 0) ≤ σ * ∑ ω, w ω) :
    (FinLaw.uniform Ω).prob bad ≤ 2 * σ := by
  apply exceptional_probability_le_twice (FinLaw.uniform Ω) w bad hb hεsmall hσ hlo hhi
  simp only [FinLaw.expect_uniform]
  simpa only [mul_left_comm σ] using
    mul_le_mul_of_nonneg_left hbad (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card Ω)))

/-- Accepting every collision preserves a conditional completion bound. The
premise is written without division, so it also covers a zero-mass condition. -/
theorem collision_acceptance_lower (μ : FinLaw Ω) (collision good : Ω → Prop)
    {ρ : ℝ} (hρ : ρ ≤ 1)
    (hcompletion : ρ * μ.prob (fun ω => ¬collision ω) ≤
      μ.prob (fun ω => ¬collision ω ∧ good ω)) :
    ρ ≤ μ.prob (fun ω => collision ω ∨ good ω) := by
  classical
  have hcomplement : μ.prob collision + μ.prob (fun ω => ¬collision ω) = 1 := by
    rw [μ.prob_eq_expect, μ.prob_eq_expect, ← μ.expect_add]
    convert μ.expect_one using 1
    apply μ.expect_congr
    intro ω
    by_cases hω : collision ω <;> simp [hω]
  have hsplit : μ.prob (fun ω => collision ω ∨ good ω) =
      μ.prob collision + μ.prob (fun ω => ¬collision ω ∧ good ω) := by
    rw [μ.prob_eq_expect, μ.prob_eq_expect, μ.prob_eq_expect, ← μ.expect_add]
    apply μ.expect_congr
    intro ω
    by_cases hc : collision ω <;> by_cases hg : good ω <;> simp [hc, hg]
  rw [hsplit]
  nlinarith [mul_nonneg (sub_nonneg.mpr hρ) (μ.prob_nonneg collision)]

/-- A probability lower bound survives exclusion of an arbitrary finite
family of events. No independence between success and the bad events is used. -/
theorem success_avoiding_probability_lower {J : Type*} [Fintype J]
    (μ : FinLaw Ω) (success : Ω → Prop) (bad : J → Ω → Prop) :
    μ.prob success - ∑ j, μ.prob (bad j) ≤
      μ.prob (fun ω => success ω ∧ ∀ j, ¬bad j ω) := by
  classical
  have hsplit : μ.prob success ≤
      μ.prob (fun ω => success ω ∧ ∀ j, ¬bad j ω) +
        μ.prob (fun ω => ∃ j, bad j ω) := by
    rw [μ.prob_eq_expect, μ.prob_eq_expect, μ.prob_eq_expect, ← μ.expect_add]
    apply μ.expect_mono
    intro ω
    by_cases hs : success ω
    · by_cases hb : ∀ j, ¬bad j ω
      · simp [hs, hb]
      · have he : ∃ j, bad j ω := by simpa using hb
        simp [hs, hb, he]
    · simp only [hs, ite_false, false_and, zero_add]
      split_ifs <;> norm_num
  linarith [μ.prob_exists_le_sum bad]

/-- A positive-probability event contains a point in the actual support. -/
theorem exists_supported_of_probability_pos (μ : FinLaw Ω) (event : Ω → Prop)
    (hpositive : 0 < μ.prob event) :
    ∃ ω, 0 < μ.weight ω ∧ event ω := by
  classical
  rw [μ.prob_eq_expect, FinLaw.expect] at hpositive
  obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun ω _ => mul_nonneg (μ.weight_nonneg ω)
      (by split_ifs <;> norm_num))).mp hpositive
  have he : event ω := by
    by_contra hn
    simp [hn] at hω
  exact ⟨ω, by simpa [he] using hω, he⟩

/-- Global cleanup produces a successful supported realization as soon as
the full bad-event budget is strictly below the success probability. -/
theorem exists_supported_success_avoiding {J : Type*} [Fintype J]
    (μ : FinLaw Ω) (success : Ω → Prop) (bad : J → Ω → Prop)
    {α : ℝ} (hsuccess : α ≤ μ.prob success)
    (hbad : (∑ j, μ.prob (bad j)) < α) :
    ∃ ω, 0 < μ.weight ω ∧ success ω ∧ ∀ j, ¬bad j ω := by
  have hpositive : 0 < μ.prob (fun ω => success ω ∧ ∀ j, ¬bad j ω) := by
    linarith [success_avoiding_probability_lower μ success bad]
  obtain ⟨ω, hw, hs, hb⟩ := exists_supported_of_probability_pos μ _ hpositive
  exact ⟨ω, hw, hs, hb⟩

/-- The successful witness may depend on the entire outcome. This is the
form needed when the selector first finds a colored copy in the product. -/
theorem exists_supported_adaptive_witness {J W : Type*} [Fintype J]
    (μ : FinLaw Ω) (works : Ω → W → Prop) (bad : J → Ω → Prop)
    {α : ℝ} (hsuccess : α ≤ μ.prob (fun ω => ∃ witness, works ω witness))
    (hbad : (∑ j, μ.prob (bad j)) < α) :
    ∃ ω witness, 0 < μ.weight ω ∧ works ω witness ∧ ∀ j, ¬bad j ω := by
  obtain ⟨ω, hw, ⟨witness, hworks⟩, hb⟩ :=
    exists_supported_success_avoiding μ (fun ω => ∃ witness, works ω witness)
      bad hsuccess hbad
  exact ⟨ω, witness, hw, hworks, hb⟩

/-- Global cleanup in the actual product with independently uniform cluster
labels. The collision term uses the harmless bound `N² / t` already proved
for the finite sampling law. The witness is still allowed to be adaptive. -/
theorem exists_collision_free_adaptive_witness
    {I C J W : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] [DecidableEq C] [Nonempty C] [Fintype J]
    (μ : FinLaw Ω) (works : (I → C) → Ω → W → Prop)
    (bad : J → (I → C) → Ω → Prop) {α β : ℝ}
    (hsuccess : α ≤ ((FinLaw.pi fun _ : I => FinLaw.uniform C).prod μ).prob
      (fun z => ∃ witness, works z.1 z.2 witness))
    (hbad : ∀ j, ((FinLaw.pi fun _ : I => FinLaw.uniform C).prod μ).prob
      (fun z => bad j z.1 z.2) ≤ β)
    (hbudget : (Fintype.card I : ℝ) ^ 2 / Fintype.card C +
      (Fintype.card J : ℝ) * β < α) :
    ∃ clusters ω witness, 0 < μ.weight ω ∧ Function.Injective clusters ∧
      works clusters ω witness ∧ ∀ j, ¬bad j clusters ω := by
  let ν := (FinLaw.pi fun _ : I => FinLaw.uniform C).prod μ
  let bad' : Option J → ((I → C) × Ω) → Prop := fun j z =>
    match j with
    | none => ¬Function.Injective z.1
    | some i => bad i z.1 z.2
  have hcollision : ν.prob (fun z => ¬Function.Injective z.1) ≤
      (Fintype.card I : ℝ) ^ 2 / Fintype.card C := by
    have heq : ν.prob (fun z => ¬Function.Injective z.1) =
        (FinLaw.pi fun _ : I => FinLaw.uniform C).prob
          (fun clusters => ¬Function.Injective clusters) := by
      simp only [ν, FinLaw.prob, FinLaw.expect_prod]
      apply FinLaw.expect_congr
      intro clusters
      by_cases hc : Function.Injective clusters <;> simp [hc]
    rw [heq]
    exact FinLaw.prob_uniform_pi_not_injective
  have hsum : (∑ j, ν.prob (bad' j)) < α := by
    calc
      _ = ν.prob (fun z => ¬Function.Injective z.1) +
          ∑ j : J, ν.prob (fun z => bad j z.1 z.2) := by
        rw [Fintype.sum_option]
      _ ≤ (Fintype.card I : ℝ) ^ 2 / Fintype.card C + ∑ _j : J, β :=
        add_le_add hcollision (Finset.sum_le_sum fun j _ => hbad j)
      _ = (Fintype.card I : ℝ) ^ 2 / Fintype.card C + (Fintype.card J : ℝ) * β := by
        simp
      _ < α := hbudget
  obtain ⟨⟨clusters, ω⟩, witness, hweight, hworks, hclean⟩ :=
    exists_supported_adaptive_witness ν (fun z => works z.1 z.2) bad' hsuccess hsum
  have hμ : 0 < μ.weight ω := by
    change 0 < (FinLaw.pi fun _ : I => FinLaw.uniform C).weight clusters * μ.weight ω
      at hweight
    exact pos_of_mul_pos_right hweight
      (FinLaw.weight_nonneg (FinLaw.pi fun _ : I => FinLaw.uniform C) clusters)
  exact ⟨clusters, ω, witness, hμ, not_not.mp (hclean none), hworks,
    fun j => hclean (some j)⟩

end

end GeneralUniformTuran.HostCompletionRepair
