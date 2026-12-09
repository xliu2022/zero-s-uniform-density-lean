/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.RandomLowerBoundModel
public import GeneralUniformTuran.Palettes.ConditionalCapacity
public import GeneralUniformTuran.Adapters.CompleteLayer

/-!
# Actual palette lower bounds for complete layers

The independent-color host is concentrated simultaneously over all unordered
complete-layer tests. Its genuine colorability supplies freeness of the
canonical family. The already proved complete-layer adapter transfers its
admissibility to the manuscript's ordered test definition, including level one.

Thus every finite palette has lower density at least its attained Lagrangian
at level `q - 1`. This proves the finite-palette case of
`uli-lem:random-coloring`, and the `B = ∅` lower bound in the realization theorem.
It does not assert the conditional lower bound when tests prescribe `q`-faces.

Concentration and the union-bound size estimate reuse proved finite-law tools
from `uniform-turan-zero-density-lean`, commit
`8d5cee317e7b805956f8c64131c1c38ebb0ad344`.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette

open UniformTuran UniformTuran.Probability UniformTuran.UHypergraph
open scoped BigOperators

noncomputable section

variable {r q j : ℕ} {C V : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
variable [Fintype V] [LinearOrder V]

namespace RandomModel

/-- Concentration for the actual retained-edge count of an arbitrary palette. -/
theorem lower_tail (P : FacePalette r q C) (w : C → ℝ) (hw : IsProbabilityWeight w)
    (hqr : q ≤ r) (hn : 0 < Fintype.card V) (hq : q ≤ Fintype.card V)
    (tests : Finset (Finset V)) (htests : ∀ e ∈ tests, e.card = r)
    (eta : ℝ) (heta : 0 ≤ eta) :
    (coloringLaw (V := V) w hw).prob (fun color =>
      eta * (Fintype.card V : ℝ) ^ r ≤
        weightedValue P w * tests.card - retainedCount P tests color) ≤
      Real.exp (-eta ^ 2 * (Fintype.card V : ℝ) ^ q / 2) := by
  let N : ℝ := Fintype.card V
  let S : ℝ := ∑ s : Finset V, (paletteChangeBound V r q s) ^ 2
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hS : 0 < S := sum_paletteChangeBound_sq_pos hn hq
  have hSle : S ≤ N ^ q * (N ^ (r - q)) ^ 2 := sum_paletteChangeBound_sq_le
  have hNr : N ^ r = N ^ q * N ^ (r - q) := by
    rw [← pow_add, Nat.add_sub_of_le hqr]
  have hmean : (coloringLaw (V := V) w hw).expect (retainedCount P tests) =
      weightedValue P w * tests.card := expected_count P w hw tests htests
  have htail :
      (coloringLaw (V := V) w hw).prob (fun color =>
        eta * N ^ r ≤ (coloringLaw (V := V) w hw).expect (retainedCount P tests) -
          retainedCount P tests color) ≤ Real.exp (-(eta * N ^ r) ^ 2 / (2 * S)) := by
    exact FinLaw.prob_lower_tail_boundedDifferences
      (fun _ : Finset V => colorLaw w hw) (retainedCount P tests) (paletteChangeBound V r q)
      paletteChangeBound_nonneg (retainedCount_boundedDifferences P tests htests) hS
      (eta * N ^ r) (mul_nonneg heta (pow_nonneg hN.le _))
  rw [hmean] at htail
  apply htail.trans
  apply Real.exp_le_exp.mpr
  calc
    -(eta * N ^ r) ^ 2 / (2 * S) ≤
        -(eta * N ^ r) ^ 2 / (2 * (N ^ q * (N ^ (r - q)) ^ 2)) := by
      rw [neg_div, neg_div]
      apply neg_le_neg
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hSle (by norm_num))
    _ = -eta ^ 2 * N ^ q / 2 := by
      rw [hNr]
      field_simp

/-- A strict finite union bound yields one coloring working for every test. -/
theorem exists_uniformDense_of_tail {n : ℕ} (P : FacePalette r (j + 1) C)
    (w : C → ℝ) (hw : IsProbabilityWeight w) (hqr : j + 1 ≤ r)
    (hn : 0 < n) (hq : j + 1 ≤ n) (eta : ℝ) (heta : 0 ≤ eta)
    (hsmall : (2 : ℝ) ^ (n.choose j) * Real.exp (-eta ^ 2 * (n : ℝ) ^ (j + 1) / 2) < 1) :
    ∃ color : Finset (Fin n) → C,
      UniformDense j (weightedValue P w) eta (graph P color) := by
  let μ := coloringLaw (V := Fin n) w hw
  let bad : Finset (RSubset j n) → (Finset (Fin n) → C) → Prop :=
    fun A color => retainedCount P (cliqueSet r (fromPattern A)) color <
      weightedValue P w * (cliqueSet r (fromPattern A)).card - eta * (n : ℝ) ^ r
  have hprob (A : Finset (RSubset j n)) :
      μ.prob (bad A) ≤ Real.exp (-eta ^ 2 * (n : ℝ) ^ (j + 1) / 2) := by
    have ht : ∀ e ∈ cliqueSet r (fromPattern A), e.card = r :=
      fun e he => (mem_cliqueSet.mp he).1
    have htail := lower_tail P w hw hqr (by simpa using hn) (by simpa using hq)
      (cliqueSet r (fromPattern A)) ht eta heta
    apply (μ.prob_mono (fun color h => ?_)).trans
      (by simpa only [Fintype.card_fin] using htail)
    dsimp [bad] at h ⊢
    linarith
  have hsum : (∑ A : Finset (RSubset j n), μ.prob (bad A)) < 1 := by
    calc
      _ ≤ ∑ _A : Finset (RSubset j n),
          Real.exp (-eta ^ 2 * (n : ℝ) ^ (j + 1) / 2) :=
        Finset.sum_le_sum (fun A _ => hprob A)
      _ = (2 : ℝ) ^ (n.choose j) *
          Real.exp (-eta ^ 2 * (n : ℝ) ^ (j + 1) / 2) := by simp
      _ < 1 := hsmall
  obtain ⟨color, hcolor⟩ := μ.exists_forall_of_sum_prob_lt_one bad hsum
  refine ⟨color, ?_⟩
  intro G
  have hc := hcolor G.toPattern
  dsimp [bad] at hc
  rw [fromPattern_toPattern] at hc
  have hfilter : (cliqueSet r G).filter (fun e => e ∈ (graph P color).edges) =
      (graph P color).edges ∩ cliqueSet r G := by
    ext e
    simp [and_comm]
  rw [retainedCount, hfilter] at hc
  simpa only [Fintype.card_fin] using le_of_not_gt hc

/-- Arbitrarily large, genuinely colorable dense hosts exist for every
positive error. No probabilistic-existence statement remains as an input. -/
theorem exists_uniformDense (P : FacePalette r (j + 1) C) (w : C → ℝ)
    (hw : IsProbabilityWeight w) (hqr : j + 1 ≤ r) (eta : ℝ) (heta : 0 < eta) (n0 : ℕ) :
    ∃ n ≥ n0, ∃ color : Finset (Fin n) → C,
      UniformDense j (weightedValue P w) eta (graph P color) := by
  have he2 : 0 < eta ^ 2 := sq_pos_of_pos heta
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / eta ^ 2)
  let n := max (max n0 r) m
  have hnm : m ≤ n := le_max_right _ _
  have hnr : r ≤ n := (le_max_right n0 r).trans (le_max_left _ _)
  have hnn0 : n0 ≤ n := (le_max_left n0 r).trans (le_max_left _ _)
  have hsize : 2 / eta ^ 2 < (n : ℝ) := hm.trans_le (by exact_mod_cast hnm)
  have hlarge : 2 < eta ^ 2 * (n : ℝ) := by
    have h := (div_lt_iff₀ he2).mp hsize
    nlinarith
  have hnR : (0 : ℝ) < n :=
    lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 2 / eta ^ 2) hsize
  have hn : 0 < n := by exact_mod_cast hnR
  obtain ⟨color, hcolor⟩ := exists_uniformDense_of_tail P w hw hqr hn (hqr.trans hnr)
    eta heta.le (palette_union_bound_lt_one hn eta hlarge)
  exact ⟨n, hnn0, color, hcolor⟩

theorem weightedValue_uniformAdmissible (P : FacePalette r (j + 1) C)
    (w : C → ℝ) (hw : IsProbabilityWeight w) (hqr : j + 1 ≤ r) :
    UniformTuran.Admissible j (canonicalFamily P) (weightedValue P w) := by
  refine ⟨⟨weightedValue_nonneg P hw.1, weightedValue_le_one P hw⟩, ?_⟩
  intro eta heta n0
  obtain ⟨n, hn, color, hdense⟩ := exists_uniformDense P w hw hqr eta heta n0
  exact ⟨n, hn, graph P color, graph_familyFree P color, hdense⟩

end RandomModel

omit [DecidableEq C] in
/-- Every weighting's palette value is admissible in the manuscript's full
ordered-test definition at the complete layer one level below its faces. -/
theorem weightedValue_admissible_layer (P : FacePalette r (j + 1) C)
    (w : C → ℝ) (hw : IsProbabilityWeight w) (hj : 1 ≤ j) (hqr : j + 1 ≤ r) :
    GeneralUniformTuran.Admissible (TestSystem.layer r j) (canonicalFamily P)
      (weightedValue P w) := by
  classical
  exact (admissible_layer_iff_uniformAdmissible hj (by omega) _ _).mpr
    (RandomModel.weightedValue_uniformAdmissible P w hw hqr)

omit [DecidableEq C] in
theorem lagrangian_admissible_layer (P : FacePalette r (j + 1) C)
    (hj : 1 ≤ j) (hqr : j + 1 ≤ r) :
    GeneralUniformTuran.Admissible (TestSystem.layer r j) (canonicalFamily P) (lagrangian P) := by
  obtain ⟨w, hw, heq⟩ := exists_weightedValue_eq_lagrangian P
  rw [← heq]
  exact weightedValue_admissible_layer P w hw hj hqr

omit [DecidableEq C] in
theorem lagrangian_le_density_layer (P : FacePalette r (j + 1) C)
    (hj : 1 ≤ j) (hqr : j + 1 ≤ r) :
    lagrangian P ≤ density (TestSystem.layer r j) (canonicalFamily P) :=
  GeneralUniformTuran.admissible_le_density (lagrangian_admissible_layer P hj hqr)

omit [DecidableEq C] in
/-- The finite-palette lower bound in `uli-lem:random-coloring`. -/
theorem lagrangian_le_density_faceLayer (P : FacePalette r q C)
    (hq : 2 ≤ q) (hqr : q ≤ r) :
    lagrangian P ≤ density (TestSystem.layer r (q - 1)) (canonicalFamily P) := by
  cases q with
  | zero => omega
  | succ j => simpa using lagrangian_le_density_layer P (by omega) hqr

omit [DecidableEq C] in
/-- The same lower bound holds for every test system supported by that layer. -/
theorem lagrangian_le_density_of_layer_support (P : FacePalette r q C)
    (hq : 2 ≤ q) (hqr : q ≤ r) (S : TestSystem r)
    (hS : TestSystem.SupportedBy S (TestSystem.layer r (q - 1))) :
    lagrangian P ≤ density S (canonicalFamily P) :=
  (lagrangian_le_density_faceLayer P hq hqr).trans
    (density_le_of_support hS (canonicalFamily P) (canonicalFamily_hasEdges P))

omit [DecidableEq C] in
/-- Every test face of size less than `q` can be extended to a `(q-1)`-face,
so the unconditional palette lower bound applies to all such systems. -/
theorem lagrangian_le_density_of_face_card_lt (P : FacePalette r q C)
    (hq : 2 ≤ q) (hqr : q ≤ r) (S : TestSystem r)
    (hS : ∀ U ∈ S, U.card < q) :
    lagrangian P ≤ density S (canonicalFamily P) := by
  apply lagrangian_le_density_of_layer_support P hq hqr S
  intro U hU
  obtain ⟨W, hUW, _hW, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ U) (by have := hS U hU; omega : U.card ≤ q - 1)
    (by simpa using (show q - 1 ≤ r by omega))
  exact ⟨W, TestSystem.mem_layer.mpr hcard, hUW⟩

omit [DecidableEq C] in
theorem conditionalCapacity_empty_le_density_layer (P : FacePalette r q C)
    (hq : 2 ≤ q) (hqr : q ≤ r) :
    conditionalCapacity P ∅ ≤ density (TestSystem.layer r (q - 1)) (canonicalFamily P) := by
  rw [conditionalCapacity_empty]
  exact lagrangian_le_density_faceLayer P hq hqr

omit [DecidableEq C] in
theorem conditionalCapacity_empty_le_density_of_face_card_lt (P : FacePalette r q C)
    (hq : 2 ≤ q) (hqr : q ≤ r) (S : TestSystem r)
    (hS : ∀ U ∈ S, U.card < q) :
    conditionalCapacity P ∅ ≤ density S (canonicalFamily P) := by
  rw [conditionalCapacity_empty]
  exact lagrangian_le_density_of_face_card_lt P hq hqr S hS

end
end GeneralUniformTuran.FinitePalette
