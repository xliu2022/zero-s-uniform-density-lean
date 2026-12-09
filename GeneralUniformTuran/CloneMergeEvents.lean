/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ClonePlacementModel
public import GeneralUniformTuran.InverseSplittingStep

/-!
# Decomposing a genuine clone event at one vertex

Edges not using the selected original vertex form the outside event. Edges
using it are grouped by its original edge position. Updating its clone choice
then gives exactly the product of the outside indicator and the indicated
row indicators. The identity holds for each configuration before taking any
expectation and uses the same shared edges throughout.
-/

@[expose] public section

namespace GeneralUniformTuran.ClonePlacementModel

open UniformTuran UniformTuran.Probability PositionPartiteModel
open scoped Classical BigOperators

noncomputable section

variable {r n M N : ℕ} (G : UHypergraph r (Fin n)) (a : Assignment r n M)

theorem edge_update_of_not_mem (v : Fin n) (z : Fin r → Fin M)
    (e : EdgeAlphabet G) (hv : v ∉ e.val) :
    edge G (Function.update a v z) e = edge G a e := by
  apply edge_congr
  intro i
  have hne : orderedEdge G e i ≠ v := by
    intro heq
    exact hv (heq ▸ e.val.orderEmbOfFin_mem _ i)
  simp [hne]

/-- At a fixed edge position only the corresponding entry of an update matters. -/
theorem edge_update_of_position (v : Fin n) (z : Fin r → Fin M)
    (e : EdgeAlphabet G) (i : Fin r) (hi : orderedEdge G e i = v) :
    edge G (Function.update a v z) e =
      edge G (Function.update a v (fun _ => z i)) e := by
  apply edge_congr
  intro j
  by_cases hj : orderedEdge G e j = v
  · have hji : j = i := (orderedEdge G e).injective (hj.trans hi.symm)
    subst j
    simp [hi]
  · simp [hj]

def outsideEvent (v : Fin n) (f : Host n M ↪ Fin N) (x : Configuration r N) : Prop :=
  ∀ e : EdgeAlphabet G, v ∉ e.val → (edge G a e).map f ∈ x.toHypergraph.edges

def rowEvent (v : Fin n) (i : Fin r) (t : Fin M)
    (f : Host n M ↪ Fin N) (x : Configuration r N) : Prop :=
  ∀ e : EdgeAlphabet G, orderedEdge G e i = v →
    (edge G (Function.update a v (fun _ => t)) e).map f ∈ x.toHypergraph.edges

/-- The decomposition is an exact event identity for arbitrary clone updates. -/
theorem event_update_iff (v : Fin n) (z : Fin r → Fin M)
    (f : Host n M ↪ Fin N) (x : Configuration r N) :
    event G (Function.update a v z) f x ↔
      outsideEvent G a v f x ∧ ∀ i, rowEvent G a v i (z i) f x := by
  constructor
  · intro h
    constructor
    · intro e he
      rw [← edge_update_of_not_mem G a v z e he]
      exact h e
    · intro i e he
      rw [← edge_update_of_position G a v z e i he]
      exact h e
  · rintro ⟨hout, hrow⟩ e
    by_cases hv : v ∈ e.val
    · have hv' : v ∈ Set.range (orderedEdge G e) := by
        rw [orderedEdge, Finset.range_orderEmbOfFin]
        exact hv
      obtain ⟨i, hi⟩ := hv'
      rw [edge_update_of_position G a v z e i hi]
      exact hrow i e hi
    · rw [edge_update_of_not_mem G a v z e hv]
      exact hout e hv

def rowIndicator (v : Fin n) (f : Host n M ↪ Fin N)
    (i : Fin r) (t : Fin M) (x : Configuration r N) : ℝ :=
  if rowEvent G a v i t f x then 1 else 0

def outsideIndicator (v : Fin n) (f : Host n M ↪ Fin N) (x : Configuration r N) : ℝ :=
  if outsideEvent G a v f x then 1 else 0

theorem rowIndicator_mem_Icc (v : Fin n) (f : Host n M ↪ Fin N)
    (i : Fin r) (t : Fin M) (x : Configuration r N) :
    rowIndicator G a v f i t x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rowIndicator
  split_ifs <;> norm_num

theorem outsideIndicator_mem_Icc (v : Fin n) (f : Host n M ↪ Fin N)
    (x : Configuration r N) : outsideIndicator G a v f x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold outsideIndicator
  split_ifs <;> norm_num

/-- Multiplication of the Boolean indicators is precisely the original event. -/
theorem indicator_event_update (v : Fin n) (z : Fin r → Fin M)
    (f : Host n M ↪ Fin N) (x : Configuration r N) :
    (if event G (Function.update a v z) f x then (1 : ℝ) else 0) =
      outsideIndicator G a v f x * ∏ i, rowIndicator G a v f i (z i) x := by
  simp only [event_update_iff, outsideIndicator, rowIndicator]
  by_cases hout : outsideEvent G a v f x
  · simp only [hout, true_and, ite_true, one_mul]
    by_cases hrow : ∀ i, rowEvent G a v i (z i) f x
    · simp [hrow]
    · have hex : ∃ i, ¬ rowEvent G a v i (z i) f x := not_forall.mp hrow
      obtain ⟨i, hi⟩ := hex
      rw [ite_eq_right hrow]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
  · simp [hout]

theorem prob_event_update (ν : FinLaw (Configuration r N)) (v : Fin n)
    (z : Fin r → Fin M) (f : Host n M ↪ Fin N) :
    ν.prob (event G (Function.update a v z) f) =
      ν.expect (fun x => outsideIndicator G a v f x *
        ∏ i, rowIndicator G a v f i (z i) x) := by
  rw [FinLaw.prob_eq_expect]
  exact ν.expect_congr (indicator_event_update G a v z f)

/-- Updating a still-split vertex by an injection is another split placement. -/
theorem partialAssignment_update_split (S : Finset (Fin n))
    (s : Fin n → (Fin r ↪ Fin M)) (x : Fin n → Fin M) (v : Fin n) (hv : v ∈ S)
    (z : Fin r ↪ Fin M) :
    Function.update (partialAssignment S s x) v z =
      partialAssignment S (Function.update s v z) x := by
  funext w i
  by_cases hw : w = v
  · subst w
    simp [partialAssignment, hv]
  · simp [partialAssignment, hw]

/-- A constant update removes exactly one vertex from the split set. -/
theorem partialAssignment_update_merge (S : Finset (Fin n))
    (s : Fin n → (Fin r ↪ Fin M)) (x : Fin n → Fin M) (v : Fin n) (t : Fin M) :
    Function.update (partialAssignment S s x) v (fun _ => t) =
      partialAssignment (S.erase v) s (Function.update x v t) := by
  funext w i
  by_cases hw : w = v
  · subst w
    simp [partialAssignment]
  · simp [partialAssignment, hw]

end

end GeneralUniformTuran.ClonePlacementModel
