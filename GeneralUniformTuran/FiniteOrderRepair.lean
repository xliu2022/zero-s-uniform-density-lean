/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import UniformTuran.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Logic.Relation

/-!
# Repairing a finite vertex order by swaps outside common edges

Insertion sort gives a finite sequence of adjacent inversion swaps. If the
initial order agrees with the desired order on each hyperedge, no such swapped
pair belongs to a common edge. The restriction of the vertex list to each
edge is unchanged by every swap, so the same fact holds throughout the
sorting procedure. The final induction principle transfers any property
preserved by these actual swaps to the desired finite order.
-/

@[expose] public section

namespace GeneralUniformTuran.FiniteOrderRepair

open UniformTuran

universe u

variable {V : Type u} [LinearOrder V]

/-- One actual swap of two adjacent vertices in the wrong order. -/
def AdjacentInversion (l l' : List V) : Prop :=
  ∃ pre : List V, ∃ a b : V, ∃ post : List V,
    b < a ∧ l = pre ++ a :: b :: post ∧ l' = pre ++ b :: a :: post

/-- A finite sequence of actual adjacent inversion swaps. -/
abbrev InversionChain := Relation.ReflTransGen (AdjacentInversion (V := V))

theorem AdjacentInversion.cons {l l' : List V} (h : AdjacentInversion l l') (x : V) :
    AdjacentInversion (x :: l) (x :: l') := by
  obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := h
  exact ⟨x :: pre, a, b, post, hab, rfl, rfl⟩

theorem InversionChain.cons {l l' : List V} (h : InversionChain l l') (x : V) :
    InversionChain (x :: l) (x :: l') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.cons x)

/-- Insert one vertex by successively moving it past smaller neighbors. -/
theorem insert_chain (a : V) (l : List V) :
    InversionChain (a :: l) (l.orderedInsert (· ≤ ·) a) := by
  induction l with
  | nil => rw [List.orderedInsert_nil]
  | cons b l ih =>
    by_cases hab : a ≤ b
    · rw [List.orderedInsert_cons_of_le _ _ hab]
    · rw [List.orderedInsert_of_not_le _ _ hab]
      exact (ih.cons b).head ⟨[], a, b, l, lt_of_not_ge hab, rfl, rfl⟩

/-- A structurally finite sorting procedure, with every individual swap recorded. -/
theorem sorting_chain (l : List V) :
    InversionChain l (l.insertionSort (· ≤ ·)) := by
  induction l with
  | nil => rw [List.insertionSort_nil]
  | cons a l ih =>
    rw [List.insertionSort_cons]
    exact (ih.cons a).trans (insert_chain a _)

variable [DecidableEq V]

/-- The vertex order agrees with the target order when restricted to any edge. -/
def EdgewiseOrdered {r : ℕ} (G : UHypergraph r V) (l : List V) : Prop :=
  ∀ e ∈ G.edges, (l.filter (fun v => decide (v ∈ e))).Pairwise (· ≤ ·)

/-- The two vertices do not occur together in any edge. -/
def Separated {r : ℕ} (G : UHypergraph r V) (a b : V) : Prop :=
  ∀ e ∈ G.edges, ¬(a ∈ e ∧ b ∈ e)

/-- One actual adjacent swap of a pair that belongs to no common edge. -/
def SeparatedSwap {r : ℕ} (G : UHypergraph r V) (l l' : List V) : Prop :=
  ∃ pre : List V, ∃ a b : V, ∃ post : List V,
    Separated G a b ∧ l = pre ++ a :: b :: post ∧ l' = pre ++ b :: a :: post

/-- A finite sequence of adjacent swaps, each supported outside any common edge. -/
abbrev RepairChain {r : ℕ} (G : UHypergraph r V) :=
  Relation.ReflTransGen (SeparatedSwap G)

variable {r : ℕ} {G : UHypergraph r V}

/-- An adjacent inversion in an edgewise correct order cannot lie in one edge. -/
theorem separated_of_inversion {pre post : List V} {a b : V}
    (h : EdgewiseOrdered G (pre ++ a :: b :: post)) (hab : b < a) :
    Separated G a b := by
  intro e he ⟨ha, hb⟩
  have hp := h e he
  rw [List.filter_append] at hp
  have ht := (List.pairwise_append.mp hp).2.1
  have ht' : (a :: b :: post.filter (fun v => decide (v ∈ e))).Pairwise (· ≤ ·) := by
    simpa [ha, hb] using ht
  have hle : a ≤ b := (List.pairwise_cons.mp ht').1 b (by simp)
  exact (not_le_of_gt hab) hle

omit [LinearOrder V] in
/-- Swapping a separated pair leaves every edge's vertex list unchanged. -/
theorem filter_swap_eq {pre post : List V} {a b : V} (hab : Separated G a b)
    (e : Finset V) (he : e ∈ G.edges) :
    (pre ++ b :: a :: post).filter (fun v => decide (v ∈ e)) =
      (pre ++ a :: b :: post).filter (fun v => decide (v ∈ e)) := by
  by_cases ha : a ∈ e <;> by_cases hb : b ∈ e
  · exact (hab e he ⟨ha, hb⟩).elim
  · simp [List.filter_append, ha, hb]
  · simp [List.filter_append, ha, hb]
  · simp [List.filter_append, ha, hb]

/-- Correct edge orders are preserved throughout the actual swap sequence. -/
theorem SeparatedSwap.edgewiseOrdered {l l' : List V}
    (hs : SeparatedSwap G l l') (h : EdgewiseOrdered G l) : EdgewiseOrdered G l' := by
  obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := hs
  intro e he
  rw [filter_swap_eq hab e he]
  exact h e he

theorem AdjacentInversion.separatedSwap {l l' : List V}
    (hs : AdjacentInversion l l') (h : EdgewiseOrdered G l) : SeparatedSwap G l l' := by
  obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := hs
  exact ⟨pre, a, b, post, separated_of_inversion h hab, rfl, rfl⟩

/-- Every step of an inversion chain from an edgewise correct order is permitted. -/
theorem InversionChain.repairChain {l l' : List V}
    (hs : InversionChain l l') (h : EdgewiseOrdered G l) :
    RepairChain G l l' ∧ EdgewiseOrdered G l' := by
  induction hs with
  | refl => exact ⟨.refl, h⟩
  | tail _ hstep ih =>
    have hsep := hstep.separatedSwap ih.2
    exact ⟨ih.1.tail hsep, hsep.edgewiseOrdered ih.2⟩

/-- Sorting terminates after finitely many adjacent swaps outside common edges. -/
theorem repair_to_sorted (l : List V) (h : EdgewiseOrdered G l) :
    RepairChain G l (l.insertionSort (· ≤ ·)) :=
  ((sorting_chain l).repairChain h).1

/-- The finite swap chain reaches any specified increasing enumeration of the same vertices. -/
theorem repair_to_ordered {l target : List V} (h : EdgewiseOrdered G l)
    (hperm : l.Perm target) (htarget : target.Pairwise (· ≤ ·)) :
    RepairChain G l target := by
  have heq : l.insertionSort (· ≤ ·) = target :=
    ((List.perm_insertionSort (· ≤ ·) l).trans hperm).eq_of_pairwise'
      (List.pairwise_insertionSort (· ≤ ·) l) htarget
  rw [← heq]
  exact repair_to_sorted l h

omit [LinearOrder V] in
/-- Induct over the actual finite sequence of geometrically permitted swaps. -/
theorem RepairChain.transfer {P : List V → Prop} {l target : List V}
    (hs : RepairChain G l target) (hl : P l)
    (hstep : ∀ (pre post : List V) (a b : V), Separated G a b →
      P (pre ++ a :: b :: post) → P (pre ++ b :: a :: post)) : P target := by
  induction hs with
  | refl => exact hl
  | tail _ hswap ih =>
    obtain ⟨pre, a, b, post, hab, rfl, rfl⟩ := hswap
    exact hstep pre post a b hab ih

/-- Transfer a property from an edgewise correct order to the desired vertex order. -/
theorem transfer_to_ordered {P : List V → Prop} {l target : List V}
    (h : EdgewiseOrdered G l) (hperm : l.Perm target)
    (htarget : target.Pairwise (· ≤ ·)) (hl : P l)
    (hstep : ∀ (pre post : List V) (a b : V), Separated G a b →
      P (pre ++ a :: b :: post) → P (pre ++ b :: a :: post)) : P target :=
  (repair_to_ordered h hperm htarget).transfer hl hstep

variable {J : Type*} [LinearOrder J]

/-- Sorting by positions still orders each edge correctly when positions increase on that edge. -/
theorem edgewiseOrdered_of_sorted_positions (θ : V → J) {l : List V}
    (hθ : ∀ e ∈ G.edges, StrictMonoOn θ (e : Set V))
    (hl : l.Pairwise (fun a b => θ a ≤ θ b)) : EdgewiseOrdered G l := by
  intro e he
  apply List.Pairwise.imp_of_mem ?_ (hl.filter (fun v => decide (v ∈ e)))
  intro a b ha hb hab
  have hae : a ∈ e := by simpa using (List.mem_filter.mp ha).2
  have hbe : b ∈ e := by simpa using (List.mem_filter.mp hb).2
  by_contra! hba
  exact (not_le_of_gt (hθ e he hbe hae hba)) hab

/-- The position-sorted list can be repaired to the original vertex enumeration. -/
theorem repair_position_sort (θ : V → J) (l target : List V)
    (hθ : ∀ e ∈ G.edges, StrictMonoOn θ (e : Set V))
    (hperm : l.Perm target) (htarget : target.Pairwise (· ≤ ·)) :
    RepairChain G (l.insertionSort (fun a b => θ a ≤ θ b)) target := by
  let : Std.Total (fun a b : V => θ a ≤ θ b) := ⟨fun a b => le_total (θ a) (θ b)⟩
  let : IsTrans V (fun a b => θ a ≤ θ b) := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  exact repair_to_ordered
    (edgewiseOrdered_of_sorted_positions θ hθ
      (List.pairwise_insertionSort (fun a b => θ a ≤ θ b) l))
    ((List.perm_insertionSort (fun a b => θ a ≤ θ b) l).trans hperm) htarget

/-- The finite order-repair induction specialized to a position map. -/
theorem transfer_position_sort {P : List V → Prop} (θ : V → J) (l target : List V)
    (hθ : ∀ e ∈ G.edges, StrictMonoOn θ (e : Set V))
    (hperm : l.Perm target) (htarget : target.Pairwise (· ≤ ·))
    (hl : P (l.insertionSort (fun a b => θ a ≤ θ b)))
    (hstep : ∀ (pre post : List V) (a b : V), Separated G a b →
      P (pre ++ a :: b :: post) → P (pre ++ b :: a :: post)) : P target :=
  (repair_position_sort θ l target hθ hperm htarget).transfer hl hstep

end GeneralUniformTuran.FiniteOrderRepair
