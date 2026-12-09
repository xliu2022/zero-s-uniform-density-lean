/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import UniformTuran.Probability.OrderInvariance
public import UniformTuran.Basic

/-!
# Finite order repair by adjacent permutations

A property that holds for the identity and is preserved by swapping two
adjacent vertices outside every common edge holds for every permutation
preserving the order on each edge. We maximize an explicit finite integer
potential. An adjacent inversion would give another admissible permutation
with larger potential, contradicting maximality.

Only the combinatorial swap and rearrangement lemmas from the existing order
invariance development are used; no probabilistic invariance is assumed.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePermutationRepair

open UniformTuran
open UniformTuran.OrderInvariance

/-- A vertex relabeling preserves the order on each individual edge. -/
def EdgewiseIncreasing {r n m : ℕ} (G : UHypergraph r (Fin n))
    (f : Fin n → Fin m) : Prop :=
  ∀ e ∈ G.edges, StrictMonoOn f (e : Set (Fin n))

/-- Finite maximization gives the order-repair induction on a nonempty carrier. -/
theorem permutation_induction_succ {r n : ℕ} (G : UHypergraph r (Fin (n + 1)))
    (c : Equiv.Perm (Fin (n + 1))) (hc : EdgewiseIncreasing G c)
    (P : Equiv.Perm (Fin (n + 1)) → Prop) (hid : P (Equiv.refl _))
    (hswap : ∀ (τ : Equiv.Perm (Fin (n + 1))) (v w : Fin (n + 1)),
      w.val = v.val + 1 →
      (∀ e ∈ (G.map τ.toEmbedding).edges, ¬(v ∈ e ∧ w ∈ e)) →
      P τ → P (τ.trans (Equiv.swap v w))) : P c := by
  classical
  let S : Finset (Equiv.Perm (Fin (n + 1))) :=
    Finset.univ.filter (fun τ => EdgewiseIncreasing G τ ∧ P τ)
  have hidS : Equiv.refl (Fin (n + 1)) ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, hid⟩
    intro e he x hx y hy hxy
    exact hxy
  obtain ⟨τ, hτS, hmax⟩ := S.exists_max_image (permutationPotential c) ⟨_, hidS⟩
  obtain ⟨hτ, hPτ⟩ := (Finset.mem_filter.mp hτS).2
  have hmono : Monotone (fun i => c (τ.symm i)) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    by_contra hn
    have hinv : c (τ.symm i.succ) < c (τ.symm i.castSucc) := lt_of_not_ge hn
    let v : Fin (n + 1) := i.castSucc
    let w : Fin (n + 1) := i.succ
    have hvw : v < w := by change i.val < i.val + 1; omega
    have hsucc : w.val = v.val + 1 := rfl
    let s : Equiv.Perm (Fin (n + 1)) := Equiv.swap v w
    let τ' := τ.trans s
    have havoid : ∀ e ∈ (G.map τ.toEmbedding).edges, ¬(v ∈ e ∧ w ∈ e) := by
      intro e he heBoth
      obtain ⟨e', he', rfl⟩ := UHypergraph.mem_map.mp he
      obtain ⟨x, hx, hxv⟩ := Finset.mem_map.mp heBoth.1
      obtain ⟨y, hy, hyw⟩ := Finset.mem_map.mp heBoth.2
      change τ x = v at hxv
      change τ y = w at hyw
      have hτxy : τ x < τ y := by simpa only [hxv, hyw] using hvw
      have hxy : x < y := ((hτ e' he').lt_iff_lt hx hy).mp hτxy
      have hcxy := hc e' he' hx hy hxy
      have hgood : c (τ.symm v) < c (τ.symm w) := by
        rw [← hxv, ← hyw, τ.symm_apply_apply, τ.symm_apply_apply]
        exact hcxy
      exact (not_lt_of_gt hinv) hgood
    have hτ' : EdgewiseIncreasing G τ' := by
      intro e he x hx y hy hxy
      have hemap : e.map τ.toEmbedding ∈ (G.map τ.toEmbedding).edges :=
        UHypergraph.mem_map.mpr ⟨e, he, rfl⟩
      have hs := swap_strictMonoOn v w hsucc (e.map τ.toEmbedding) (havoid _ hemap)
      exact hs (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
        (Finset.mem_map.mpr ⟨y, hy, rfl⟩) (hτ e he hx hy hxy)
    have hPτ' : P τ' := hswap τ v w hsucc havoid hPτ
    have hτ'S : τ' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ', hPτ'⟩
    have hpot : permutationPotential c τ < permutationPotential c τ' := by
      have h := rearrangement_sum_swap_lt (fun i => (c (τ.symm i)).val) v w hvw hinv
      simpa [permutationPotential, τ', s] using h
    exact (not_lt_of_ge (hmax τ' hτ'S)) hpot
  have hstrict : StrictMono (fun i => c (τ.symm i)) :=
    hmono.strictMono_of_injective (c.injective.comp τ.symm.injective)
  have heq : (fun i => c (τ.symm i)) = id := hstrict.eq_id
  have hτc : τ = c := by
    apply Equiv.ext
    intro v
    have h := congrFun heq (τ v)
    simpa using h.symm
  rwa [hτc] at hPτ

/-- A property closed under allowed adjacent swaps holds for every edgewise increasing
permutation, including the empty carrier. -/
theorem permutation_induction {r n : ℕ} (G : UHypergraph r (Fin n))
    (c : Equiv.Perm (Fin n)) (hc : EdgewiseIncreasing G c)
    (P : Equiv.Perm (Fin n) → Prop) (hid : P (Equiv.refl _))
    (hswap : ∀ (τ : Equiv.Perm (Fin n)) (v w : Fin n), w.val = v.val + 1 →
      (∀ e ∈ (G.map τ.toEmbedding).edges, ¬(v ∈ e ∧ w ∈ e)) →
      P τ → P (τ.trans (Equiv.swap v w))) : P c := by
  cases n with
  | zero =>
    have h : c = Equiv.refl (Fin 0) := Subsingleton.elim _ _
    rwa [h]
  | succ n => exact permutation_induction_succ G c hc P hid hswap

end GeneralUniformTuran.FinitePermutationRepair
