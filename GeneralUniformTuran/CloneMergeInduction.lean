/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.CloneMergeEvents

/-!
# Merging all original vertices

An actual clone placement starts with an injective choice at every original
vertex. A one-vertex estimate changes an arbitrary injective choice to a
constant choice with loss at most `loss`. Induction over the set of vertices
already merged then bounds the probability of the original copy event.
-/

@[expose] public section

namespace GeneralUniformTuran.ClonePlacementModel

open UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

variable {r n M N : ℕ} (G : UHypergraph r (Fin n))
variable (ν : FinLaw (Configuration r N)) (f : Host n M ↪ Fin N)
variable {A loss : ℝ} (hA : A ≤ 1) (hloss : 0 ≤ loss)
variable (hinit : ∀ (s : Fin n → (Fin r ↪ Fin M)) (x : Fin n → Fin M),
  A ≤ ν.prob (event G (partialAssignment Finset.univ s x) f))
variable (hstep : ∀ (a : Assignment r n M) (v : Fin n) (p : ℝ), p ≤ 1 →
  (∀ z : Fin r → Fin M, Function.Injective z →
    p ≤ ν.prob (event G (Function.update a v z) f)) →
  ∀ t : Fin M, p - loss ≤ ν.prob (event G (Function.update a v (fun _ => t)) f))

include hA hloss hinit hstep

/-- Merging a finite set of original vertices loses at most its size times
the one-vertex loss, uniformly over all remaining injective choices. -/
theorem finite_partial_merges_lower (T : Finset (Fin n))
    (s : Fin n → (Fin r ↪ Fin M)) (x : Fin n → Fin M) :
    A - (T.card : ℝ) * loss ≤
      ν.prob (event G (partialAssignment (Finset.univ \ T) s x) f) := by
  induction T using Finset.induction_on generalizing s x with
  | empty =>
      simpa using hinit s x
  | @insert v T hv ih =>
      have hvS : v ∈ (Finset.univ \ T : Finset (Fin n)) := by simp [hv]
      have hp : A - (T.card : ℝ) * loss ≤ 1 := by
        have hnonneg : 0 ≤ (T.card : ℝ) * loss :=
          mul_nonneg (Nat.cast_nonneg _) hloss
        linarith
      have hinj : ∀ z : Fin r → Fin M, Function.Injective z →
          A - (T.card : ℝ) * loss ≤
            ν.prob (event G
              (Function.update (partialAssignment (Finset.univ \ T) s x) v z) f) := by
        intro z hz
        let e : Fin r ↪ Fin M := ⟨z, hz⟩
        have he := partialAssignment_update_split (Finset.univ \ T) s x v hvS e
        change Function.update (partialAssignment (Finset.univ \ T) s x) v z = _ at he
        rw [he]
        exact ih (Function.update s v e) x
      have h := hstep (partialAssignment (Finset.univ \ T) s x) v
        (A - (T.card : ℝ) * loss) hp hinj (x v)
      rw [partialAssignment_update_merge] at h
      have hsets : (Finset.univ \ T).erase v =
          (Finset.univ \ insert v T : Finset (Fin n)) := by
        ext w
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, not_or]
      rw [hsets, Function.update_eq_self] at h
      have hcard : ((insert v T).card : ℝ) = (T.card : ℝ) + 1 := by
        simp [Finset.card_insert_of_notMem hv]
      rw [hcard]
      linarith

/-- After all original vertices are merged, the actual constant clone
placement has probability at least the initial lower bound minus `n` losses. -/
theorem finite_merges_lower (s : Fin n → (Fin r ↪ Fin M))
    (x : Fin n → Fin M) :
    A - (n : ℝ) * loss ≤ ν.prob (event G (fun v _ => x v) f) := by
  simpa using finite_partial_merges_lower G ν f hA hloss hinit hstep Finset.univ s x

end

end GeneralUniformTuran.ClonePlacementModel
