/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.AdjacentSwapStructure
public import GeneralUniformTuran.SwapSelector

/-!
# Consecutive transpositions on canonical finite carriers

An explicit increasing enumeration identifies the two distinguished vertices
of an interval host with any prescribed adjacent pair in `Fin n`.
-/

@[expose] public section

namespace GeneralUniformTuran.FiniteSwapSelector

open IntervalReplication AdjacentSwapStructure UniformTuran
open scoped Classical

noncomputable section

/-- The increasing coordinate of each vertex of a one-block, two-point interval. -/
def coordinate (a b : ℕ) : BlockHost (Fin a) (Fin 2) (Fin b) 1 → Fin (a + 2 + b) :=
  fun v => match ofLex v with
  | Sum.inl l => ⟨l.val, by have := l.isLt; omega⟩
  | Sum.inr v => match ofLex v with
    | Sum.inl p => ⟨a + (ofLex p).2.val, by have := (ofLex p).2.isLt; omega⟩
    | Sum.inr r => ⟨a + 2 + r.val, by have := r.isLt; omega⟩

theorem coordinate_strictMono (a b : ℕ) : StrictMono (coordinate a b) := by
  intro x y hxy
  change Sum.Lex (· < ·) (Sum.Lex (Prod.Lex (· < ·) (· < ·)) (· < ·)) x y at hxy
  cases hxy with
  | inl h => exact h
  | sep l p =>
    rcases p with ⟨j, i⟩ | r
    · change l.val < a + i.val
      have := l.isLt
      omega
    · change l.val < a + 2 + r.val
      have := l.isLt
      omega
  | inr h =>
    cases h with
    | inr h =>
      change _ + 2 + _ < _ + 2 + _
      exact Nat.add_lt_add_left h _
    | sep p r =>
      rcases p with ⟨j, i⟩
      change a + i.val < a + 2 + r.val
      have := i.isLt
      omega
    | inl h =>
      cases h with
      | left _ _ hij => omega
      | right _ h => exact Nat.add_lt_add_left h a

theorem coordinate_surjective (a b : ℕ) : Function.Surjective (coordinate a b) := by
  intro x
  by_cases hl : x.val < a
  · exact ⟨toLex (Sum.inl ⟨x.val, hl⟩), Fin.ext rfl⟩
  · by_cases hm : x.val < a + 2
    · refine ⟨middle ⟨x.val - a, by omega⟩, ?_⟩
      apply Fin.ext
      change a + (x.val - a) = x.val
      omega
    · refine ⟨toLex (Sum.inr (toLex (Sum.inr ⟨x.val - (a + 2), ?_⟩))), ?_⟩
      · have := x.isLt
        omega
      · apply Fin.ext
        change a + 2 + (x.val - (a + 2)) = x.val
        omega

/-- A concrete order isomorphism identifies the interval model with `Fin`. -/
def blockOrderIso (a b : ℕ) : BlockHost (Fin a) (Fin 2) (Fin b) 1 ≃o Fin (a + 2 + b) :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono (coordinate a b)
    (coordinate_strictMono a b)) (coordinate_surjective a b)

@[simp] theorem blockOrderIso_apply (a b : ℕ) (v) :
    blockOrderIso a b v = coordinate a b v := rfl

@[simp] theorem blockOrderIso_middle_zero (a b : ℕ) :
    blockOrderIso a b (middle 0) = ⟨a, by omega⟩ := by apply Fin.ext; simp [coordinate, middle]

@[simp] theorem blockOrderIso_middle_one (a b : ℕ) :
    blockOrderIso a b (middle 1) = ⟨a + 1, by omega⟩ := rfl

theorem swapMiddle_eq_swap {L R : Type*} [DecidableEq L] [DecidableEq R] :
    (swapMiddle : Equiv.Perm (BlockHost L (Fin 2) R 1)) = Equiv.swap (middle 0) (middle 1) := by
  ext v
  rcases v with l | (⟨j, i⟩ | r)
  · change toLex (Sum.inl l) = Equiv.swap (middle 0) (middle 1) (toLex (Sum.inl l))
    symm
    exact Equiv.swap_apply_of_ne_of_ne (by intro h; cases h) (by intro h; cases h)
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    fin_cases i
    · change middle 1 = Equiv.swap (middle 0) (middle 1) (middle 0)
      exact (Equiv.swap_apply_left _ _).symm
    · change middle 0 = Equiv.swap (middle 0) (middle 1) (middle 1)
      exact (Equiv.swap_apply_right _ _).symm
  · change toLex (Sum.inr (toLex (Sum.inr r))) =
      Equiv.swap (middle 0) (middle 1) (toLex (Sum.inr (toLex (Sum.inr r))))
    symm
    exact Equiv.swap_apply_of_ne_of_ne (by intro h; cases h) (by intro h; cases h)

theorem conjugate_swap (a b : ℕ) :
    ((blockOrderIso a b).symm.toEmbedding.trans swapMiddle.toEmbedding).trans
      (blockOrderIso a b).toEmbedding =
      (Equiv.swap (⟨a, by omega⟩ : Fin (a + 2 + b)) ⟨a + 1, by omega⟩).toEmbedding := by
  apply Function.Embedding.ext
  intro x
  obtain ⟨v, rfl⟩ := (blockOrderIso a b).surjective x
  change blockOrderIso a b (swapMiddle ((blockOrderIso a b).symm (blockOrderIso a b v))) =
    Equiv.swap (⟨a, by omega⟩ : Fin (a + 2 + b)) ⟨a + 1, by omega⟩ (blockOrderIso a b v)
  rw [OrderIso.symm_apply_apply]
  rcases v with l | (⟨j, i⟩ | r)
  · change (⟨l.val, by have := l.isLt; omega⟩ : Fin (a + 2 + b)) =
      Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨l.val, by have := l.isLt; omega⟩
    symm
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
      have hval := congrArg Fin.val h <;> have hl := l.isLt <;> simp only at hval <;> omega
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    fin_cases i
    · change (⟨a + 1, by omega⟩ : Fin (a + 2 + b)) =
        Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a, by omega⟩
      exact (Equiv.swap_apply_left _ _).symm
    · change (⟨a, by omega⟩ : Fin (a + 2 + b)) =
        Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1, by omega⟩
      exact (Equiv.swap_apply_right _ _).symm
  · change (⟨a + 2 + r.val, by have := r.isLt; omega⟩ : Fin (a + 2 + b)) =
      Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩
        ⟨a + 2 + r.val, by have := r.isLt; omega⟩
    symm
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
      have hval := congrArg Fin.val h <;> simp only at hval <;> omega

end

end GeneralUniformTuran.FiniteSwapSelector

namespace GeneralUniformTuran.Selector

open UniformTuran IntervalReplication AdjacentSwapStructure FiniteSwapSelector
open scoped Classical

noncomputable section

universe u

variable {Colors : ℕ → Type u} {r Q a b n : ℕ}

/-- The interval-model transposition transported to its concrete finite coordinates. -/
theorem HasUniformCopyBound.adjacent_swap_block_fin
    {C : FaceColoring Colors (Fin (a + 2 + b))}
    {L : UHypergraph r (Fin (a + 2 + b))} {ρ : ℝ}
    (hL : HasUniformCopyBound Q C L ρ)
    (hsep : ∀ e ∈ L.edges,
      ¬((⟨a, by omega⟩ : Fin (a + 2 + b)) ∈ e ∧ ⟨a + 1, by omega⟩ ∈ e)) :
    HasUniformCopyBound Q
      (pullbackColoring C (Equiv.swap (⟨a, by omega⟩ : Fin (a + 2 + b))
        ⟨a + 1, by omega⟩).symm.toEmbedding)
      (L.map (Equiv.swap (⟨a, by omega⟩ : Fin (a + 2 + b))
        ⟨a + 1, by omega⟩).toEmbedding) ρ := by
  let e := blockOrderIso a b
  let C' := pullbackColoring C e.toEmbedding
  let L' := L.map e.symm.toEmbedding
  have hblock : HasUniformCopyBound Q C' L' ρ :=
    HasUniformCopyBound.relabel (C := C) (L := L) hL e.symm
  have havoid : ∀ s ∈ L'.edges, ¬(middle 0 ∈ s ∧ middle 1 ∈ s) := by
    intro s hs hboth
    obtain ⟨d, hd, rfl⟩ := UHypergraph.mem_map.mp hs
    apply hsep d hd
    constructor
    · have h := Finset.mem_map_equiv.mp hboth.1
      change e (middle 0) ∈ d at h
      simpa only [e, blockOrderIso_middle_zero] using h
    · have h := Finset.mem_map_equiv.mp hboth.2
      change e (middle 1) ∈ d at h
      simpa only [e, blockOrderIso_middle_one] using h
  have hswap := HasUniformCopyBound.adjacent_swap (C := C') (L := L') hblock havoid
  have hreturn := HasUniformCopyBound.relabel
    (C := pullbackColoring C' swapMiddle.toEmbedding)
    (L := L'.map swapMiddle.toEmbedding) hswap e
  have hcolors : pullbackColoring (pullbackColoring C' swapMiddle.toEmbedding)
      e.symm.toEmbedding =
      pullbackColoring C (Equiv.swap (⟨a, by omega⟩ : Fin (a + 2 + b))
        ⟨a + 1, by omega⟩).symm.toEmbedding := by
    funext q s
    change C q (((s.map e.symm.toEmbedding).map swapMiddle.toEmbedding).map e.toEmbedding) = _
    rw [Finset.map_map, Finset.map_map]
    rw [← Function.Embedding.trans_assoc]
    rw [show (e.symm.toEmbedding.trans swapMiddle.toEmbedding).trans e.toEmbedding =
      (Equiv.swap (⟨a, by omega⟩ : Fin (a + 2 + b)) ⟨a + 1, by omega⟩).toEmbedding from
        conjugate_swap a b]
    rw [Equiv.symm_swap]
    rfl
  have hedges : (L'.map swapMiddle.toEmbedding).map e.toEmbedding =
      L.map (Equiv.swap (⟨a, by omega⟩ : Fin (a + 2 + b))
        ⟨a + 1, by omega⟩).toEmbedding := by
    change ((L.map e.symm.toEmbedding).map swapMiddle.toEmbedding).map e.toEmbedding = _
    rw [UHypergraph.map_map, UHypergraph.map_map]
    exact congrArg (L.map) (conjugate_swap a b)
  rw [hcolors, hedges] at hreturn
  exact hreturn

/-- A swap of any two consecutive finite positions preserves the bound if the
two positions never lie together in a required edge. -/
theorem HasUniformCopyBound.adjacent_swap_fin
    {C : FaceColoring Colors (Fin n)} {L : UHypergraph r (Fin n)} {ρ : ℝ}
    (hL : HasUniformCopyBound Q C L ρ) (v w : Fin n) (hsucc : w.val = v.val + 1)
    (hsep : ∀ e ∈ L.edges, ¬(v ∈ e ∧ w ∈ e)) :
    HasUniformCopyBound Q (pullbackColoring C (Equiv.swap v w).symm.toEmbedding)
      (L.map (Equiv.swap v w).toEmbedding) ρ := by
  generalize hv : v.val = a at hsucc
  have hwlt := w.isLt
  have han : a + 2 ≤ n := by omega
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le han
  subst n
  have hv' : v = (⟨a, by omega⟩ : Fin (a + 2 + b)) := Fin.ext hv
  have hw' : w = (⟨a + 1, by omega⟩ : Fin (a + 2 + b)) := Fin.ext hsucc
  rw [hv', hw'] at hsep ⊢
  exact hL.adjacent_swap_block_fin hsep

theorem DistributionProperty.adjacent_swap_fin
    {C : FaceColoring Colors (Fin n)} {L : UHypergraph r (Fin n)}
    (hL : DistributionProperty Q C L) (v w : Fin n) (hsucc : w.val = v.val + 1)
    (hsep : ∀ e ∈ L.edges, ¬(v ∈ e ∧ w ∈ e)) :
    DistributionProperty Q (pullbackColoring C (Equiv.swap v w).symm.toEmbedding)
      (L.map (Equiv.swap v w).toEmbedding) := by
  intro ρ hρ hρ₁
  exact (hL ρ hρ hρ₁).adjacent_swap_fin v w hsucc hsep

end

end GeneralUniformTuran.Selector
