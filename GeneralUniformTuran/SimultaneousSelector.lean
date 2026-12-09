/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.SelectorModel
public import GeneralUniformTuran.ColoredJointExtension

/-!
# A common copy for finitely many distribution properties

The host contains each of the individual witness structures. Finite colored
Ramsey makes a chosen failing requirement constant on a copy of this host.
An individual distribution bound rules out every failing color. The resulting
embedding has a positive probability bound for each requirement separately;
no lower bound on their intersection is asserted.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredJointExtension

open scoped Classical

noncomputable section

universe u v w

variable {Colors : ℕ → Type u} {V : Type v} {ι : Type w}
variable [LinearOrder V] [Fintype V]

/-- A finite common extension can also retain a prescribed source copy. -/
theorem exists_finite_joint_extension (Q : ℕ) (C : FaceColoring Colors V)
    (B : ι → FiniteColoredStructure Colors) (s : Finset ι) :
    ∃ D : FiniteColoredStructure Colors,
      Nonempty (ColoredEmbedding Q C D.color) ∧
        ∀ i ∈ s, Nonempty (ColoredEmbedding Q (B i).color D.color) := by
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨ColoredRamsey.normalize C, ⟨ColoredRamsey.normalizeFrom Q C⟩,
        by simp⟩
  | @insert i s hi ih =>
      obtain ⟨D, ⟨f⟩, hD⟩ := ih
      obtain ⟨E, ⟨g⟩, ⟨h⟩⟩ := exists_joint_extension Q D.color (B i).color
      refine ⟨E, ⟨f.trans g⟩, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨h⟩
      · obtain ⟨k⟩ := hD j hj
        exact ⟨k.trans g⟩

end

end GeneralUniformTuran.ColoredJointExtension

namespace GeneralUniformTuran.Selector

open UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

universe u v w

variable {Colors : ℕ → Type u} {V : Type v} {ι : Type w} {r : ℕ}

/-- A common positive lower bound also exists for the empty family. -/
theorem exists_common_positive_bound (a : ι → ℝ) (s : Finset ι)
    (ha : ∀ i ∈ s, 0 < a i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ a i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
      obtain ⟨δ, hδ, hδa⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      refine ⟨min (a i) δ, lt_min (ha i (Finset.mem_insert_self i s)) hδ, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hδa j hj)

/-- `none` records that all requirements hold; a present index records an
actual failed requirement. -/
def failureIndex (P : ι → Prop) : Option ι :=
  if h : ∃ i, ¬ P i then some h.choose else none

theorem failureIndex_eq_none_iff (P : ι → Prop) :
    failureIndex P = none ↔ ∀ i, P i := by
  unfold failureIndex
  split
  next h =>
    simp only [Option.some_ne_none, false_iff, not_forall]
    exact h
  next h =>
    simp only [not_exists, not_not] at h
    simp [h]

theorem not_of_failureIndex_eq_some (P : ι → Prop) (i : ι)
    (h : failureIndex P = some i) : ¬ P i := by
  unfold failureIndex at h
  split at h
  next hbad =>
    have hi := Option.some.inj h
    exact hi ▸ hbad.choose_spec
  next hgood => cases h

/-- The same colored embedding can satisfy finitely many individual copy
probability bounds. The events are not required to occur together. -/
theorem exists_simultaneous_copy_bound [LinearOrder V] [DecidableEq V]
    [Fintype V] [Fintype ι]
    (Q : ℕ) (C : FaceColoring Colors V) (L : ι → UHypergraph r V) (ρ : ℝ)
    (hL : ∀ i, HasUniformCopyBound Q C (L i) ρ) :
    ∃ B : FiniteColoredStructure Colors, ∃ δ : ℝ, 0 < δ ∧
      ∀ ν : FinLaw (Configuration r B.size), EdgeMarginals ν ρ →
        ∃ f : ColoredEmbedding Q C B.color,
          ∀ i, δ ≤ ν.prob (copyEvent (L i) f.toEmbedding) := by
  choose B a ha hB using hL
  obtain ⟨δ, hδ, hδa⟩ := exists_common_positive_bound a Finset.univ
    (fun i _ => ha i)
  obtain ⟨D, ⟨jC⟩, hD⟩ :=
    ColoredJointExtension.exists_finite_joint_extension Q C B Finset.univ
  let j (i : ι) : ColoredEmbedding Q (B i).color D.color :=
    Classical.choice (hD i (Finset.mem_univ i))
  obtain ⟨E, hE⟩ := ColoredRamsey.exists_generic_embedding_colored_ramsey
    Q C D.color (Option ι)
  refine ⟨E, δ, hδ, ?_⟩
  intro ν hν
  let P (f : ColoredEmbedding Q C E.color) (i : ι) : Prop :=
    δ ≤ ν.prob (copyEvent (L i) f.toEmbedding)
  obtain ⟨g, c, hg⟩ := hE (fun f => failureIndex (P f))
  have hc : c = none := by
    cases c with
    | none => rfl
    | some i =>
        let k := (j i).trans g
        obtain ⟨f, hf⟩ := hB i (ν.restrict k.toEmbedding) (hν.restrict k.toEmbedding)
        have hbound : P (f.trans k) i := by
          dsimp [P]
          rw [← prob_copyEvent_restrict ν (L i) f.toEmbedding k.toEmbedding]
          exact (hδa i (Finset.mem_univ i)).trans hf
        have hfail : failureIndex (P (f.trans k)) = some i := by
          exact hg (f.trans (j i))
        exact False.elim ((not_of_failureIndex_eq_some _ i hfail) hbound)
  refine ⟨jC.trans g, ?_⟩
  exact (failureIndex_eq_none_iff (P (jC.trans g))).mp ((hg jC).trans hc)

/-- Finite families of distribution properties admit simultaneous choices of
the copy, uniformly over every law with the prescribed positive marginals. -/
theorem DistributionProperty.simultaneous [LinearOrder V] [DecidableEq V]
    [Fintype V] [Fintype ι]
    {Q : ℕ} {C : FaceColoring Colors V} {L : ι → UHypergraph r V}
    (hL : ∀ i, DistributionProperty Q C (L i)) (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ B : FiniteColoredStructure Colors, ∃ δ : ℝ, 0 < δ ∧
      ∀ ν : FinLaw (Configuration r B.size), EdgeMarginals ν ρ →
        ∃ f : ColoredEmbedding Q C B.color,
          ∀ i, δ ≤ ν.prob (copyEvent (L i) f.toEmbedding) :=
  exists_simultaneous_copy_bound Q C L ρ (fun i => hL i ρ hρ hρ₁)

end

end GeneralUniformTuran.Selector
