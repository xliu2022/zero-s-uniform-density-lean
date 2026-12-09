/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.Finite

/-!
# The palette coordinates observable by a test system

The manuscript's actual set `B_S(q)` consists of the `q`-faces contained in
at least one tested position set. This file relates that finite set to the
existing support order. It records both extreme cases without assumptions
on the uniformity, the rank, or whether the system is an antichain.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette

noncomputable section

attribute [local instance] Classical.propDecidable

variable {r q j : ℕ}

/-- The actual color coordinates that a test system can prescribe. -/
def observedFaces (q : ℕ) (S : TestSystem r) : Finset (Face q (Fin r)) :=
  Finset.univ.filter (fun A => ∃ U ∈ S, A.val ⊆ U)

@[simp] theorem mem_observedFaces {S : TestSystem r} {A : Face q (Fin r)} :
    A ∈ observedFaces q S ↔ ∃ U ∈ S, A.val ⊆ U := by
  simp [observedFaces]

@[simp] theorem observedFaces_empty (q r : ℕ) :
    observedFaces q (∅ : TestSystem r) = ∅ := by
  simp [observedFaces]

/-- Every `q`-face is observable exactly when the complete `q`-layer is
supported by the test system. -/
theorem observedFaces_eq_univ_iff (q : ℕ) (S : TestSystem r) :
    observedFaces q S = Finset.univ ↔
      TestSystem.SupportedBy (TestSystem.layer r q) S := by
  constructor
  · intro h U hU
    have hcard : U.card = q := TestSystem.mem_layer.mp hU
    have hmem : (⟨U, hcard⟩ : Face q (Fin r)) ∈ observedFaces q S := by
      rw [h]
      exact Finset.mem_univ _
    exact mem_observedFaces.mp hmem
  · intro h
    apply Finset.eq_univ_iff_forall.mpr
    intro A
    exact mem_observedFaces.mpr (h A.val (TestSystem.mem_layer.mpr A.property))

/-- No `q`-face is observable exactly when each allowed test face has size
less than `q`. This also handles empty systems and ranks larger than `r`. -/
theorem observedFaces_eq_empty_iff (q : ℕ) (S : TestSystem r) :
    observedFaces q S = ∅ ↔ ∀ U ∈ S, U.card < q := by
  constructor
  · intro h U hU
    by_contra hnot
    obtain ⟨A, hAU, hcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_gt hnot)
    have hmem : (⟨A, hcard⟩ : Face q (Fin r)) ∈ observedFaces q S :=
      mem_observedFaces.mpr ⟨U, hU, hAU⟩
    simp only [h, Finset.notMem_empty] at hmem
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨U, hU, hAU⟩ := mem_observedFaces.mp hA
    have hcard : q ≤ U.card := by simpa only [A.property] using Finset.card_le_card hAU
    exact (Nat.not_le_of_lt (h U hU)) hcard

/-- Stronger tests can observe every coordinate observable by weaker tests. -/
theorem observedFaces_mono_of_support {S T : TestSystem r}
    (hST : TestSystem.SupportedBy S T) : observedFaces q S ⊆ observedFaces q T := by
  intro A hA
  obtain ⟨U, hU, hAU⟩ := mem_observedFaces.mp hA
  obtain ⟨W, hW, hUW⟩ := hST U hU
  exact mem_observedFaces.mpr ⟨W, hW, hAU.trans hUW⟩

theorem observedFaces_mono {S T : TestSystem r} (hST : S ⊆ T) :
    observedFaces q S ⊆ observedFaces q T :=
  observedFaces_mono_of_support (TestSystem.supportedBy_of_subset hST)

theorem observedFaces_eq_of_same_support {S T : TestSystem r}
    (hST : TestSystem.SupportedBy S T) (hTS : TestSystem.SupportedBy T S) :
    observedFaces q S = observedFaces q T :=
  Finset.Subset.antisymm (observedFaces_mono_of_support hST)
    (observedFaces_mono_of_support hTS)

@[simp] theorem observedFaces_maximalFaces (q : ℕ) (S : TestSystem r) :
    observedFaces q (TestSystem.maximalFaces S) = observedFaces q S :=
  observedFaces_eq_of_same_support (TestSystem.maximalFaces_supportedBy S)
    (TestSystem.supportedBy_maximalFaces S)

@[simp] theorem observedFaces_union (q : ℕ) (S T : TestSystem r) :
    observedFaces q (S ∪ T) = observedFaces q S ∪ observedFaces q T := by
  ext A
  simp only [mem_observedFaces, Finset.mem_union]
  constructor
  · rintro ⟨U, hU | hU, hAU⟩
    · exact Or.inl ⟨U, hU, hAU⟩
    · exact Or.inr ⟨U, hU, hAU⟩
  · rintro (⟨U, hU, hAU⟩ | ⟨U, hU, hAU⟩)
    · exact ⟨U, Or.inl hU, hAU⟩
    · exact ⟨U, Or.inr hU, hAU⟩

/-- A complete layer below the coloring rank observes no palette coordinate. -/
theorem observedFaces_layer_of_lt (hjq : j < q) :
    observedFaces q (TestSystem.layer r j) = ∅ := by
  apply (observedFaces_eq_empty_iff q _).mpr
  intro U hU
  rw [TestSystem.mem_layer.mp hU]
  exact hjq

/-- Every `q`-face extends to a `j`-face when `q ≤ j ≤ r`. -/
theorem observedFaces_layer_of_le (hqj : q ≤ j) (hjr : j ≤ r) :
    observedFaces q (TestSystem.layer r j) = Finset.univ := by
  apply (observedFaces_eq_univ_iff q _).mpr
  intro A hA
  have hcard : A.card = q := TestSystem.mem_layer.mp hA
  obtain ⟨U, hAU, _hU, hUcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ A) (hcard.trans_le hqj) (by simpa using hjr)
  exact ⟨U, TestSystem.mem_layer.mpr hUcard, hAU⟩

end
end GeneralUniformTuran.FinitePalette
