/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import GeneralUniformTuran.Palettes.ConditionalCounting
public import GeneralUniformTuran.Palettes.RandomLowerBoundModel
public import GeneralUniformTuran.Palettes.PermutedTests

/-!
# Actual face colors as functions of their position scopes

The functions are defined on all tuples, including tuples with repetitions,
so their dependence on the indicated scope is literal. On increasing tuples
they agree with the actual face coordinates used by the random host.
-/

@[expose] public section

namespace GeneralUniformTuran.FinitePalette.ScopedPatterns

open UniformTuran
open ConditionalCounting
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable {r q n : ℕ} {C : Type*}

/-- Read the colors of the actual images of all position faces. -/
def faceColors (color : Finset (Fin n) → C) (x : Fin r → Fin n)
    (A : Face q (Fin r)) : C := color (A.val.image x)

theorem faceColors_congr (color : Finset (Fin n) → C) (A : Face q (Fin r))
    {x y : Fin r → Fin n} (h : ∀ i ∈ A.val, x i = y i) :
    faceColors color x A = faceColors color y A := by
  unfold faceColors
  congr 1
  exact Finset.image_congr h

@[simp] theorem faceColors_sorted (color : Finset (Fin n) → C)
    (e : RSubset r n) (A : Face q (Fin r)) :
    faceColors color (e.val.orderEmbOfFin e.property) A =
      color (RandomModel.edgeFaces e.val e.property A) := by
  simp only [faceColors, RandomModel.edgeFaces, Function.Embedding.coeFn_mk,
    Finset.map_eq_image]
  rfl

/-- Actual retained-edge membership expressed through the scoped color map. -/
theorem mem_graph_iff_faceColors [Fintype C] [DecidableEq C] [Nonempty C]
    (P : FacePalette r q C) (color : Finset (Fin n) → C) (e : RSubset r n) :
    e.val ∈ (RandomModel.graph P color).edges ↔
      faceColors color (e.val.orderEmbOfFin e.property) ∈ P.tuples := by
  rw [RandomModel.mem_graph_of_card P color e.val e.property]
  have h : (fun A : Face q (Fin r) => color (RandomModel.edgeFaces e.val e.property A)) =
      faceColors color (e.val.orderEmbOfFin e.property) := by
    funext A
    exact (faceColors_sorted color e A).symm
  rw [h]

/-- The local indicator for one coordinate of a prescribed palette pattern. -/
def colorFactor (color : Finset (Fin n) → C) (t : Face q (Fin r) → C)
    (A : Face q (Fin r)) (x : Fin r → Fin n) : ℝ :=
  matchIndicator (faceColors color x) t A

theorem colorFactor_mem_Icc (color : Finset (Fin n) → C)
    (t : Face q (Fin r) → C) (A : Face q (Fin r)) (x : Fin r → Fin n) :
    colorFactor color t A x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold colorFactor matchIndicator
  split_ifs <;> norm_num

theorem colorFactor_congr (color : Finset (Fin n) → C)
    (t : Face q (Fin r) → C) (A : Face q (Fin r))
    {x y : Fin r → Fin n} (h : ∀ i ∈ A.val, x i = y i) :
    colorFactor color t A x = colorFactor color t A y := by
  unfold colorFactor matchIndicator
  rw [faceColors_congr color A h]

theorem face_not_subset_of_ne {A B : Face q (Fin r)} (h : A ≠ B) :
    ¬ A.val ⊆ B.val := by
  intro hsub
  apply h
  exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [A.property, B.property]))

/-- Original test factors, observed colors, and unreplaced colors. -/
abbrev FactorIndex (S : TestSystem r) (I T : Finset (Face q (Fin r))) :=
  S ⊕ (I ⊕ T)

def factorScope (σ : Equiv.Perm (Fin r)) (S : TestSystem r)
    (I T : Finset (Face q (Fin r))) : FactorIndex S I T → Finset (Fin r)
  | .inl U => PermutedTests.permutedScope σ U.val
  | .inr (.inl A) => A.val.val
  | .inr (.inr A) => A.val.val

def factorFunction (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n)) (color : Finset (Fin n) → C)
    (t : Face q (Fin r) → C) (I T : Finset (Face q (Fin r))) :
    FactorIndex S I T → (Fin r → Fin n) → ℝ
  | .inl U => PermutedTests.testFactorOnTuple σ Q U
  | .inr (.inl A) => colorFactor color t A.val
  | .inr (.inr A) => colorFactor color t A.val

theorem factorFunction_mem_Icc (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n)) (color : Finset (Fin n) → C)
    (t : Face q (Fin r) → C) (I T : Finset (Face q (Fin r)))
    (j : FactorIndex S I T) (x : Fin r → Fin n) :
    factorFunction σ Q color t I T j x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases j with U | (A | A)
  · exact PermutedTests.testFactorOnTuple_mem_Icc σ Q U x
  · exact colorFactor_mem_Icc color t A.val x
  · exact colorFactor_mem_Icc color t A.val x

theorem factorFunction_congr (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n)) (color : Finset (Fin n) → C)
    (t : Face q (Fin r) → C) (I T : Finset (Face q (Fin r)))
    (j : FactorIndex S I T) {x y : Fin r → Fin n}
    (h : ∀ i ∈ factorScope σ S I T j, x i = y i) :
    factorFunction σ Q color t I T j x = factorFunction σ Q color t I T j y := by
  rcases j with U | (A | A)
  · exact PermutedTests.testFactorOnTuple_congr σ Q U h
  · exact colorFactor_congr color t A.val h
  · exact colorFactor_congr color t A.val h

theorem factorScope_not_contains (σ : Equiv.Perm (Fin r)) (S : TestSystem r)
    (I T : Finset (Face q (Fin r))) (A : Face q (Fin r))
    (hS : ∀ U : S, ¬ A.val ⊆ PermutedTests.permutedScope σ U.val)
    (hA : A ∉ I) (hT : T ⊆ Iᶜ.erase A) (j : FactorIndex S I T) :
    ¬ A.val ⊆ factorScope σ S I T j := by
  rcases j with U | (B | B)
  · exact hS U
  · apply face_not_subset_of_ne
    intro hAB
    exact hA (hAB.symm ▸ B.property)
  · exact face_not_subset_of_ne (Finset.mem_erase.mp (hT B.property)).1.symm

theorem prod_factorFunction (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n)) (color : Finset (Fin n) → C)
    (t : Face q (Fin r) → C) (I T : Finset (Face q (Fin r))) (x : Fin r → Fin n) :
    (∏ j : FactorIndex S I T, factorFunction σ Q color t I T j x) =
      (∏ U : S, PermutedTests.testFactorOnTuple σ Q U x) *
        (∏ A ∈ I, matchIndicator (faceColors color x) t A) *
          ∏ A ∈ T, matchIndicator (faceColors color x) t A := by
  simp only [FactorIndex, Fintype.prod_sum_type, factorFunction, colorFactor,
    Finset.prod_coe_sort, mul_assoc]

end
end GeneralUniformTuran.FinitePalette.ScopedPatterns
