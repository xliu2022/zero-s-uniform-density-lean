module

public import GeneralUniformTuran.MixedRankHost
public import GeneralUniformTuran.MixedRankAveraging
public import GeneralUniformTuran.Palettes.PermutedTests

/-!
# From mixed-rank completion discrepancy to actual host density

The finite coordinate carrier consists of all proper nonempty faces, not one
fixed face rank. Whole-function telescoping replaces each free face color by
its conditional average. The native test-domain counts are split into their
actual relative-order classes and recombined, with loss `r!` times the number
of proper face coordinates. The discrepancy remains an explicit hypothesis
here; the random-slice argument must establish it for an actual coloring.
-/

@[expose] public section

namespace GeneralUniformTuran.MixedRankCounting

open UniformTuran FinitePalette FinitePalette.PermutedTests
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

local instance properDecidableEq (r : ℕ) : DecidableEq (ProperCoordinate r) :=
  fun a b => Classical.propDecidable (a = b)

variable {r n : ℕ} {C : Type*} [Fintype C] [Nonempty C]

/-- The actual original test indicators in one relative-order chamber. -/
def orderWeight (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n)) (e : RSubset r n) : ℝ :=
  ∏ U : S, testFactorOnTuple σ Q U (e.val.orderEmbOfFin e.property)

theorem orderWeight_nonneg (σ : Equiv.Perm (Fin r)) {S : TestSystem r}
    (Q : TestSystem.Relations S (Fin n)) (e : RSubset r n) :
    0 ≤ orderWeight σ Q e :=
  Finset.prod_nonneg fun U _ => (testFactorOnTuple_mem_Icc σ Q U _).1

/-- The color-independent accumulated loss over every order and face. -/
def errorConstant (r : ℕ) : ℕ :=
  r.factorial * Fintype.card (ProperCoordinate r)

/-- Whole-completion discrepancies for the actual physical face coloring. -/
def CompletionDiscrepancy (P : FinitePalette (ProperCoordinate r) C)
    (S : TestSystem r) (w : C → ℝ) (color : Finset (Fin n) → C) (ζ : ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) (Q : TestSystem.Relations S (Fin n))
    (K : Finset (ProperCoordinate r)) (A : ProperCoordinate r),
    A ∈ K → A ∉ faceInputMask (permuteTests σ S) →
    |∑ e : RSubset r n, orderWeight σ Q e *
      (conditionalValue P w K (MixedRankHost.pattern color (e.val.orderEmbOfFin e.property)) -
        ∑ c, w c * conditionalValue P w K
          (Function.update (MixedRankHost.pattern color (e.val.orderEmbOfFin e.property)) A c))| ≤
      ζ * (n : ℝ) ^ r

/-- The exact edge-acceptance lower bound in one relative-order chamber. -/
theorem order_class_lower_bound (P : FinitePalette (ProperCoordinate r) C)
    (S : TestSystem r) (w : C → ℝ) (color : Finset (Fin n) → C)
    {d ζ : ℝ} (hζ : 0 ≤ ζ)
    (hdisc : CompletionDiscrepancy P S w color ζ)
    (hd : ∀ σ : Equiv.Perm (Fin r), ∀ a : ProperCoordinate r → C,
      d ≤ conditionalValue P w (faceInputMask (permuteTests σ S)) a)
    (σ : Equiv.Perm (Fin r)) (Q : TestSystem.Relations S (Fin n)) :
    d * (∑ e : RSubset r n, orderWeight σ Q e) -
      (Fintype.card (ProperCoordinate r) : ℝ) * ζ * (n : ℝ) ^ r ≤
      ∑ e : RSubset r n, orderWeight σ Q e *
        (if e.val ∈ (MixedRankHost.graph P color).edges then (1 : ℝ) else 0) := by
  let I := faceInputMask (permuteTests σ S)
  let colors (e : RSubset r n) : ProperCoordinate r → C :=
    MixedRankHost.pattern color (e.val.orderEmbOfFin e.property)
  have hcount := ConditionalCompletion.acceptance_lower_bound (Ω := RSubset r n) P w I
    (d := d) (ε := ζ * (n : ℝ) ^ r)
    (orderWeight σ Q) colors (orderWeight_nonneg σ Q)
    (fun e => hd σ (colors e))
    (fun K A hAK hAI => hdisc σ Q K A hAK hAI)
  have hcard : (Iᶜ.card : ℝ) ≤ (Fintype.card (ProperCoordinate r) : ℝ) := by
    exact_mod_cast Finset.card_le_univ Iᶜ
  have hbudget : (Iᶜ.card : ℝ) * (ζ * (n : ℝ) ^ r) ≤
      (Fintype.card (ProperCoordinate r) : ℝ) * ζ * (n : ℝ) ^ r := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hζ (by positivity))
  have hfinal := (sub_le_sub_left hbudget
    (d * (∑ e : RSubset r n, orderWeight σ Q e))).trans hcount
  convert hfinal using 1
  apply Finset.sum_congr rfl
  intro e _
  have hiff : e.val ∈ (MixedRankHost.graph P color).edges ↔ colors e ∈ P.tuples := by
    rw [MixedRankHost.mem_graph_of_card P color e.val e.property,
      MixedRankHost.edgeFaces_pattern]
  by_cases he : e.val ∈ (MixedRankHost.graph P color).edges
  · simp only [ite_eq_left he, ite_eq_left (hiff.mp he)]
  · have hc : colors e ∉ P.tuples := fun h => he (hiff.mpr h)
    simp only [ite_eq_right he, ite_eq_right hc]

/-- A genuine mixed-rank completion-discrepancy estimate implies the native
all-tests density condition for the actual palette graph. -/
theorem dense_of_completionDiscrepancy (P : FinitePalette (ProperCoordinate r) C)
    (S : TestSystem r) (w : C → ℝ) (color : Finset (Fin n) → C)
    {d ζ : ℝ} (hζ : 0 ≤ ζ)
    (hdisc : CompletionDiscrepancy P S w color ζ)
    (hd : ∀ σ : Equiv.Perm (Fin r), ∀ a : ProperCoordinate r → C,
      d ≤ conditionalValue P w (faceInputMask (permuteTests σ S)) a) :
    Dense S d ((errorConstant r : ℝ) * ζ) (MixedRankHost.graph P color) := by
  intro Q
  rw [PermutedTests.domain_card_eq_sum_prod, PermutedTests.edgeDomain_card_eq_sum_prod]
  simp only [Fintype.card_fin]
  change d *
      (∑ σ : Equiv.Perm (Fin r), ∑ e : RSubset r n, orderWeight σ Q e) -
        ((errorConstant r : ℝ) * ζ) * (n : ℝ) ^ r ≤
      ∑ σ : Equiv.Perm (Fin r), ∑ e : RSubset r n,
        orderWeight σ Q e *
          (if e.val ∈ (MixedRankHost.graph P color).edges then (1 : ℝ) else 0)
  calc
    _ = ∑ σ : Equiv.Perm (Fin r),
        (d * (∑ e : RSubset r n, orderWeight σ Q e) -
          (Fintype.card (ProperCoordinate r) : ℝ) * ζ * (n : ℝ) ^ r) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin,
        errorConstant, Nat.cast_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum (fun σ _ =>
      order_class_lower_bound P S w color hζ hdisc hd σ Q)

end

end GeneralUniformTuran.MixedRankCounting
