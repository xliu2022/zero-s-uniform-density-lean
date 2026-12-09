module

import GeneralUniformTuran.SurveyDensityBridge
import GeneralUniformTuran.FaceLayered
import GeneralUniformTuran.FinitePalette
import GeneralUniformTuran.NoHeads
import GeneralUniformTuran.TruncationPlateau
import Mathlib.Data.List.Nodup

/-!
# Expanded statement checks

These examples expose the quantifiers and conclusions of the proved
density bridge and greedy lemma. They do not assert the main zero-density
characterization. In particular, palette admission below concludes a
coloring of actual variables, not the existence of a copy in a dense host.
-/

open scoped Classical
open GeneralUniformTuran UniformTuran

noncomputable section

/-- Relation systems have different index types, but quantify over the
same collection of finite-host inequalities. Neither error positivity nor
properness of the tested faces is being inserted. -/
example {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Finset (Fin r))) (d eta : ℝ) (H : UHypergraph r V) :
    (∀ G : (I : Finset (Fin r)) → Finset (I → V),
      d * (testTupleSet S G).card - eta * (Fintype.card V : ℝ) ^ r ≤
        (testEdgeTupleSet S H G).card) ↔
    (∀ Q : (I : S) → Finset (I.val → V),
      d * (TestSystem.domain S Q).card - eta * (Fintype.card V : ℝ) ^ r ≤
        (TestSystem.edgeDomain H S Q).card) := by
  exact SurveyDensityBridge.sDense_iff_dense S d eta H

/-- The admissible supremum really is the survey's supremum over actual
finite free hypergraphs, with both asymptotic quantifiers retained. -/
example {r : ℕ} (S : TestFamily r) (family : ForbiddenFamily r) :
    sTuranDensity S family =
      sSup {d : ℝ | d ∈ Set.Icc 0 1 ∧
        ∀ eta : ℝ, 0 < eta → ∀ n0 : ℕ,
          ∃ n : ℕ, n0 ≤ n ∧ ∃ H : UHypergraph r (Fin n),
            FamilyFree family H ∧
              ∀ Q : (I : S) → Finset (I.val → Fin n),
                d * (TestSystem.domain S Q).card - eta * (n : ℝ) ^ r ≤
                  (TestSystem.edgeDomain H S Q).card} := by
  simpa only [GeneralUniformTuran.density, GeneralUniformTuran.Admissible,
    GeneralUniformTuran.Dense, Fintype.card_fin] using
    SurveyDensityBridge.sTuranDensity_eq_density S family

/-- Quantitative positivity supplies an actual coloring. No universal
palette, host density, or target admission is assumed. -/
example {C V E Θ L K : Type*} [Fintype C] [Fintype K]
    {coordType : C → Θ} {varType : V → Θ}
    {labelType : L → Θ} {colorType : K → Θ}
    {masks : Set (Finset C)} (A : TypedArray (E := E) coordType varType)
    (w : A.Layering labelType masks) (P : TypedPalette coordType colorType)
    (hcolors : ∀ θ : Θ, ∃ c : K, colorType c = θ)
    (hcompletion : ∃ δ : ℝ, 0 < δ ∧ ∀ I ∈ masks,
      ∀ a : TypedInput coordType colorType I,
        δ ≤ (P.allowedCompletions a).card / (a.completions.card : ℝ)) :
    ∃ χ : V → K, (∀ v, colorType (χ v) = varType v) ∧
      ∀ e : E, (fun i => χ (A.row e i)) ∈ P.allowed := by
  have hP : P.HasPositiveCompletion masks :=
    (P.hasPositiveCompletion_iff_uniform_fraction masks hcolors).mpr hcompletion
  exact w.admits P hP hcolors

/-- In the hypergraph application the resulting coloring is on actual
faces, so shared faces cannot receive different colors in different edges. -/
example {r n : ℕ} {S : TestFamily r} {F : UHypergraph r (Fin n)}
    (hF : LayeredInOrder S F) {K : Type*} {colorType : K → Fin r}
    (P : TypedPalette (@coordinateArity r) colorType)
    (hcolors : ∀ q : Fin r, ∃ c : K, colorType c = q)
    (hcompletion : ∀ I ∈ permutedInputMasks S, ∀ a : ProperCoordinate r → K,
      (∀ A, colorType (a A) = coordinateArity A) →
        ∃ b ∈ P.allowed, ∀ A ∈ I, b A = a A) :
    ∃ χ : ActualFace r n → K,
      (∀ A, colorType (χ A) = actualFaceArity A) ∧
      ∀ e : {e // e ∈ F.edges}, (fun A => χ (orderedFace F e A)) ∈ P.allowed := by
  exact hF.admits P hcompletion hcolors

/-- Equal complete row patterns are processed at the same stage and
therefore receive the same mask, even when the actual rows differ. -/
example {C V E Θ L : Type*} {coordType : C → Θ} {varType : V → Θ}
    {labelType : L → Θ} {masks : Set (Finset C)}
    {A : TypedArray (E := E) coordType varType}
    (w : A.Layering labelType masks) (e f : E)
    (h : w.labeling.pattern e = w.labeling.pattern f) :
    w.stageFor e = w.stageFor f := by
  apply List.inj_on_of_nodup_map w.distinct (w.stageFor_mem e) (w.stageFor_mem f)
  rw [w.stageFor_pattern e, w.stageFor_pattern f, h]

/-- The ambient numeric alphabet causes no infinite-label requirement:
only finitely many labels occur on the finite actual-face carrier. -/
example {r n : ℕ} (label : ActualFace r n → Fin r × ℕ) :
    (Set.range label).Finite := Set.finite_range label

/-- The mask convention is the image convention from the manuscript:
a position A is an input after σ exactly when σ⁻¹ A was an input before. -/
example {r : ℕ} (σ : Equiv.Perm (Fin r)) (S : TestFamily r)
    (A : ProperCoordinate r) :
    A ∈ faceInputMask (permuteTests σ S) ↔
      Downset S (permuteCoordinate σ.symm A.val) := by
  rw [mem_faceInputMask]
  simpa only [permuteCoordinate_apply_symm] using
    downset_permute_iff σ S (permuteCoordinate σ.symm A.val)

/-- Empty heads make the structural condition true for every hypergraph.
This check deliberately makes no assertion about its Turán density. -/
example {r n : ℕ} (S : TestFamily r) (F : UHypergraph r (Fin n))
    (h : headCoordinates S = ∅) : FaceLayered S F := by
  apply faceLayered_of_no_heads S F
  intro A
  exact (headCoordinates_eq_empty_iff S).mp h A.val A.property

/-- Edgeless hypergraphs have the empty pattern list for every test family.
Thus the nonempty-edge hypothesis of the target belongs to the density
theorem, not to the definition of the structural certificate. -/
example (r n : ℕ) (S : TestFamily r) :
    LayeredInOrder S (UHypergraph.empty r (Fin n)) := by
  refine ⟨{
    labeling := {
      label := fun A => (actualFaceArity A, 0)
      wellTyped := fun _ => rfl }
    stages := []
    distinct := by simp
    covers := ?_
    occurs := ?_
    fresh := trivial
  }⟩
  · intro e
    exact False.elim ((Finset.notMem_empty e.val) e.property)
  · intro s hs
    exact False.elim (List.not_mem_nil hs)

/-- The completed degenerate subcase, with coverage expressed directly in
terms of finite coordinate subsets. This is a genuine zero-density result,
unlike the purely structural empty-head example above. -/
example {r n : ℕ} (hr : 2 ≤ r) (S : TestFamily r)
    (F : UHypergraph r (Fin n)) (hF : F.edges.Nonempty)
    (hcover : ∀ A : Finset (Fin r), A.Nonempty → A.card < r →
      ∃ T ∈ S, A ⊆ T) :
    GeneralUniformTuran.density S ({⟨n, F⟩} : ForbiddenFamily r) = 0 ∧
      FaceLayered S F := by
  have hheads : headCoordinates S = ∅ := by
    apply (headCoordinates_eq_empty_iff S).mpr
    intro A hA
    exact Or.inr (hcover A hA.1 ((isProperFace_iff_nonempty_card_lt A).mp hA).2)
  have hzero := NoHeads.single_density_zero hr S hheads F hF
  exact ⟨hzero, (NoHeads.characterization hr S hheads F hF).mp hzero⟩

/-- Infinite ambient color alphabets are permitted: the plateau counts
only colors realized on the finite variable set. -/
example {V : Type*} [Fintype V] [Nonempty V] {M : ℕ}
    (color : Fin (M + 1) → V → ℕ) (trunc : Fin M → ℕ → ℕ)
    (hcompat : ∀ s v, trunc s (color s.succ v) = color s.castSucc v)
    (hsize : Fintype.card V ≤ M) :
    ∃ s : Fin M,
      TruncationPlateau.imageCard (color s.succ) ≤ s.val + 1 ∧
      ∀ u v, color s.succ u = color s.succ v ↔ color s.castSucc u = color s.castSucc v := by
  obtain ⟨s, _, hbound, hkernel⟩ :=
    TruncationPlateau.exists_kernel_plateau_fin (fun _ => ℕ) color trunc hcompat hsize
  exact ⟨s, hbound, hkernel⟩

end
