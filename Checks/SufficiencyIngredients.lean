module

import GeneralUniformTuran.SelectorDHJ
import GeneralUniformTuran.ConsecutiveSelector
import GeneralUniformTuran.HeadShadowGenerator
import GeneralUniformTuran.LayeredProductModel
import GeneralUniformTuran.HostCompletionRepair
import GeneralUniformTuran.DensityRestriction

/-!
# Expanded checks for the sufficiency ingredients

The probability-space quantifiers, actual face variables, actual host density,
adaptive witness, and vertex-deletion error are displayed independently here.
These are ingredients of sufficiency, not a proof of its still missing colored
Ramsey selection and regular-host assembly.
-/

open GeneralUniformTuran UniformTuran UniformTuran.Probability
open scoped BigOperators Classical

noncomputable section

example (A : Type) [Fintype A] [Nonempty A] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Type} [Fintype Ω] (μ : FinLaw Ω)
        (W : Ω → Finset (Fin m → A)),
        (∀ w, ρ ≤ μ.prob (fun ω => w ∈ W ω)) →
        ∃ l : Combinatorics.Line A (Fin m),
          δ ≤ μ.prob (fun ω => ∀ a : A, l a ∈ W ω) :=
  SelectorDHJ.exists_uniform_line_bound A hρ

example {r n : ℕ} (F : UHypergraph r (Fin n)) (S : TestFamily r)
    {L : Type} (color : ActualFace r n → L)
    (s : PatternStage (ProperCoordinate r) L) {seen : Set L}
    (hinput : s.input = faceInputMask S) (hfresh : s.IsFresh seen)
    (hpattern : ∀ e : {e // e ∈ F.edges}, ∀ A,
      color (orderedFace F e A) = s.pattern A)
    {Cell : ActualFace r n → Type} [∀ A, Fintype (Cell A)]
    (μ : (A : ActualFace r n) → FinLaw (Cell A))
    (rule : (e : {e // e ∈ F.edges}) →
      ((A : (Finset.univ \ s.input).image (orderedFace F e)) → Cell A.val) → Bool)
    (v : Fin n) :
    (FinLaw.pi μ).Independent (fun i : Fin r => fun x =>
      fun e : HeadShadowGeometry.positionClass F v i.val =>
        rule e.val (fun A => x A.val)) :=
  HeadShadowGenerator.independent_position_classes_of_fresh_pattern
    F S color s hinput hfresh hpattern μ rule v

example {ι : Type} [Fintype ι] [DecidableEq ι]
    {Cell : ι → Type} [∀ i, Fintype (Cell i)] {W : Type}
    (μ : (i : ι) → FinLaw (Cell i)) (S : Finset ι)
    (good : W → ((i : S) → Cell i.val) → Prop)
    (continues : W → ((i : S) → Cell i.val) →
      ((i : {i : ι // i ∉ S}) → Cell i.val) → Prop)
    {α δ : ℝ} (hδ : 0 ≤ δ)
    (hold : α ≤ (FinLaw.pi (fun i : S => μ i.val)).prob
      (fun old => ∃ w, good w old))
    (hcontinue : ∀ old,
      0 < (FinLaw.pi (fun i : S => μ i.val)).weight old → ∀ w, good w old →
      δ ≤ (FinLaw.pi (fun i : {i : ι // i ∉ S} => μ i.val)).prob (continues w old)) :
    α * δ ≤ (FinLaw.pi μ).prob (fun x => ∃ w,
      good w (fun i : S => x i.val) ∧
      continues w (fun i : S => x i.val) (fun i : {i : ι // i ∉ S} => x i.val)) :=
  ProductExposure.prob_exists_continuation_ge_mul μ S good continues α δ hδ hold hcontinue

example {r : ℕ} {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {S : TestSystem r} {H : UHypergraph r W}
    {d η η' : ℝ} (hH : Dense S d η H) (hd : 0 ≤ d) (f : V ↪ W)
    (herror : η * (Fintype.card W : ℝ) ^ r +
      r * (Fintype.card W - Fintype.card V : ℝ) * (Fintype.card W : ℝ) ^ (r - 1) ≤
        η' * (Fintype.card V : ℝ) ^ r) :
    ∀ Q : TestSystem.Relations S V,
      d * (TestSystem.domain S Q).card - η' * (Fintype.card V : ℝ) ^ r ≤
        (TestSystem.edgeDomain (H.induced f) S Q).card :=
  DensityRestriction.dense_induced_of_vertex_loss hH hd f herror

example {Ω : Type} [Fintype Ω] [Nonempty Ω] (w value : Ω → ℝ)
    {b ε d : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 100)
    (hd : 0 ≤ d) (hvalue : ∀ ω, value ω ∈ Set.Icc (0 : ℝ) 1)
    (hlo : ∀ ω, (1 - ε) * b ≤ w ω)
    (hhi : ∀ ω, w ω ≤ (1 + ε) * b)
    (hweighted : (7 * d / 8) * (∑ ω, w ω) ≤ ∑ ω, w ω * value ω) :
    d / 4 ≤ (FinLaw.uniform Ω).prob (fun ω => d / 2 ≤ value ω) :=
  HostCompletionRepair.good_address_probability w value hb hε hεsmall hd hvalue hlo hhi
    hweighted

example {Ω J W : Type} [Fintype Ω] [Fintype J]
    (μ : FinLaw Ω) (works : Ω → W → Prop) (bad : J → Ω → Prop)
    {α : ℝ} (hsuccess : α ≤ μ.prob (fun ω => ∃ w, works ω w))
    (hbad : (∑ j, μ.prob (bad j)) < α) :
    ∃ ω w, 0 < μ.weight ω ∧ works ω w ∧ ∀ j, ¬ bad j ω :=
  HostCompletionRepair.exists_supported_adaptive_witness μ works bad hsuccess hbad

end
