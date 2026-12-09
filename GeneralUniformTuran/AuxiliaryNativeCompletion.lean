/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.AuxiliaryCompletion
public import GeneralUniformTuran.AuxiliaryExposure
public import GeneralUniformTuran.AddressFaceProduct

/-!
# Native completion bounds on arbitrary auxiliary colored hosts

The genuine regular-address kernel satisfies the supported completion
hypothesis on every actual candidate edge of any auxiliary host. Each stage
may use a different permitted coordinate permutation. Native density
invariance supplies that permutation without changing any numerical bound.
-/

@[expose] public section

namespace GeneralUniformTuran.AuxiliaryProduct

open UniformTuran UniformTuran.Probability
open AddressFaceProduct AddressSamplingBridge ProductExposure
open scoped Classical

noncomputable section

variable {r t height : ℕ} {a : ℕ → ℕ}
variable {W L : Type*} [Fintype W] [DecidableEq W] [Nonempty W]

/-- The actual native kernel has the individual supported completion bounds
required by the auxiliary-host theorem. It is enough that each stage uses a
permitted mask; no whole-copy or head-independence certificate is assumed. -/
theorem native_supportedCompletions
    (K : FiniteColoredStructure (fun _ => Option L))
    (before : List (PatternStage (ProperCoordinate r) L))
    (P : Regularity.LabelSystem (fun _ : Fin t => W) a height) (hh : r - 1 ≤ height)
    {ε μ d η : ℝ} {M T : ℕ} {S : TestFamily r} {H : UHypergraph r (Fin t × W)}
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hμsmall : μ ≤ 1 / 100)
    (ha : ∀ k, 2 ≤ k → k ≤ height → 0 < a k)
    (hcount : ε ≤ Regularity.AddressCounting.uniformTolerance a M height μ)
    (hrM : r ≤ M) (hr : 2 ≤ r) (hT : 0 < T) (ht : t ≤ T)
    (hlabels : ∀ k, 2 ≤ k → k ≤ r - 1 → a k ≤ T)
    (hH : Dense S d η H) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hrt : r ≤ t)
    (hlarge : (r : ℝ)^2 / t ≤ d / 32)
    (hη : η ≤ d * Regularity.AddressDensityBounds.fraction T r (r - 1) / 16)
    (hmasks : ∀ s ∈ before, s.input ∈ permutedInputMasks S)
    [∀ A : ActualFace r K.size, Nonempty (ActualCell t a A)] :
    SupportedCompletions K before (actualLaw r K.size t a)
      (actualKernels (allEdges r K.size) hr (nativeGood P hh H d)) (d / 4) := by
  have htpos : 0 < t := lt_of_lt_of_le (by omega : 0 < r) hrt
  have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp htpos
  have : ∀ A : PositionAddresses.NumericFace r, Nonempty (Fin (a A.val.card)) :=
    fun A => Fin.pos_iff_nonempty.mp (ha A.val.card A.property.2.1
      (A.property.2.2.trans hh))
  intro s hs e _hmatch input _hsupport
  obtain ⟨σ, hσ⟩ := hmasks s hs
  exact actual_edge_completion_lower (allEdges r K.size) P hh
    hreg hε hμ hμsmall ha hcount hrM hr hT ht hlabels
    (nativeDense_permute σ hH) hd hrt hlarge hη (fullEdge e) s.input hσ input

/-- Fresh stages automatically supply the permitted masks for every prefix. -/
theorem native_supportedCompletions_of_fresh
    (K : FiniteColoredStructure (fun _ => Option L))
    {coordType : ProperCoordinate r → Fin r} {labelType : L → Fin r}
    {seen : Set L} {stages before : List (PatternStage (ProperCoordinate r) L)}
    (P : Regularity.LabelSystem (fun _ : Fin t => W) a height) (hh : r - 1 ≤ height)
    {ε μ d η : ℝ} {M T : ℕ} {S : TestFamily r} {H : UHypergraph r (Fin t × W)}
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hμsmall : μ ≤ 1 / 100)
    (ha : ∀ k, 2 ≤ k → k ≤ height → 0 < a k)
    (hcount : ε ≤ Regularity.AddressCounting.uniformTolerance a M height μ)
    (hrM : r ≤ M) (hr : 2 ≤ r) (hT : 0 < T) (ht : t ≤ T)
    (hlabels : ∀ k, 2 ≤ k → k ≤ r - 1 → a k ≤ T)
    (hH : Dense S d η H) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hrt : r ≤ t)
    (hlarge : (r : ℝ)^2 / t ≤ d / 32)
    (hη : η ≤ d * Regularity.AddressDensityBounds.fraction T r (r - 1) / 16)
    (hfresh : FreshSequence coordType labelType (permutedInputMasks S) seen stages)
    (hbefore : before ⊆ stages)
    [∀ A : ActualFace r K.size, Nonempty (ActualCell t a A)] :
    SupportedCompletions K before (actualLaw r K.size t a)
      (actualKernels (allEdges r K.size) hr (nativeGood P hh H d)) (d / 4) :=
  native_supportedCompletions K before P hh hreg hε hμ hμsmall ha hcount hrM hr
    hT ht hlabels hH hd hrt hlarge hη
    (fun _ hs => stage_input_mem hfresh (hbefore hs))

end

end GeneralUniformTuran.AuxiliaryProduct
