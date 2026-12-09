/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.AuxiliaryPatterns
public import GeneralUniformTuran.LayeredProductEmbedding
public import GeneralUniformTuran.NativeSelectedEmbedding

/-!
# Genuine native product selection from face layering

The actual candidate edge is enumerated in its target order even when the
selected vertex injection is not increasing. Hence success of the full-edge
native kernels is exactly the event used in global regular-address cleanup.
-/

@[expose] public section

namespace GeneralUniformTuran.AuxiliaryProduct

open UniformTuran UniformTuran.Probability UniformTuran.Regularity
open PositionPartiteModel AddressFaceProduct AddressSamplingBridge
open NativeAddressAvoidance NativeSelectedEmbedding
open scoped Classical

noncomputable section

variable {r n N t : ℕ} {a : ℕ → ℕ}

/-- Sorting the actual image edge is the candidate enumeration used by native
cleanup; the original injection need not preserve the vertex order. -/
theorem edgeEnumeration_fullEdge_selected (F : UHypergraph r (Fin n))
    (f : Fin n ↪ Fin N) (e : EdgeAlphabet F) :
    GlobalFaceProduct.edgeEnumeration (allEdges r N)
      (fullEdge (RSubset.map f ⟨e.val, F.uniform e.val e.property⟩)) =
        edgeOrder (selectedEdge F f e) := rfl

section Events

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The local kernels on the complete actual candidate graph reproduce
exactly the selected-kernel event used by native cleanup. -/
theorem selectedKernelSuccess_iff_actual_events
    (P : LabelSystem (fun _ : Fin t => W) a (r - 1))
    (F : UHypergraph r (Fin n)) (H : UHypergraph r (Σ _ : Fin t, W))
    (hr : 2 ≤ r) (d : ℝ) (x : GlobalFaceProduct.GlobalValues r N t a)
    (f : Fin n ↪ Fin N) :
    selectedKernelSuccess P F H hr d x f ↔
      ∀ e : EdgeAlphabet F, LayeredProductModel.edgeEvent (allEdges r N)
        (actualKernels (allEdges r N) hr
          (nativeGood P le_rfl (H.map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding) d))
        (fullEdge (RSubset.map f ⟨e.val, F.uniform e.val e.property⟩)) x := by
  unfold selectedKernelSuccess
  apply forall_congr'
  intro e
  simpa only [edgeEnumeration_fullEdge_selected] using
    (GlobalFaceProduct.edgeEvent_eq_localOutcome (allEdges r N) hr
      (nativeGood P le_rfl (H.map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding) d)
      (fullEdge (RSubset.map f ⟨e.val, F.uniform e.val e.property⟩)) x).symm

end Events

section Completion

variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
variable {height : ℕ}

/-- Every permitted input mask has the native `d / 4` completion bound on
every actual candidate edge, independently of an auxiliary coloring. -/
theorem native_allSupportedCompletions (N : ℕ)
    (P : LabelSystem (fun _ : Fin t => W) a height) (hh : r - 1 ≤ height)
    {ε μ d η : ℝ} {M T : ℕ} {S : TestFamily r} {H : UHypergraph r (Fin t × W)}
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hμsmall : μ ≤ 1 / 100)
    (ha : ∀ k, 2 ≤ k → k ≤ height → 0 < a k)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M height μ)
    (hrM : r ≤ M) (hr : 2 ≤ r) (hT : 0 < T) (ht : t ≤ T)
    (hlabels : ∀ k, 2 ≤ k → k ≤ r - 1 → a k ≤ T)
    (hH : Dense S d η H) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hrt : r ≤ t)
    (hlarge : (r : ℝ)^2 / t ≤ d / 32)
    (hη : η ≤ d * AddressDensityBounds.fraction T r (r - 1) / 16)
    [∀ A : ActualFace r N, Nonempty (ActualCell t a A)] :
    AllSupportedCompletions S (actualLaw r N t a)
      (actualKernels (allEdges r N) hr (nativeGood P hh H d)) (d / 4) := by
  have htpos : 0 < t := lt_of_lt_of_le (by omega : 0 < r) hrt
  have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp htpos
  have : ∀ A : PositionAddresses.NumericFace r, Nonempty (Fin (a A.val.card)) :=
    fun A => Fin.pos_iff_nonempty.mp (ha A.val.card A.property.2.1
      (A.property.2.2.trans hh))
  intro I hI e input _hsupport
  obtain ⟨σ, hσ⟩ := hI
  exact actual_edge_completion_lower (allEdges r N) P hh
    hreg hε hμ hμsmall ha hcount hrM hr hT ht hlabels
    (nativeDense_permute σ hH) hd hrt hlarge hη (fullEdge e) I hσ input

end Completion

/-- Face layering fixes a candidate size and a positive success bound before
the native alphabets, regular partition, host, or numerical parameters are
chosen. The selection probability is proved from actual native completion. -/
theorem exists_native_product_selection (S : TestFamily r)
    (F : UHypergraph r (Fin n)) (hF : FaceLayered S F)
    (hr : 2 ≤ r) (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ N : ℕ, ∃ α : ℝ, 0 < α ∧
      ∀ (t : ℕ) (a : ℕ → ℕ) (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W]
        (P : LabelSystem (fun _ : Fin t => W) a (r - 1))
        (H : UHypergraph r (Σ _ : Fin t, W))
        {ε μ η : ℝ} {M T : ℕ}
        (_hreg : P.LowRegular ε) (_hε : 0 ≤ ε) (_hμ : 0 ≤ μ) (_hμsmall : μ ≤ 1 / 100)
        (ha : ∀ k, 2 ≤ k → k ≤ r - 1 → 0 < a k)
        (_hcount : ε ≤ AddressCounting.uniformTolerance a M (r - 1) μ)
        (_hrM : r ≤ M) (_hT : 0 < T) (_ht : t ≤ T)
        (_hlabels : ∀ k, 2 ≤ k → k ≤ r - 1 → a k ≤ T)
        (_hH : Dense S d η (H.map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding))
        (htpos : 0 < t) (_hrt : r ≤ t)
        (_hlarge : (r : ℝ)^2 / t ≤ d / 32)
        (_hη : η ≤ d * AddressDensityBounds.fraction T r (r - 1) / 16),
        α ≤ (GlobalFaceProduct.productLaw htpos ha).prob
          (fun x : GlobalFaceProduct.GlobalValues r N t a =>
            ∃ f : Fin n ↪ Fin N, selectedKernelSuccess P F H hr d x f) := by
  obtain ⟨N, α, hα, hN⟩ := exists_faceLayered_product_bound S F hF (d / 4)
    (by positivity) (by linarith)
  refine ⟨N, α, hα, ?_⟩
  intro t a W _ _ _ P H ε μ η M T hreg hε hμ hμsmall ha hcount hrM hT ht
    hlabels hH htpos hrt hlarge hη
  have : ∀ A : ActualFace r N, Nonempty (ActualCell t a A) :=
    actualCell_nonempty htpos (fun k hk hk' => ha k hk (by omega))
  let kernel := actualKernels (allEdges r N) hr
    (nativeGood P le_rfl (H.map (Equiv.sigmaEquivProd (Fin t) W).toEmbedding) d)
  have hcomplete : AllSupportedCompletions S (actualLaw r N t a) kernel (d / 4) :=
    native_allSupportedCompletions N P le_rfl hreg hε hμ hμsmall ha hcount hrM hr
      hT ht hlabels hH ⟨hd.le, hd₁⟩ hrt hlarge hη
  have hprob := hN (ActualCell t a) (actualLaw r N t a) kernel hcomplete
  rw [GlobalFaceProduct.productLaw_eq_pi]
  refine hprob.trans ((FinLaw.pi (actualLaw r N t a)).prob_mono ?_)
  rintro x ⟨f, hf⟩
  exact ⟨f, (selectedKernelSuccess_iff_actual_events P F H hr d x f).mpr hf⟩

end

end GeneralUniformTuran.AuxiliaryProduct
