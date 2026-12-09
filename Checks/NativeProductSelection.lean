module

import GeneralUniformTuran.NativeProductSelection

/-!
# Expanded checks for genuine native product selection

The candidate size and positive probability are fixed before any native
partition or label alphabet. All permitted inputs receive the actual future
product bound, and every selected edge is sorted in the ambient candidate
order. No whole-copy success hypothesis is supplied to these checks.
-/

open GeneralUniformTuran UniformTuran UniformTuran.Regularity
open UniformTuran.Probability
open PositionPartiteModel AddressFaceProduct AddressSamplingBridge
open NativeAddressAvoidance NativeSelectedEmbedding AuxiliaryProduct
open ProductExposure
open scoped Classical

noncomputable section

/-- The selected injection is arbitrary; the edge coordinates used by the
kernel and the cleanup both use the same sorted image edge. -/
example {r n N : ℕ} (F : UHypergraph r (Fin n))
    (f : Fin n ↪ Fin N) (e : EdgeAlphabet F) :
    GlobalFaceProduct.edgeEnumeration (allEdges r N)
      (fullEdge (RSubset.map f ⟨e.val, F.uniform e.val e.property⟩)) =
        edgeOrder (selectedEdge F f e) :=
  edgeEnumeration_fullEdge_selected F f e

/-- The completion estimate concerns every allowed input mask and every
actual candidate edge, without auxiliary colors or a covering layering. -/
example {r N t height : ℕ} {a : ℕ → ℕ} {W : Type*}
    [Fintype W] [DecidableEq W] [Nonempty W]
    [∀ A : ActualFace r N, Nonempty (ActualCell t a A)]
    (P : LabelSystem (fun _ : Fin t => W) a height) (hh : r - 1 ≤ height)
    {ε μ d η : ℝ} {M T : ℕ} {S : TestFamily r} {H : UHypergraph r (Fin t × W)}
    (hreg : P.LowRegular ε) (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hμsmall : μ ≤ 1 / 100)
    (ha : ∀ k, 2 ≤ k → k ≤ height → 0 < a k)
    (hcount : ε ≤ AddressCounting.uniformTolerance a M height μ)
    (hrM : r ≤ M) (hr : 2 ≤ r) (hT : 0 < T) (ht : t ≤ T)
    (hlabels : ∀ k, 2 ≤ k → k ≤ r - 1 → a k ≤ T)
    (hH : Dense S d η H) (hd : d ∈ Set.Icc (0 : ℝ) 1) (hrt : r ≤ t)
    (hlarge : (r : ℝ)^2 / t ≤ d / 32)
    (hη : η ≤ d * AddressDensityBounds.fraction T r (r - 1) / 16) :
    ∀ I ∈ permutedInputMasks S, ∀ e : RSubset r N,
      ∀ input : Old (β := fun A => ActualCell t a (edgeFace e A)) I,
        0 < (oldLaw (fun A => actualLaw r N t a (edgeFace e A)) I).weight input →
          d / 4 ≤ (futureLaw (fun A => actualLaw r N t a (edgeFace e A)) I).prob
            (fun heads => actualKernels (allEdges r N) hr (nativeGood P hh H d)
              (fullEdge e) (assemble I input heads)) :=
  native_allSupportedCompletions N P hh hreg hε hμ hμsmall ha hcount hrM hr
    hT ht hlabels hH hd hrt hlarge hη

/-- The positive whole-copy event is derived from face layering and
native regularity and density. Its constants precede every partition and
host parameter, and its event is the one read by the cleanup theorem. -/
example {r n : ℕ} (S : TestFamily r) (F : UHypergraph r (Fin n))
    (hF : FaceLayered S F) (hr : 2 ≤ r) (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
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
            ∃ f : Fin n ↪ Fin N, selectedKernelSuccess P F H hr d x f) :=
  exists_native_product_selection S F hF hr d hd hd₁

#print axioms GeneralUniformTuran.AuxiliaryProduct.edgeEnumeration_fullEdge_selected
#print axioms GeneralUniformTuran.AuxiliaryProduct.selectedKernelSuccess_iff_actual_events
#print axioms GeneralUniformTuran.AuxiliaryProduct.native_allSupportedCompletions
#print axioms GeneralUniformTuran.AuxiliaryProduct.exists_native_product_selection

end
