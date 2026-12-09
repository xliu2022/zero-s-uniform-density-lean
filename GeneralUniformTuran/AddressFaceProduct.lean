module

public import GeneralUniformTuran.AddressSamplingBridge
public import GeneralUniformTuran.FaceCoordinateSplit
public import GeneralUniformTuran.LayeredProductModel
public import GeneralUniformTuran.SurveyDensityBridge

/-!
# The native address kernel on actual independent face coordinates

A singleton face has the cluster alphabet `Fin t`; a larger proper face has
the numerical alphabet prescribed by its size. The coordinate decomposition
is an explicit dependent-product equivalence. It identifies the original
proper-face head law with the cluster and numerical experiment used in the
native regular-cell bound.
-/

@[expose] public section

namespace GeneralUniformTuran.AddressFaceProduct

open UniformTuran UniformTuran.Probability PositionAddresses RegularityCompletion
open ProductExposure MaskCompletionSampling FaceCoordinateSplit AddressSamplingBridge
open scoped BigOperators Classical

noncomputable section

variable {r t : ℕ} {a : ℕ → ℕ}

/-- The paper's actual alphabet at a face of size `q`. -/
abbrev Alphabet (t : ℕ) (a : ℕ → ℕ) (q : ℕ) := Fin (if q = 1 then t else a q)

abbrev CoordinateCell (t : ℕ) (a : ℕ → ℕ) (A : ProperCoordinate r) :=
  Alphabet t a A.val.card

abbrev ActualCell (t : ℕ) (a : ℕ → ℕ) {n : ℕ} (A : ActualFace r n) :=
  Alphabet t a A.val.card

abbrev Values (r t : ℕ) (a : ℕ → ℕ) := (A : ProperCoordinate r) → CoordinateCell t a A

/-- The numerical positivity needed by actual proper faces involves only
ranks from two to `r - 1`. -/
theorem alphabet_nonempty (ht : 0 < t)
    (ha : ∀ q, 2 ≤ q → q < r → 0 < a q) {q : ℕ} (hq : 0 < q) (hqr : q < r) :
    Nonempty (Alphabet t a q) := by
  refine ⟨⟨0, ?_⟩⟩
  split_ifs with h
  · exact ht
  · exact ha q (by omega) hqr

theorem actualCell_nonempty {n : ℕ} (ht : 0 < t)
    (ha : ∀ q, 2 ≤ q → q < r → 0 < a q) (A : ActualFace r n) :
    Nonempty (ActualCell t a A) :=
  alphabet_nonempty ht ha (Finset.card_pos.mpr A.property.1) A.property.2

/-- The singleton-coordinate alphabet is exactly the cluster alphabet. -/
def singletonAlphabetEquiv (hr : 2 ≤ r) (i : Fin r) :
    CoordinateCell t a (singletonFace hr i) ≃ Fin t :=
  finCongr (by simp [singletonFace])

/-- A numerical face has exactly its prescribed finite label alphabet. -/
def numericAlphabetEquiv (A : NumericFace r) :
    CoordinateCell t a (asProper A) ≃ Fin (a A.val.card) :=
  finCongr (by
    have h : A.val.card ≠ 1 := by have := A.property.2.1; omega
    simp [asProper, h])

instance coordinateCell_nonempty [Nonempty (Fin t)]
    [∀ A : NumericFace r, Nonempty (Fin (a A.val.card))]
    (A : ProperCoordinate r) : Nonempty (CoordinateCell t a A) := by
  by_cases h : A.val.card = 1
  · simpa only [CoordinateCell, Alphabet, h, ite_true] using
      (inferInstance : Nonempty (Fin t))
  · have h2 : 2 ≤ A.val.card := by
      have := Finset.card_pos.mpr A.property.1
      omega
    exact (numericAlphabetEquiv (t := t) (a := a) (ofProper A h2)).nonempty

/-- Read singleton variables as the cluster tuple. -/
def readClusters (hr : 2 ≤ r) (x : Values r t a) : Fin r → Fin t :=
  fun i => singletonAlphabetEquiv hr i (x (singletonFace hr i))

/-- Read all numerical face variables in position order. -/
def readNumeric (x : Values r t a) : Labels r a :=
  fun A => numericAlphabetEquiv A (x (asProper A))

abbrev SplitAlphabet (t : ℕ) (a : ℕ → ℕ) : Fin r ⊕ NumericFace r → Type :=
  Sum.elim (fun _ => Fin t) (fun A => Fin (a A.val.card))

def splitAlphabetEquiv (hr : 2 ≤ r) (i : Fin r ⊕ NumericFace r) :
    CoordinateCell t a (sumFaceEquiv hr i) ≃ SplitAlphabet t a i :=
  match i with
  | Sum.inl j => singletonAlphabetEquiv hr j
  | Sum.inr A => numericAlphabetEquiv A

/-- The full face product is exactly the singleton product times the
numerical-face product. -/
def valuesEquiv (hr : 2 ≤ r) : Values r t a ≃ (Fin r → Fin t) × Labels r a :=
  ((sumFaceEquiv hr).piCongr (fun i => (splitAlphabetEquiv hr i).symm)).symm.trans
    (Equiv.sumPiEquivProdPi (SplitAlphabet t a))

@[simp] theorem valuesEquiv_fst (hr : 2 ≤ r) (x : Values r t a) :
    (valuesEquiv hr x).1 = readClusters hr x := rfl

@[simp] theorem valuesEquiv_snd (hr : 2 ≤ r) (x : Values r t a) :
    (valuesEquiv hr x).2 = readNumeric x := rfl

abbrev HeadAlphabet (S : TestFamily r) (t : ℕ) (a : ℕ → ℕ) :
    {i : Fin r // i ∉ coveredPositions S} ⊕
      {A : NumericFace r // A ∉ inputNumericMask S} → Type :=
  Sum.elim (fun _ => Fin t) (fun A => Fin (a A.val.val.card))

def headAlphabetEquiv (hr : 2 ≤ r) (S : TestFamily r)
    (i : {i : Fin r // i ∉ coveredPositions S} ⊕
      {A : NumericFace r // A ∉ inputNumericMask S}) :
    CoordinateCell t a (headSumEquiv hr S i).val ≃ HeadAlphabet S t a i :=
  match i with
  | Sum.inl j => singletonAlphabetEquiv hr j.val
  | Sum.inr A => numericAlphabetEquiv A.val

/-- The same decomposition is valid after freezing any native input mask. -/
def headValuesEquiv (hr : 2 ≤ r) (S : TestFamily r) :
    Future (β := CoordinateCell t a) (faceInputMask S) ≃ Heads S (Fin t) a :=
  ((headSumEquiv hr S).piCongr (fun i => (headAlphabetEquiv hr S i).symm)).symm.trans
    (Equiv.sumPiEquivProdPi (HeadAlphabet S t a))

@[simp] theorem headValuesEquiv_fst (hr : 2 ≤ r) (S : TestFamily r)
    (x : Future (β := CoordinateCell t a) (faceInputMask S))
    (i : {i : Fin r // i ∉ coveredPositions S}) :
    (headValuesEquiv hr S x).1 i = singletonAlphabetEquiv hr i.val
      (x (headSumEquiv hr S (Sum.inl i))) := rfl

@[simp] theorem headValuesEquiv_snd (hr : 2 ≤ r) (S : TestFamily r)
    (x : Future (β := CoordinateCell t a) (faceInputMask S))
    (A : {A : NumericFace r // A ∉ inputNumericMask S}) :
    (headValuesEquiv hr S x).2 A = numericAlphabetEquiv A.val
      (x (headSumEquiv hr S (Sum.inr A))) := rfl

/-- Input exposure and the singleton reading commute exactly. -/
theorem readClusters_assemble (hr : 2 ≤ r) (S : TestFamily r) (input : Values r t a)
    (heads : Future (β := CoordinateCell t a) (faceInputMask S)) :
    readClusters hr (assemble (faceInputMask S) (fun A => input A.val) heads) =
      assemble (coveredPositions S) (fun i => readClusters hr input i.val)
        (headValuesEquiv hr S heads).1 := by
  funext i
  by_cases hi : i ∈ coveredPositions S
  · have hface := (singleton_mem_input hr S i).mpr hi
    simp [readClusters, assemble, hi, hface]
  · have hface : singletonFace hr i ∉ faceInputMask S :=
      fun h => hi ((singleton_mem_input hr S i).mp h)
    simp [readClusters, assemble, hi, hface, headValuesEquiv_fst]
    rfl

/-- Input exposure and the numerical reading commute exactly. -/
theorem readNumeric_assemble (hr : 2 ≤ r) (S : TestFamily r) (input : Values r t a)
    (heads : Future (β := CoordinateCell t a) (faceInputMask S)) :
    readNumeric (assemble (faceInputMask S) (fun A => input A.val) heads) =
      assemble (inputNumericMask S) (inputLabels S (readNumeric input))
        (headValuesEquiv hr S heads).2 := by
  funext A
  by_cases hA : A ∈ inputNumericMask S
  · have hface := (mem_inputNumericMask S A).mp hA
    simp [readNumeric, assemble, hA, hface, inputLabels]
  · have hface : asProper A ∉ faceInputMask S := by simpa using hA
    simp [readNumeric, assemble, hA, hface, headValuesEquiv_snd]
    rfl

/-- The good-cell kernel as a function of the original proper-face labels. -/
def localKernel (hr : 2 ≤ r) (good : (Fin r ↪ Fin t) → Labels r a → Prop)
    (x : Values r t a) : Prop := kernel good (readClusters hr x) (readNumeric x)

section Probability

variable [Nonempty (Fin t)] [∀ A : NumericFace r, Nonempty (Fin (a A.val.card))]

/-- This equality identifies the actual product head law, rather than
assuming a sampling-law correspondence. -/
theorem prob_localKernel_split (hr : 2 ≤ r) (S : TestFamily r)
    (input : Values r t a) (good : (Fin r ↪ Fin t) → Labels r a → Prop) :
    (futureLaw (fun A : ProperCoordinate r => FinLaw.uniform (CoordinateCell t a A))
      (faceInputMask S)).prob (fun heads => localKernel hr good
        (assemble (faceInputMask S) (fun A => input A.val) heads)) =
    (headLaw (K := Fin t) (a := a) S).prob (fun x =>
      kernel good (assemble (coveredPositions S) (fun i => readClusters hr input i.val) x.1)
        (assemble (inputNumericMask S) (inputLabels S (readNumeric input)) x.2)) := by
  have hlaw : headLaw (K := Fin t) (a := a) S = FinLaw.uniform (Heads S (Fin t) a) := by
    unfold headLaw jointFutureLaw futureLaw
    rw [pi_uniform, pi_uniform, prod_uniform]
  rw [hlaw]
  rw [show futureLaw (fun A : ProperCoordinate r => FinLaw.uniform (CoordinateCell t a A))
    (faceInputMask S) = FinLaw.uniform
      (Future (β := CoordinateCell t a) (faceInputMask S)) from pi_uniform]
  have he := prob_uniform_equiv (headValuesEquiv (t := t) (a := a) hr S)
    (fun x : Heads S (Fin t) a =>
      kernel good (assemble (coveredPositions S) (fun i => readClusters hr input i.val) x.1)
        (assemble (inputNumericMask S) (inputLabels S (readNumeric input)) x.2))
  rw [← he]
  apply FinLaw.prob_congr
  intro heads
  simp only [localKernel, readClusters_assemble hr S input heads,
    readNumeric_assemble hr S input heads]

section Native

variable {W : Type*} {height : ℕ} [Fintype W] [DecidableEq W] [Nonempty W]

/-- The native `d / 4` bound holds on the original proper-face product,
including input assignments whose singleton cluster labels collide. -/
theorem native_proper_completion_lower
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
    (input : Values r t a) :
    d / 4 ≤ (futureLaw (fun A : ProperCoordinate r => FinLaw.uniform (CoordinateCell t a A))
      (faceInputMask S)).prob (fun heads => localKernel hr (nativeGood P hh H d)
        (assemble (faceInputMask S) (fun A => input A.val) heads)) := by
  rw [prob_localKernel_split]
  let κ : coveredPositions S → Fin t := fun i => readClusters hr input i.val
  by_cases hκ : Function.Injective κ
  · exact native_kernel_lower P hh hreg hε hμ hμsmall ha hcount hrM hr hT
      (by simpa using ht) hlabels hH hd (by simpa using hrt)
      (by simpa using hlarge) hη ⟨κ, hκ⟩ (readNumeric input)
  · rw [kernel_colliding_input S κ hκ (readNumeric input) (nativeGood P hh H d)]
    linarith [hd.2]

/-- Every exposed input atom satisfies the native kernel bound. The
arbitrary full assignment used to represent it disappears from the result. -/
theorem native_proper_input_lower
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
    (input : Old (β := CoordinateCell t a) (faceInputMask S)) :
    d / 4 ≤ (futureLaw (fun A : ProperCoordinate r => FinLaw.uniform (CoordinateCell t a A))
      (faceInputMask S)).prob (fun heads => localKernel hr (nativeGood P hh H d)
        (assemble (faceInputMask S) input heads)) := by
  let heads : Future (β := CoordinateCell t a) (faceInputMask S) := Classical.choice inferInstance
  let full := assemble (faceInputMask S) input heads
  have h := native_proper_completion_lower P hh hreg hε hμ hμsmall ha hcount hrM hr
    hT ht hlabels hH hd hrt hlarge hη full
  have hi : (fun A : faceInputMask S => full A.val) = input := by
    funext A
    exact assemble_old (faceInputMask S) input heads A
  rwa [hi] at h

end Native

end Probability

/-- The native density hypothesis is invariant under permutations of the
coordinate positions, with exactly the same density and error parameters. -/
theorem nativeDense_permute {V : Type*} [Fintype V] [DecidableEq V]
    {S : TestFamily r} {d η : ℝ} {H : UHypergraph r V}
    (σ : Equiv.Perm (Fin r)) (hH : Dense S d η H) :
    Dense (permuteTests σ S) d η H :=
  (SurveyDensityBridge.sDense_iff_dense _ _ _ _).mp
    (sDense_permute σ ((SurveyDensityBridge.sDense_iff_dense _ _ _ _).mpr hH))

section ActualFaces

variable {n : ℕ} (F : UHypergraph r (Fin n))

/-- An actual edge face and its position face have the same alphabet,
because the increasing edge enumeration preserves face cardinality. -/
def edgeAlphabetEquiv (e : {e // e ∈ F.edges}) (A : ProperCoordinate r) :
    ActualCell t a (orderedFace F e A) ≃ CoordinateCell t a A :=
  finCongr (by simp [orderedFace])

/-- Transport an actual edge's dependent value vector to position labels. -/
def edgeValuesEquiv (e : {e // e ∈ F.edges}) :
    LayeredProductModel.EdgeValues F (ActualCell t a) e ≃ Values r t a :=
  Equiv.piCongrRight (edgeAlphabetEquiv F e)

/-- Every actual edge uses the same native good-cell rule on its own
singleton and higher-face variables. -/
def actualKernels (hr : 2 ≤ r) (good : (Fin r ↪ Fin t) → Labels r a → Prop) :
    LayeredProductModel.Kernels F (ActualCell t a) :=
  fun e x => localKernel hr good (edgeValuesEquiv F e x)

variable [Nonempty (Fin t)] [∀ A : NumericFace r, Nonempty (Fin (a A.val.card))]
  [∀ A : ActualFace r n, Nonempty (ActualCell t a A)]

/-- Independent uniform labels are attached to actual faces, so a face
shared by two edges is one random variable in this product. -/
abbrev actualLaw (r n t : ℕ) (a : ℕ → ℕ)
    [∀ A : ActualFace r n, Nonempty (ActualCell t a A)] :
    (A : ActualFace r n) → FinLaw (ActualCell t a A) :=
  fun A => FinLaw.uniform (ActualCell t a A)

/-- Freezing actual edge-face variables and transporting their alphabets
leaves precisely the position-face completion law. -/
theorem prob_actual_edge_completion_eq (hr : 2 ≤ r)
    (good : (Fin r ↪ Fin t) → Labels r a → Prop) (e : {e // e ∈ F.edges})
    (D : Finset (ProperCoordinate r))
    (input : Old (β := fun A => ActualCell t a (orderedFace F e A)) D) :
    (futureLaw (fun A => actualLaw r n t a (orderedFace F e A)) D).prob
      (fun heads => actualKernels F hr good e (assemble D input heads)) =
    (futureLaw (fun A : ProperCoordinate r => FinLaw.uniform (CoordinateCell t a A)) D).prob
      (fun heads => localKernel hr good
        (assemble D (fun A => edgeAlphabetEquiv F e A.val (input A)) heads)) := by
  exact prob_future_alphabet_equiv (edgeAlphabetEquiv F e) D input (localKernel hr good)

section Native

variable {W : Type*} {height : ℕ} [Fintype W] [DecidableEq W] [Nonempty W]

/-- The geometric hypotheses give the completion bound directly for an
edge's original actual-face variables, with an arbitrary exposed input. -/
theorem actual_edge_completion_lower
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
    (e : {e // e ∈ F.edges}) (D : Finset (ProperCoordinate r)) (hD : D = faceInputMask S)
    (input : Old (β := fun A => ActualCell t a (orderedFace F e A)) D) :
    d / 4 ≤ (futureLaw (fun A => actualLaw r n t a (orderedFace F e A)) D).prob
      (fun heads => actualKernels F hr (nativeGood P hh H d) e (assemble D input heads)) := by
  subst D
  rw [prob_actual_edge_completion_eq]
  exact native_proper_input_lower P hh hreg hε hμ hμsmall ha hcount hrM hr
    hT ht hlabels hH hd hrt hlarge hη _

/-- The complete local-to-global exposure bridge. On every frozen old
assignment, a current layered edge has probability at least `d / 4` under
the actual independent future face labels. No sampling-law or completion
certificate is among the hypotheses. -/
theorem current_native_edge_lower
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
    {L : Type*} {labelType : L → Fin r} {masks : Set (Finset (ProperCoordinate r))}
    (w : (faceArray F).Layering labelType masks) (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after)
    (hpattern : w.labeling.pattern e = s.pattern) (hmask : s.input = faceInputMask S)
    (old : LayeredProductModel.OldValues (ActualCell t a) w before) :
    d / 4 ≤ (futureLaw (actualLaw r n t a) (LayeredProductModel.exposedFaces w before)).prob
      (fun future => LayeredProductModel.edgeEvent F
        (actualKernels F hr (nativeGood P hh H d)) e
        (assemble (LayeredProductModel.exposedFaces w before) old future)) := by
  rw [LayeredProductModel.current_edge_prob_eq (actualLaw r n t a)
    (actualKernels F hr (nativeGood P hh H d)) w e hstages hpattern old]
  exact actual_edge_completion_lower F P hh hreg hε hμ hμsmall ha hcount hrM hr
    hT ht hlabels hH hd hrt hlarge hη e s.input hmask
    (LayeredProductModel.currentInput w e hstages hpattern old)

/-- Every coordinate permutation allowed by face layering uses the same
original host-density hypothesis. No extra permuted density premise is
needed for this current-edge bound. -/
theorem current_native_edge_lower_permuted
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
    {L : Type*} {labelType : L → Fin r} {masks : Set (Finset (ProperCoordinate r))}
    (w : (faceArray F).Layering labelType masks) (e : {e // e ∈ F.edges})
    {before after : List (PatternStage (ProperCoordinate r) L)}
    {s : PatternStage (ProperCoordinate r) L}
    (hstages : w.stages = before ++ s :: after)
    (hpattern : w.labeling.pattern e = s.pattern) (hmask : s.input ∈ permutedInputMasks S)
    (old : LayeredProductModel.OldValues (ActualCell t a) w before) :
    d / 4 ≤ (futureLaw (actualLaw r n t a) (LayeredProductModel.exposedFaces w before)).prob
      (fun future => LayeredProductModel.edgeEvent F
        (actualKernels F hr (nativeGood P hh H d)) e
        (assemble (LayeredProductModel.exposedFaces w before) old future)) := by
  obtain ⟨σ, hσ⟩ := hmask
  exact current_native_edge_lower F P hh hreg hε hμ hμsmall ha hcount hrM hr
    hT ht hlabels (nativeDense_permute σ hH) hd hrt hlarge hη w e hstages hpattern hσ old

end Native

end ActualFaces

end

end GeneralUniformTuran.AddressFaceProduct
