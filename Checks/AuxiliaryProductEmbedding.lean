module

import GeneralUniformTuran.LayeredProductEmbedding

/-!
# Expanded statements of auxiliary and face-layered product embedding

The host and positive bound are fixed before the actual face spaces, their
laws, and their local kernels. The auxiliary event includes every matching
edge of every prefix pattern. The final face-layered event uses an ordinary
vertex injection and the actual image edge, without requiring that injection
to preserve the original vertex order.
-/

open GeneralUniformTuran UniformTuran UniformTuran.Probability
open GeneralUniformTuran.AuxiliaryProduct GeneralUniformTuran.HeadIndependentLaw
open GeneralUniformTuran.ProductExposure GeneralUniformTuran.LayeredProductModel
open scoped Classical

noncomputable section

/-- Every matching prefix edge of an arbitrary auxiliary target succeeds
in the same sample, with a positive bound uniform in the product model. -/
example {r : ℕ} {L Θ : Type*}
    {coordType : ProperCoordinate r → Θ} {labelType : L → Θ} {seen : Set L}
    (S : TestFamily r) (stages : List (PatternStage (ProperCoordinate r) L))
    (hfresh : FreshSequence coordType labelType (permutedInputMasks S) seen stages)
    (before after : List (PatternStage (ProperCoordinate r) L))
    (hstages : stages = before ++ after)
    (J : FiniteColoredStructure (fun _ => Option L))
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ K : FiniteColoredStructure (fun _ => Option L), ∃ α : ℝ, 0 < α ∧
      ∀ (Cell : ActualFace r K.size → Type*) [∀ U, Fintype (Cell U)]
        (μ : (U : ActualFace r K.size) → FinLaw (Cell U))
        (kernel : Kernels (allEdges r K.size) Cell),
        (∀ s ∈ before, ∀ e : RSubset r K.size, Matches K.color (stageBase s) e →
          ∀ input : Old (β := fun A => Cell (edgeFace e A)) s.input,
            0 < (oldLaw (fun A => μ (edgeFace e A)) s.input).weight input →
              ρ ≤ (futureLaw (fun A => μ (edgeFace e A)) s.input).prob
                (fun heads => kernel (fullEdge e) (assemble s.input input heads))) →
          α ≤ (FinLaw.pi μ).prob (fun x =>
            ∃ f : ColoredEmbedding (r - 1) J.color K.color,
              ∀ s ∈ before, ∀ e : RSubset r J.size, Matches J.color (stageBase s) e →
                kernel (fullEdge (RSubset.map f.toEmbedding e))
                  (fun A => x (edgeFace (RSubset.map f.toEmbedding e) A))) :=
  exists_auxiliary_prefix_bound S stages hfresh before after hstages J ρ hρ hρ₁

/-- Face layering in an unspecified order produces a genuine ordinary
kernel copy. The image edge is sorted in the ambient candidate order; the
injection itself can be arbitrary. Each actual face has one shared variable. -/
example {r n : ℕ} (S : TestFamily r) (F : UHypergraph r (Fin n))
    (hF : FaceLayered S F) (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ N : ℕ, ∃ α : ℝ, 0 < α ∧
      ∀ (Cell : ActualFace r N → Type*) [∀ U, Fintype (Cell U)]
        (μ : (U : ActualFace r N) → FinLaw (Cell U))
        (kernel : Kernels (allEdges r N) Cell),
        (∀ I ∈ permutedInputMasks S, ∀ e : RSubset r N,
          ∀ input : Old (β := fun A => Cell (edgeFace e A)) I,
            0 < (oldLaw (fun A => μ (edgeFace e A)) I).weight input →
              ρ ≤ (futureLaw (fun A => μ (edgeFace e A)) I).prob
                (fun heads => kernel (fullEdge e) (assemble I input heads))) →
          α ≤ (FinLaw.pi μ).prob (fun x => ∃ f : Fin n ↪ Fin N,
            ∀ (e : Finset (Fin n)) (he : e ∈ F.edges),
              kernel (fullEdge (RSubset.map f ⟨e, F.uniform e he⟩))
                (fun A => x (edgeFace (RSubset.map f ⟨e, F.uniform e he⟩) A))) := by
  obtain ⟨N, α, hα, hN⟩ := exists_faceLayered_product_bound S F hF ρ hρ hρ₁
  refine ⟨N, α, hα, ?_⟩
  intro Cell _ μ kernel hcomplete
  refine (hN Cell μ kernel hcomplete).trans ((FinLaw.pi μ).prob_mono ?_)
  rintro x ⟨f, hf⟩
  refine ⟨f, ?_⟩
  intro e he
  exact hf ⟨e, he⟩

end
