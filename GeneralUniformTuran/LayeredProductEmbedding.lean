/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.AuxiliaryProductEmbedding
public import GeneralUniformTuran.AllInputCompletions

/-!
# Product embedding of a face-layered hypergraph

The auxiliary induction controls every matching edge of every stage. On the
source coloring given by an actual layering, each original edge belongs to
one of those stages. The full prefix consequently implies simultaneous
success of the original graph's actual image edges. Relabeling the source
then removes the choice of vertex order in the face-layering witness.
-/

@[expose] public section

namespace GeneralUniformTuran.AuxiliaryProduct

open UniformTuran UniformTuran.Probability PositionPartiteModel LayeredProductModel
open scoped Classical

noncomputable section

variable {r n m N : ℕ} {L : Type*}

/-- Success of every actual image edge of the original hypergraph, all in
the same ambient actual-face product sample. -/
def kernelCopy (F : UHypergraph r (Fin n)) {Cell : ActualFace r N → Type*}
    (kernel : Kernels (allEdges r N) Cell) (f : Fin n ↪ Fin N)
    (x : (U : ActualFace r N) → Cell U) : Prop :=
  ∀ e : EdgeAlphabet F, edgeEvent (allEdges r N) kernel
    (fullEdge (RSubset.map f ⟨e.val, F.uniform e.val e.property⟩)) x

/-- The source labeling extends to a complete finite colored structure,
including its isolated vertices and faces that occur in no edge. -/
def layeredSource (F : UHypergraph r (Fin n)) {labelType : L → Fin r}
    {masks : Set (Finset (ProperCoordinate r))}
    (w : (faceArray F).Layering labelType masks) :
    FiniteColoredStructure (fun _ => Option L) :=
  ⟨n, labelColoring w.labeling.label⟩

/-- Every original edge is covered by the full matching-prefix event. -/
theorem kernelCopy_of_prefixOccurs (F : UHypergraph r (Fin n))
    {labelType : L → Fin r} {masks : Set (Finset (ProperCoordinate r))}
    (w : (faceArray F).Layering labelType masks)
    {K : FiniteColoredStructure (fun _ => Option L)}
    {Cell : ActualFace r K.size → Type*} (kernel : Kernels (allEdges r K.size) Cell)
    (f : ColoredEmbedding (r - 1) (layeredSource F w).color K.color)
    (x : (U : ActualFace r K.size) → Cell U)
    (h : prefixOccurs w.stages kernel f x) : kernelCopy F kernel f.toEmbedding x := by
  intro e
  obtain ⟨s, hs, he⟩ := layering_edge_matches F w e
  exact h s hs ⟨e.val, F.uniform e.val e.property⟩ he

/-- A layered source has a uniform positive colored-copy probability.
The auxiliary host and bound precede all actual face spaces and kernels. -/
theorem exists_layered_colored_product_bound (S : TestFamily r)
    (F : UHypergraph r (Fin n)) {labelType : L → Fin r}
    (w : (faceArray F).Layering labelType (permutedInputMasks S))
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ K : FiniteColoredStructure (fun _ => Option L), ∃ α : ℝ, 0 < α ∧
      ∀ (Cell : ActualFace r K.size → Type*) [∀ U, Fintype (Cell U)]
        (μ : (U : ActualFace r K.size) → FinLaw (Cell U))
        (kernel : Kernels (allEdges r K.size) Cell),
        SupportedCompletions K w.stages μ kernel ρ →
          α ≤ (FinLaw.pi μ).prob (fun x =>
            ∃ f : ColoredEmbedding (r - 1) (layeredSource F w).color K.color,
              kernelCopy F kernel f.toEmbedding x) := by
  obtain ⟨K, α, hα, hK⟩ :=
    exists_auxiliary_product_bound S w.stages w.fresh (layeredSource F w) ρ hρ hρ₁
  refine ⟨K, α, hα, ?_⟩
  intro Cell _ μ kernel hcomplete
  refine (hK Cell μ kernel hcomplete).trans ((FinLaw.pi μ).prob_mono ?_)
  rintro x ⟨f, hf⟩
  exact ⟨f, kernelCopy_of_prefixOccurs F w kernel f x hf⟩

/-- Forgetting face colors gives an ordinary injective kernel copy of the
original graph, with the same uniform positive product probability. -/
theorem exists_layered_product_bound (S : TestFamily r)
    (F : UHypergraph r (Fin n)) {labelType : L → Fin r}
    (w : (faceArray F).Layering labelType (permutedInputMasks S))
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ K : FiniteColoredStructure (fun _ => Option L), ∃ α : ℝ, 0 < α ∧
      ∀ (Cell : ActualFace r K.size → Type*) [∀ U, Fintype (Cell U)]
        (μ : (U : ActualFace r K.size) → FinLaw (Cell U))
        (kernel : Kernels (allEdges r K.size) Cell),
        SupportedCompletions K w.stages μ kernel ρ →
          α ≤ (FinLaw.pi μ).prob (fun x => ∃ f : Fin n ↪ Fin K.size,
            kernelCopy F kernel f x) := by
  obtain ⟨K, α, hα, hK⟩ := exists_layered_colored_product_bound S F w ρ hρ hρ₁
  refine ⟨K, α, hα, ?_⟩
  intro Cell _ μ kernel hcomplete
  refine (hK Cell μ kernel hcomplete).trans ((FinLaw.pi μ).prob_mono ?_)
  rintro x ⟨f, hf⟩
  exact ⟨f.toEmbedding, hf⟩

/-- Relabeling the source changes only the description of the same actual
image edge; its ambient ordered kernel is unchanged. -/
theorem kernelCopy_map_iff (F : UHypergraph r (Fin n)) (g : Fin n ↪ Fin m)
    {Cell : ActualFace r N → Type*} (kernel : Kernels (allEdges r N) Cell)
    (f : Fin m ↪ Fin N) (x : (U : ActualFace r N) → Cell U) :
    kernelCopy (F.map g) kernel f x ↔ kernelCopy F kernel (g.trans f) x := by
  constructor
  · intro h e
    let d : EdgeAlphabet (F.map g) :=
      ⟨e.val.map g, UHypergraph.mem_map.mpr ⟨e.val, e.property, rfl⟩⟩
    have he : (⟨d.val, (F.map g).uniform d.val d.property⟩ : RSubset r m) =
        RSubset.map g ⟨e.val, F.uniform e.val e.property⟩ := rfl
    have hd := h d
    rw [he, RSubset.map_trans] at hd
    exact hd
  · intro h e
    obtain ⟨d, hd, hde⟩ := UHypergraph.mem_map.mp e.property
    let z : EdgeAlphabet F := ⟨d, hd⟩
    have he : (⟨e.val, (F.map g).uniform e.val e.property⟩ : RSubset r m) =
        RSubset.map g ⟨z.val, F.uniform z.val z.property⟩ :=
      Subtype.ext hde.symm
    change edgeEvent (allEdges r N) kernel
      (fullEdge (RSubset.map f ⟨e.val, (F.map g).uniform e.val e.property⟩)) x
    rw [he, RSubset.map_trans]
    exact h z

/-- Face layering in some vertex order yields a genuine ordinary kernel
copy on one uniformly bounded candidate set. No auxiliary coloring or
fresh-sequence certificate remains in the completion hypothesis. -/
theorem exists_faceLayered_product_bound (S : TestFamily r)
    (F : UHypergraph r (Fin n)) (hF : FaceLayered S F)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ N : ℕ, ∃ α : ℝ, 0 < α ∧
      ∀ (Cell : ActualFace r N → Type*) [∀ U, Fintype (Cell U)]
        (μ : (U : ActualFace r N) → FinLaw (Cell U))
        (kernel : Kernels (allEdges r N) Cell),
        AllSupportedCompletions S μ kernel ρ →
          α ≤ (FinLaw.pi μ).prob (fun x => ∃ f : Fin n ↪ Fin N,
            kernelCopy F kernel f x) := by
  obtain ⟨σ, ⟨w⟩⟩ := hF
  obtain ⟨K, α, hα, hK⟩ := exists_layered_product_bound S (F.map σ.toEmbedding) w ρ hρ hρ₁
  refine ⟨K.size, α, hα, ?_⟩
  intro Cell _ μ kernel hcomplete
  have hprob := hK Cell μ kernel (hcomplete.supported w.fresh)
  refine hprob.trans ((FinLaw.pi μ).prob_mono ?_)
  rintro x ⟨f, hf⟩
  exact ⟨σ.toEmbedding.trans f, (kernelCopy_map_iff F σ.toEmbedding kernel f x).mp hf⟩

end

end GeneralUniformTuran.AuxiliaryProduct
