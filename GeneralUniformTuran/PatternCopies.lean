/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.HeadIndependentRestriction

/-!
# Actual rule events in copies of a common colored pattern

Every edge of the original graph matches the prescribed proper-face pattern.
A colored embedding therefore sends it to an allowed edge of the target
matching graph. On such edges the generated configuration reads the actual
local head rule. Consequently its copy event is exactly simultaneous success
of those rules, and its pushforward probability equals the corresponding
probability on the original product of actual face variables.
-/

@[expose] public section

namespace GeneralUniformTuran.PatternCopies

open UniformTuran UniformTuran.Probability Selector PositionPartiteModel
open HeadIndependentLaw HeadShadowGenerator
open scoped Classical

noncomputable section

variable {r n m : ℕ} {Colors : ℕ → Type*}

/-- Each original edge has the actual prescribed proper-face pattern. -/
theorem matches_of_commonPattern (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : CommonPattern G C base) (e : EdgeAlphabet G) :
    Matches C base ⟨e.val, G.uniform e.val e.property⟩ := by
  intro A
  have hA := (isProperFace_iff_nonempty_card_lt A.val).mp A.property
  exact hpattern A.val.card hA.1.card_pos hA.2 e A.val rfl

/-- Every edge in a colored copy is an allowed target edge. -/
theorem mapped_edge_mem_matchingGraph (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : CommonPattern G C base) {D : FaceColoring Colors (Fin m)}
    (f : ColoredEmbedding (r - 1) C D) (e : EdgeAlphabet G) :
    e.val.map f.toEmbedding ∈ (matchingGraph D base).edges := by
  exact (mem_matchingGraph D base
    (RSubset.map f.toEmbedding ⟨e.val, G.uniform e.val e.property⟩)).mpr
    ((matches_of_commonPattern G C base hpattern e).map f)

/-- The actual image edge, now typed as an edge of the matching graph. -/
def mappedPatternEdge (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : CommonPattern G C base) {D : FaceColoring Colors (Fin m)}
    (f : ColoredEmbedding (r - 1) C D) (e : EdgeAlphabet G) :
    EdgeAlphabet (matchingGraph D base) :=
  ⟨e.val.map f.toEmbedding, mapped_edge_mem_matchingGraph G C base hpattern f e⟩

@[simp] theorem mappedPatternEdge_val (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : CommonPattern G C base) {D : FaceColoring Colors (Fin m)}
    (f : ColoredEmbedding (r - 1) C D) (e : EdgeAlphabet G) :
    (mappedPatternEdge G C base hpattern f e).val = e.val.map f.toEmbedding := rfl

/-- The copy event reads the actual local rule at every mapped original edge. -/
theorem copyEvent_generatedConfiguration_iff (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : CommonPattern G C base) {D : FaceColoring Colors (Fin m)}
    (f : ColoredEmbedding (r - 1) C D) (H : Finset (ProperCoordinate r))
    {Cell : ActualFace r m → Type*} (rule : LocalRule (matchingGraph D base) H Cell)
    (x : (s : ActualFace r m) → Cell s) :
    copyEvent G f.toEmbedding (generatedConfiguration (matchingGraph D base) H rule x) ↔
      ∀ e : EdgeAlphabet G, configuration (matchingGraph D base) H rule x
        (mappedPatternEdge G C base hpattern f e) = true := by
  have hedge (e : EdgeAlphabet G) :
      e.val.map f.toEmbedding ∈
          (generatedConfiguration (matchingGraph D base) H rule x).toHypergraph.edges ↔
        configuration (matchingGraph D base) H rule x
          (mappedPatternEdge G C base hpattern f e) = true := by
    let d := mappedPatternEdge G C base hpattern f e
    have h := Configuration.mem_toHypergraph
      (generatedConfiguration (matchingGraph D base) H rule x)
      ⟨d.val, (matchingGraph D base).uniform d.val d.property⟩
    change d.val ∈ _ ↔ edgeValue (matchingGraph D base)
      (generatedConfiguration (matchingGraph D base) H rule x) d = true at h
    rw [edgeValue_generatedConfiguration] at h
    exact h
  constructor
  · intro h e
    exact (hedge e).mp (h e.val e.property)
  · intro h e he
    exact (hedge ⟨e, he⟩).mpr (h ⟨e, he⟩)

/-- Pushforward copy probability is exactly the probability of simultaneous
success of the original product-space local rules. -/
theorem prob_copyEvent_generatedLaw (G : UHypergraph r (Fin n))
    (C : FaceColoring Colors (Fin n)) (base : ∀ q, Finset (Fin r) → Colors q)
    (hpattern : CommonPattern G C base) {D : FaceColoring Colors (Fin m)}
    (f : ColoredEmbedding (r - 1) C D) (H : Finset (ProperCoordinate r))
    {Cell : ActualFace r m → Type*} [∀ s, Fintype (Cell s)]
    (μ : (s : ActualFace r m) → FinLaw (Cell s))
    (rule : LocalRule (matchingGraph D base) H Cell) :
    (generatedLaw (matchingGraph D base) H μ rule).prob (copyEvent G f.toEmbedding) =
      (FinLaw.pi μ).prob (fun x => ∀ e : EdgeAlphabet G,
        configuration (matchingGraph D base) H rule x
          (mappedPatternEdge G C base hpattern f e) = true) := by
  calc
    _ = (FinLaw.pi μ).prob (fun x => copyEvent G f.toEmbedding
          (generatedConfiguration (matchingGraph D base) H rule x)) := by
      rw [generatedLaw, FinLaw.prob_eq_expect, FinLaw.expect_map, FinLaw.prob_eq_expect]
    _ = _ := (FinLaw.pi μ).prob_congr
      (copyEvent_generatedConfiguration_iff G C base hpattern f H rule)

end

end GeneralUniformTuran.PatternCopies
