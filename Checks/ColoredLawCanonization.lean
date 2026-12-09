module

import GeneralUniformTuran.ColoredLawCanonization

/-!
The actual theorem is checked with no Ramsey premise, no exchangeability
premise, and no finiteness condition on the structural color alphabets.
Only restrictions of the original law occur in the conclusion.
-/

open GeneralUniformTuran GeneralUniformTuran.ColoredLaw
open UniformTuran UniformTuran.Probability

example {Colors : ℕ → Type} (Q r K : ℕ) (A : FiniteColoredStructure Colors)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FiniteColoredStructure Colors, ∀ ν : FinLaw (Configuration r B.size),
      ∃ f : ColoredEmbedding Q A.color B.color,
        ∀ q, q ≤ K → ∀ g h : Fin q ↪o Fin A.size,
          (∀ j, 0 < j → j ≤ Q → ∀ s : Finset (Fin q), s.card = j →
            A.color j (s.map h.toEmbedding) = A.color j (s.map g.toEmbedding)) →
          variation ((ν.restrict f.toEmbedding).restrict g.toEmbedding)
            ((ν.restrict f.toEmbedding).restrict h.toEmbedding) ≤ ε := by
  obtain ⟨B, hB⟩ := exists_colored_law_canonization Q r K A hε
  refine ⟨B, ?_⟩
  intro ν
  obtain ⟨f, hf⟩ := hB ν
  exact ⟨f, fun q hq g h htype => (hf q hq g h htype).1⟩

example {Colors : ℕ → Type} (Q r K : ℕ) (A : FiniteColoredStructure Colors)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FiniteColoredStructure Colors, ∀ ν : FinLaw (Configuration r B.size),
      ∃ f : ColoredEmbedding Q A.color B.color,
        ∀ q, q ≤ K → ∀ g h : Fin q ↪o Fin A.size,
          Preserves Q (pullbackColoring A.color g.toEmbedding) A.color h.toEmbedding →
          ∀ test : Configuration r q → ℝ,
            (∀ x, test x ∈ Set.Icc (0 : ℝ) 1) →
              |((ν.restrict f.toEmbedding).restrict g.toEmbedding).expect test -
                ((ν.restrict f.toEmbedding).restrict h.toEmbedding).expect test| ≤ ε := by
  obtain ⟨B, hB⟩ := exists_colored_law_canonization Q r K A hε
  refine ⟨B, ?_⟩
  intro ν
  obtain ⟨f, hf⟩ := hB ν
  exact ⟨f, fun q hq g h htype => (hf q hq g h htype).2⟩
