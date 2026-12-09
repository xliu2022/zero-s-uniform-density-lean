/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ColoredLawCanonization
public import GeneralUniformTuran.SelectorModel

/-!
# Canonization of actual copy probabilities

The full joint-law canonization controls every event on a bounded number of
vertices. Applying it to the actual copy event shows that any two copies of
one colored structure have nearly equal probabilities, for every specified
required hypergraph on that structure.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredLaw

open UniformTuran UniformTuran.Probability Selector
open scoped Classical

noncomputable section

universe u

variable {Colors : ℕ → Type u}

/-- The actual same-source embeddings have the same induced face-colored type. -/
theorem preserves_between_copies {Q q : ℕ} {A : FiniteColoredStructure Colors}
    {C : FaceColoring Colors (Fin q)} (f g : ColoredEmbedding Q C A.color) :
    Preserves Q (pullbackColoring A.color f.toEmbedding) A.color g.toEmbedding := by
  intro k hk hQ s hs
  exact (g.map_color k hk hQ s hs).trans (f.map_color k hk hQ s hs).symm

/-- The host is fixed before the law. In its selected target copy, every two
colored copies on at most `K` vertices have nearly equal copy probabilities. -/
theorem exists_colored_copy_canonization (Q r K : ℕ)
    (A : FiniteColoredStructure Colors) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FiniteColoredStructure Colors, ∀ ν : FinLaw (Configuration r B.size),
      ∃ f : ColoredEmbedding Q A.color B.color,
        ∀ q, q ≤ K → ∀ C : FaceColoring Colors (Fin q),
          ∀ g h : ColoredEmbedding Q C A.color, ∀ L : UHypergraph r (Fin q),
            |(ν.restrict f.toEmbedding).prob (copyEvent L g.toEmbedding) -
              (ν.restrict f.toEmbedding).prob (copyEvent L h.toEmbedding)| ≤ ε := by
  obtain ⟨B, hB⟩ := exists_colored_law_canonization Q r K A hε
  refine ⟨B, ?_⟩
  intro ν
  obtain ⟨f, hf⟩ := hB ν
  refine ⟨f, ?_⟩
  intro q hq C g h L
  let P := copyEvent L (Function.Embedding.refl (Fin q))
  have ht := (hf q hq g.toOrderEmbedding h.toOrderEmbedding
    (preserves_between_copies g h)).2 (fun x => if P x then (1 : ℝ) else 0)
    (by intro x; split_ifs <;> norm_num)
  have hg : ((ν.restrict f.toEmbedding).restrict g.toEmbedding).prob P =
      (ν.restrict f.toEmbedding).prob (copyEvent L g.toEmbedding) := by
    exact prob_copyEvent_restrict (ν.restrict f.toEmbedding) L
      (Function.Embedding.refl (Fin q)) g.toEmbedding
  have hh : ((ν.restrict f.toEmbedding).restrict h.toEmbedding).prob P =
      (ν.restrict f.toEmbedding).prob (copyEvent L h.toEmbedding) := by
    exact prob_copyEvent_restrict (ν.restrict f.toEmbedding) L
      (Function.Embedding.refl (Fin q)) h.toEmbedding
  rw [← hg, ← hh, FinLaw.prob_eq_expect, FinLaw.prob_eq_expect]
  exact ht

end

end GeneralUniformTuran.ColoredLaw
