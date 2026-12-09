/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ColoredCopyCanonization
public import GeneralUniformTuran.ColoredJointExtension

/-!
# Same-type probability comparisons on arbitrary finite carriers

The property below records the conclusion of the proved finite law
canonization. Increasing normalization extends it from `Fin` sources to
arbitrary finite ordered structures. It is retained by actual restrictions.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredLaw

open UniformTuran UniformTuran.Probability Selector ColoredRamsey
open scoped Classical

noncomputable section

universe u v

variable {Colors : ℕ → Type u} {Q r K : ℕ} {ε : ℝ}

/-- All same-type copy events on at most `K` vertices have close probabilities. -/
def CopyHomogeneous (Q r K : ℕ) (A : FiniteColoredStructure Colors)
    (ν : FinLaw (Configuration r A.size)) (ε : ℝ) : Prop :=
  ∀ q, q ≤ K → ∀ C : FaceColoring Colors (Fin q),
    ∀ f g : ColoredEmbedding Q C A.color, ∀ L : UHypergraph r (Fin q),
      |ν.prob (copyEvent L f.toEmbedding) - ν.prob (copyEvent L g.toEmbedding)| ≤ ε

/-- The canonizing host is chosen before the random law. -/
theorem exists_copyHomogeneous (Q r K : ℕ) (A : FiniteColoredStructure Colors)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FiniteColoredStructure Colors, ∀ ν : FinLaw (Configuration r B.size),
      ∃ f : ColoredEmbedding Q A.color B.color,
        CopyHomogeneous Q r K A (ν.restrict f.toEmbedding) ε :=
  exists_colored_copy_canonization Q r K A hε

/-- Restricting to an actual colored substructure retains the comparison bound. -/
theorem CopyHomogeneous.restrict {A B : FiniteColoredStructure Colors}
    {ν : FinLaw (Configuration r B.size)} (hν : CopyHomogeneous Q r K B ν ε)
    (f : ColoredEmbedding Q A.color B.color) :
    CopyHomogeneous Q r K A (ν.restrict f.toEmbedding) ε := by
  intro q hq C g h L
  rw [prob_copyEvent_restrict, prob_copyEvent_restrict]
  exact hν q hq C (g.trans f) (h.trans f) L

/-- Same-type comparison on any finite ordered source, with its actual graph. -/
theorem CopyHomogeneous.compare {A : FiniteColoredStructure Colors}
    {ν : FinLaw (Configuration r A.size)} (hν : CopyHomogeneous Q r K A ν ε)
    {V : Type v} [LinearOrder V] [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V ≤ K) (C : FaceColoring Colors V)
    (f g : ColoredEmbedding Q C A.color) (L : UHypergraph r V) :
    |ν.prob (copyEvent L f.toEmbedding) - ν.prob (copyEvent L g.toEmbedding)| ≤ ε := by
  let D := normalize C
  let toD := normalizeFrom Q C
  let fromD := normalizeTo Q C
  have hh := hν D.size hcard D.color (fromD.trans f) (fromD.trans g)
    (L.map toD.toEmbedding)
  have hprob (k : ColoredEmbedding Q C A.color) :
      ν.prob (copyEvent (L.map toD.toEmbedding) (fromD.trans k).toEmbedding) =
        ν.prob (copyEvent L k.toEmbedding) := by
    apply ν.prob_congr
    intro x
    rw [copyEvent_map]
    have hemb : toD.toEmbedding.trans (fromD.trans k).toEmbedding = k.toEmbedding := by
      apply Function.Embedding.ext
      intro v
      change k (normalizeTo Q C (normalizeFrom Q C v)) = k v
      rw [normalizeTo_normalizeFrom]
    rw [hemb]
  rwa [hprob f, hprob g] at hh

end

end GeneralUniformTuran.ColoredLaw
