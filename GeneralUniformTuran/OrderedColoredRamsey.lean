/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ColoredCanonicalStep
public import GeneralUniformTuran.ColoredRamseyExtraction

/-!
# Finite Ramsey for ordered face-colored structures

The finite host is constructed before the coloring is given. Its proof
combines the proved partite extension, finite iteration, the actual planted
template, and ordinary finite Ramsey. No colored Ramsey principle is an
assumption. All vertex orders and face colors are preserved by the selected
embedding. The color alphabets of the structures may even be infinite.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredRamsey

open Finset
open scoped Classical

universe u

variable {Colors : ℕ → Type u}

/-- The full finite colored Ramsey theorem, including empty source and
target structures. Copy colors are arbitrary finite nonempty colors. -/
theorem exists_colored_ramsey (Q : ℕ) (A B : FiniteColoredStructure Colors)
    (K : Type*) [Fintype K] [Nonempty K] :
    ∃ C : FiniteColoredStructure Colors, ∀ χ : Finset (Fin C.size) → K,
      ∃ f : ColoredEmbedding Q B.color C.color, ∃ c : K,
        ∀ g : ColoredEmbedding Q A.color B.color,
          χ (copyImage (g.trans f)) = c := by
  exact exists_colored_ramsey_of_extensions
    (fun N => hasCanonicalExtensions Q A K N)

/-- Arbitrary colors of copies extend to all finite vertex sets because
increasing embeddings are determined by their vertex images. -/
noncomputable def extendCopyColor {Q : ℕ} {A C : FiniteColoredStructure Colors}
    {K : Type*} [Nonempty K] (χ : ColoredEmbedding Q A.color C.color → K)
    (s : Finset (Fin C.size)) : K :=
  if h : ∃ f : ColoredEmbedding Q A.color C.color, copyImage f = s then
    χ h.choose
  else Classical.choice ‹Nonempty K›

theorem extendCopyColor_image {Q : ℕ} {A C : FiniteColoredStructure Colors}
    {K : Type*} [Nonempty K] (χ : ColoredEmbedding Q A.color C.color → K)
    (f : ColoredEmbedding Q A.color C.color) :
    extendCopyColor χ (copyImage f) = χ f := by
  unfold extendCopyColor
  split
  next h => exact congrArg χ (copyImage_injective h.choose_spec)
  next h => exact False.elim (h ⟨f, rfl⟩)

/-- The usual formulation colors only the actual colored copies. -/
theorem exists_embedding_colored_ramsey (Q : ℕ) (A B : FiniteColoredStructure Colors)
    (K : Type*) [Fintype K] [Nonempty K] :
    ∃ C : FiniteColoredStructure Colors,
      ∀ χ : ColoredEmbedding Q A.color C.color → K,
        ∃ f : ColoredEmbedding Q B.color C.color, ∃ c : K,
          ∀ g : ColoredEmbedding Q A.color B.color, χ (g.trans f) = c := by
  obtain ⟨C, hC⟩ := exists_colored_ramsey Q A B K
  refine ⟨C, ?_⟩
  intro χ
  obtain ⟨f, c, hf⟩ := hC (extendCopyColor χ)
  exact ⟨f, c, fun g => (extendCopyColor_image χ (g.trans f)).symm.trans (hf g)⟩

/-- Finitely many source types, with possibly different color alphabets,
can be made homogeneous on the same target copy. -/
theorem exists_simultaneously_colored_ramsey (Q count : ℕ)
    (P : Fin count → FiniteColoredStructure Colors) (K : Fin count → Type*)
    [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
    (B : FiniteColoredStructure Colors) :
    ∃ C : FiniteColoredStructure Colors,
      ∀ χ : (i : Fin count) → Finset (Fin C.size) → K i,
        ∃ f : ColoredEmbedding Q B.color C.color,
          ∀ i, ∃ c : K i, ∀ g : ColoredEmbedding Q (P i).color B.color,
            χ i (copyImage (g.trans f)) = c := by
  induction count with
  | zero =>
    exact ⟨B, fun _ => ⟨ColoredEmbedding.refl Q B.color, fun i => i.elim0⟩⟩
  | succ count ih =>
    obtain ⟨C₀, hC₀⟩ := ih (fun i => P i.succ) (fun i => K i.succ)
    obtain ⟨C₁, hC₁⟩ := exists_colored_ramsey Q (P 0) C₀ (K 0)
    refine ⟨C₁, ?_⟩
    intro χ
    obtain ⟨g, c₀, hg⟩ := hC₁ (χ 0)
    obtain ⟨f, hf⟩ := hC₀ (fun i s => χ i.succ (s.map g.toEmbedding))
    refine ⟨f.trans g, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨c₀, ?_⟩
      intro h
      simpa only [copyImage_trans, ColoredEmbedding.trans_toEmbedding, ← Finset.map_map]
        using hg (h.trans f)
    · obtain ⟨c, hc⟩ := hf j
      refine ⟨c, ?_⟩
      intro h
      simpa only [copyImage_trans, ColoredEmbedding.trans_toEmbedding, ← Finset.map_map]
        using hc h

/-- The simultaneous theorem indexed by any finite type, including an
empty type of requested patterns. -/
theorem exists_finitely_colored_ramsey (Q : ℕ) {ι : Type*} [Fintype ι]
    (P : ι → FiniteColoredStructure Colors) (K : ι → Type*)
    [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
    (B : FiniteColoredStructure Colors) :
    ∃ C : FiniteColoredStructure Colors,
      ∀ χ : (i : ι) → Finset (Fin C.size) → K i,
        ∃ f : ColoredEmbedding Q B.color C.color,
          ∀ i, ∃ c : K i, ∀ g : ColoredEmbedding Q (P i).color B.color,
            χ i (copyImage (g.trans f)) = c := by
  classical
  let e := (Fintype.equivFin ι).symm
  obtain ⟨C, hC⟩ := exists_simultaneously_colored_ramsey Q (Fintype.card ι)
    (fun i => P (e i)) (fun i => K (e i)) B
  refine ⟨C, ?_⟩
  intro χ
  obtain ⟨f, hf⟩ := hC (fun i => χ (e i))
  refine ⟨f, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  exact hf j

end GeneralUniformTuran.ColoredRamsey
