/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ProjectedColoredCore
public import GeneralUniformTuran.ColoredRamseyIteration

/-!
# The constructive one-projection step

For one increasing list of parts, all copies over those parts form the edge
alphabet of the proved partite Ramsey lemma. Its enlarged core is fixed before
the copy coloring is supplied. Attach the whole source along every increasing,
part-preserving, face-color-preserving core embedding. The Ramsey embedding
then selects one of these actual attachments and makes the prescribed
projection canonical inside it. An empty alphabet needs no enlargement.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredRamsey

open Finset ConsecutiveSelector PartiteAmalgamation ProjectedCore
open scoped Classical

noncomputable section

universe u

variable {Colors : ℕ → Type u}

/-- Every finite colored partite structure has an actual finite extension for
one prescribed projection. This discharges the local hypothesis used by the
finite partite iteration; no general Ramsey theorem is assumed. -/
theorem hasCanonicalExtensions (Q : ℕ) (A : FiniteColoredStructure Colors)
    (K : Type*) [Fintype K] [Nonempty K] (N : ℕ) :
    HasCanonicalExtensions Q A K N := by
  intro B ι
  let U := Alphabet (Q := Q) (A := A) (C := B.color) B.part ι
  by_cases hU : Nonempty U
  · let : Nonempty U := hU
    let : Fintype U := Fintype.ofFinite U
    let S := Fiber B.part ι
    let x : U → ∀ j, S j := vertices B.part ι
    let CS : FaceColoring Colors (Σ j, S j) :=
      pullbackColoring B.color (inclusion B.part B.part_monotone ι)
    let fallback : ∀ q, Colors q := fun q => A.color q ∅
    have hedge : ∀ q, 0 < q → q ≤ Q → ∀ f : U, ∀ J : Finset (Fin A.size),
        J.card = q → CS q (edgeFace x f J) = A.color q J := by
      intro q hq hQ f J hJ
      exact face_color B.part B.part_monotone ι q hq hQ f J hJ
    let (j : Fin A.size) : DecidableEq (S j) := Classical.decEq _
    obtain ⟨m, _, hRamsey⟩ := exists_colored_partite_ramsey
      x Q Colors CS A.color fallback hedge K
    let W := OrderedHost S m
    let corePart : W → Fin N := fun w => ι w.1
    let D : FaceColoring Colors W := fun q =>
      liftedFaceColor (CS q) (A.color q) (fallback q)
    let Ccore : FaceColoring Colors (Core B.part (Set.range ι)) :=
      pullbackColoring B.color (coreInclusion B.part (Set.range ι))
    let T := {f : ColoredEmbedding Q Ccore D //
      ∀ v, corePart (f v) = B.part v}
    let : Fintype T := Fintype.ofFinite T
    let : LinearOrder T := LinearOrder.lift' (Fintype.equivFin T)
      (Fintype.equivFin T).injective
    let g : T → Core B.part (Set.range ι) ↪o W := fun t => t.val.toOrderEmbedding
    let g₀ : T → Core B.part (Set.range ι) ↪ W := fun t => (g t).toEmbedding
    have hg : ∀ t v, corePart (g t v) = B.part v := fun t => t.property
    have hgcolor : ∀ t, Preserves Q Ccore D (g t).toEmbedding := fun t => t.val.map_color
    let H := Host B.part (Set.range ι) corePart T
    let HC : FaceColoring Colors H :=
      coloring B.part (Set.range ι) corePart B.color D g₀ fallback
    let partH : H → Fin N := Host.projection
    have hpartH : Monotone partH := Host.part_monotone
    let Hfin := normalizePartite HC partH hpartH
    let en : ColoredEmbedding Q HC Hfin.color :=
      denormalizationEmbedding Q HC partH hpartH
    refine ⟨Hfin, ?_⟩
    intro χ
    let χH : Finset H → K := fun s => χ (s.map en.toEmbedding)
    let χW : Finset W → K := fun s =>
      χH (s.map (coreEmbedding (T := T) B.part (Set.range ι) corePart))
    obtain ⟨φ, hφpart, hφcolor, c, hc⟩ := hRamsey χW
    have hφ : Preserves Q CS D φ.toEmbedding := by
      intro q hq hQ s hs
      exact hφcolor q hq hQ s hs
    let e : ColoredEmbedding Q Ccore D := {
      toOrderEmbedding := (expand B.part B.part_monotone ι).toOrderEmbedding.trans φ
      map_color := (expand_preserves (Q := Q) (C := B.color)
        B.part B.part_monotone ι).trans hφ }
    have hepart : ∀ v, corePart (e v) = B.part v := by
      intro v
      change ι (φ (expand B.part B.part_monotone ι v)).1 = B.part v
      rw [hφpart]
      exact expand_part B.part B.part_monotone ι v
    let t : T := ⟨e, hepart⟩
    let F : ColoredEmbedding Q B.color HC :=
      attachColoredEmbedding B.part (Set.range ι) corePart B.color D
        B.part_monotone g hg hgcolor fallback t
    have hFpart : ∀ v, partH (F v) = B.part v :=
      attach_part B.part (Set.range ι) corePart g₀ hg t
    let Fn : PartiteEmbedding Q B Hfin := {
      toColoredEmbedding := F.trans en
      map_part := fun v =>
        (denormalization_part Q HC partH hpartH (F v)).trans (hFpart v) }
    refine ⟨Fn, ?_⟩
    let φ₀ : (Σ j, S j) ↪ W := ⟨fun v => φ v, φ.injective⟩
    have hmono (f : U) : χH ((copyImage f.val).map F.toEmbedding) = c := by
      change χH ((copyImage f.val).map
        (attach B.part (Set.range ι) corePart g₀ t)) = c
      rw [map_copy_attach B.part B.part_monotone ι corePart g₀ t φ₀
        (fun _ => rfl) f]
      exact hc (partiteEdge (x f))
        (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩)
    intro f₁ f₂ hf₁ hf₂
    change χ ((copyImage f₁).map (F.toEmbedding.trans en.toEmbedding)) =
      χ ((copyImage f₂).map (F.toEmbedding.trans en.toEmbedding))
    rw [← Finset.map_map, ← Finset.map_map]
    exact (hmono ⟨f₁, hf₁⟩).trans (hmono ⟨f₂, hf₂⟩).symm
  · refine ⟨B, ?_⟩
    intro χ
    refine ⟨PartiteEmbedding.refl Q B, ?_⟩
    intro f _ hf _
    exact (hU ⟨⟨f, hf⟩⟩).elim

end

end GeneralUniformTuran.ColoredRamsey
