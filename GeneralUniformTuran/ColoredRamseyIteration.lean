/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ColoredCopies

/-!
# Finite iteration of the partite construction

This is the finite induction used after constructing a one-projection
extension. At each stage an actual part-preserving embedding is chosen.
Canonicality obtained at earlier projections survives composition. The
extension hypothesis is stated explicitly; this file does not assert that
the extension has already been constructed.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredRamsey

open Finset

universe u

variable {Colors : ℕ → Type u} {Q N : ℕ}
variable {A : FiniteColoredStructure Colors} {K : Type*}

/-- Each specified part projection has a finite extension making that
projection canonical inside a copy of the source. -/
def HasCanonicalExtensions (Q : ℕ) (A : FiniteColoredStructure Colors)
    (K : Type*) (N : ℕ) : Prop :=
  ∀ B : FinitePartiteStructure Colors N, ∀ ι : Fin A.size ↪o Fin N,
    ∃ C : FinitePartiteStructure Colors N, ∀ χ : Finset (Fin C.size) → K,
      ∃ f : PartiteEmbedding Q B C,
        CanonicalAt (Q := Q) (C := B.color) B.part ι
          (fun s => χ (s.map f.toEmbedding))

/-- Iterating over an arbitrary finite set of projections keeps every
previously established equality of copy colors. -/
theorem exists_canonical_on_finset
    (hstep : HasCanonicalExtensions Q A K N)
    (B : FinitePartiteStructure Colors N)
    (S : Finset (Fin A.size ↪o Fin N)) :
    ∃ C : FinitePartiteStructure Colors N, ∀ χ : Finset (Fin C.size) → K,
      ∃ f : PartiteEmbedding Q B C,
        ∀ ι ∈ S, CanonicalAt (Q := Q) (C := B.color) B.part ι
          (fun s => χ (s.map f.toEmbedding)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨B, fun _ => ⟨PartiteEmbedding.refl Q B, by simp⟩⟩
  | @insert ι S hι ih =>
    obtain ⟨C₀, hC₀⟩ := ih
    obtain ⟨C₁, hC₁⟩ := hstep C₀ ι
    refine ⟨C₁, ?_⟩
    intro χ
    obtain ⟨g, hg⟩ := hC₁ χ
    obtain ⟨f, hf⟩ := hC₀ (fun s => χ (s.map g.toEmbedding))
    refine ⟨f.trans g, ?_⟩
    intro κ hκ
    rcases Finset.mem_insert.mp hκ with rfl | hκ
    · have h := canonicalAt_pullback f.toColoredEmbedding f.map_part hg
      simpa only [PartiteEmbedding.trans_toEmbedding, ← Finset.map_map] using h
    · simpa only [PartiteEmbedding.trans_toEmbedding, ← Finset.map_map] using hf κ hκ

/-- There are only finitely many increasing part projections, so finite
iteration makes the color of every transversal copy depend only on its
part projection. -/
theorem exists_canonical_all
    (hstep : HasCanonicalExtensions Q A K N)
    (B : FinitePartiteStructure Colors N) :
    ∃ C : FinitePartiteStructure Colors N, ∀ χ : Finset (Fin C.size) → K,
      ∃ f : PartiteEmbedding Q B C,
        ∀ ι : Fin A.size ↪o Fin N,
          CanonicalAt (Q := Q) (C := B.color) B.part ι
            (fun s => χ (s.map f.toEmbedding)) := by
  classical
  let : Fintype (Fin A.size ↪o Fin N) := Fintype.ofFinite _
  obtain ⟨C, hC⟩ := exists_canonical_on_finset hstep B Finset.univ
  refine ⟨C, ?_⟩
  intro χ
  obtain ⟨f, hf⟩ := hC χ
  exact ⟨f, fun ι => hf ι (Finset.mem_univ ι)⟩

end GeneralUniformTuran.ColoredRamsey
