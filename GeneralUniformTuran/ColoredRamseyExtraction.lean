/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ColoredRamseyIteration
public import GeneralUniformTuran.ColoredRamseyTemplate
public import UniformTuran.FiniteRamsey

/-!
# The ordinary Ramsey extraction after partite canonicalization

Once colors of transversal copies depend only on their part projections,
the ordinary finite Ramsey theorem selects the parts of the target. Empty
projection fibers are assigned a default color. The target must actually
be planted over every increasing list of its parts; this is an explicit
hypothesis here, to be supplied by the initial construction.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredRamsey

open Finset UniformTuran
open scoped Classical

universe u v

/-- Ordinary set Ramsey, expressed using increasing parametrizations. -/
theorem finite_uniform_orderEmbeddings (a b : ℕ) (K : Type*) [Fintype K] :
    ∃ N, max b a ≤ N ∧ ∀ χ : (Fin a ↪o Fin N) → K,
      ∃ f : Fin b ↪o Fin N, ∃ c : K,
        ∀ g : Fin a ↪o Fin b, χ (g.trans f) = c := by
  classical
  obtain ⟨N, hN, hRamsey⟩ := FiniteRamsey.finite_uniform_embedding a b K
  refine ⟨N, hN, ?_⟩
  intro χ
  obtain ⟨f, c, hf⟩ := hRamsey (fun e => χ (e.val.orderEmbOfFin e.property))
  refine ⟨f, c, ?_⟩
  intro g
  let e : RSubset a b := ⟨Finset.univ.map g.toEmbedding, by simp⟩
  have hparam : (RSubset.map f.toEmbedding e).val.orderEmbOfFin
      (RSubset.map f.toEmbedding e).property = g.trans f := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro j
    exact Finset.mem_map.mpr ⟨g j,
      Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩, rfl⟩
  simpa only [hparam] using hf e

variable {Colors : ℕ → Type u} {V : Type v} [LinearOrder V]
variable {Q N : ℕ} {A B : FiniteColoredStructure Colors}
variable {C : FaceColoring Colors V} {K : Type*} [Nonempty K]

/-- A projection receives the common color of its copies, if any. -/
noncomputable def projectionColor (Q : ℕ) (A : FiniteColoredStructure Colors)
    (C : FaceColoring Colors V) (part : V → Fin N) (χ : Finset V → K)
    (ι : Fin A.size ↪o Fin N) : K :=
  if h : ∃ f : ColoredEmbedding Q A.color C, CopyOver part ι f then
    χ (copyImage h.choose)
  else Classical.choice ‹Nonempty K›

theorem projectionColor_eq {part : V → Fin N} {χ : Finset V → K}
    {ι : Fin A.size ↪o Fin N}
    (hχ : CanonicalAt (Q := Q) (C := C) part ι χ)
    (f : ColoredEmbedding Q A.color C) (hf : CopyOver part ι f) :
    projectionColor Q A C part χ ι = χ (copyImage f) := by
  classical
  unfold projectionColor
  split
  next h => exact hχ h.choose f h.choose_spec hf
  next h => exact False.elim (h ⟨f, hf⟩)

/-- A target copy over a homogeneous list of parts is monochromatic for
all its colored source copies. -/
theorem monochromatic_copy_of_canonical
    (hRamsey : ∀ χ : (Fin A.size ↪o Fin N) → K,
      ∃ ι : Fin B.size ↪o Fin N, ∃ c : K,
        ∀ g : Fin A.size ↪o Fin B.size, χ (g.trans ι) = c)
    (part : V → Fin N)
    (hplant : ∀ ι : Fin B.size ↪o Fin N,
      ∃ f : ColoredEmbedding Q B.color C, CopyOver part ι f)
    (χ : Finset V → K)
    (hχ : ∀ ι : Fin A.size ↪o Fin N,
      CanonicalAt (Q := Q) (C := C) part ι χ) :
    ∃ f : ColoredEmbedding Q B.color C, ∃ c : K,
      ∀ g : ColoredEmbedding Q A.color B.color,
        χ (copyImage (g.trans f)) = c := by
  classical
  obtain ⟨ι, c, hι⟩ := hRamsey (projectionColor Q A C part χ)
  obtain ⟨f, hf⟩ := hplant ι
  refine ⟨f, c, ?_⟩
  intro g
  have hgf : CopyOver part (g.toOrderEmbedding.trans ι) (g.trans f) :=
    fun j => hf (g j)
  rw [← projectionColor_eq (hχ _) (g.trans f) hgf]
  exact hι g.toOrderEmbedding

/-- Assemble finite iteration, the actual planted template, and ordinary
Ramsey. The sole remaining input is the one-projection extension. -/
theorem exists_colored_ramsey_of_extensions [Fintype K]
    (hstep : ∀ N, HasCanonicalExtensions Q A K N) :
    ∃ C : FiniteColoredStructure Colors, ∀ χ : Finset (Fin C.size) → K,
      ∃ f : ColoredEmbedding Q B.color C.color, ∃ c : K,
        ∀ g : ColoredEmbedding Q A.color B.color,
          χ (copyImage (g.trans f)) = c := by
  classical
  obtain ⟨N, _, hN⟩ := finite_uniform_orderEmbeddings A.size B.size K
  let T := initialTemplate B N (fun q => B.color q ∅)
  obtain ⟨U, hU⟩ := exists_canonical_all (hstep N) T
  refine ⟨U.toFiniteColoredStructure, ?_⟩
  intro χ
  obtain ⟨h, hh⟩ := hU χ
  obtain ⟨f, c, hf⟩ := monochromatic_copy_of_canonical hN T.part
    (initialTemplate_hasCopyOver Q B N (fun q => B.color q ∅))
    (fun s => χ (s.map h.toEmbedding)) hh
  refine ⟨f.trans h.toColoredEmbedding, c, ?_⟩
  intro g
  simpa only [copyImage_trans, ColoredEmbedding.trans_toEmbedding, ← Finset.map_map]
    using hf g

end GeneralUniformTuran.ColoredRamsey
