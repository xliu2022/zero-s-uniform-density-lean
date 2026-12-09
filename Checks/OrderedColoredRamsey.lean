module

import GeneralUniformTuran.OrderedColoredRamsey

/-!
# Unconditional ordered colored Ramsey statements

The checks expose the actual order embedding and every face-color identity.
They retain the order of quantifiers: the finite host precedes the arbitrary
copy coloring. Empty structures, zero protected arity, empty families of
source patterns, and arbitrary structural color alphabets are permitted.
-/

open GeneralUniformTuran GeneralUniformTuran.ColoredRamsey
open Finset

universe u

variable {Colors : ℕ → Type u}

/-- No finite-color assumption is imposed on the structural alphabets. -/
example (Q : ℕ) (A B : FiniteColoredStructure Colors)
    (K : Type*) [Fintype K] [Nonempty K] :
    ∃ C : FiniteColoredStructure Colors, ∀ χ : Finset (Fin C.size) → K,
      ∃ φ : Fin B.size ↪o Fin C.size,
        (∀ q, 0 < q → q ≤ Q → ∀ s : Finset (Fin B.size), s.card = q →
          C.color q (s.map φ.toEmbedding) = B.color q s) ∧
        ∃ c : K, ∀ ψ : Fin A.size ↪o Fin B.size,
          (∀ q, 0 < q → q ≤ Q → ∀ s : Finset (Fin A.size), s.card = q →
            B.color q (s.map ψ.toEmbedding) = A.color q s) →
          χ (Finset.univ.map (ψ.trans φ).toEmbedding) = c := by
  obtain ⟨C, hC⟩ := exists_colored_ramsey Q A B K
  refine ⟨C, ?_⟩
  intro χ
  obtain ⟨f, c, hf⟩ := hC χ
  refine ⟨f.toOrderEmbedding, f.map_color, c, ?_⟩
  intro ψ hψ
  exact hf ⟨ψ, hψ⟩

/-- At protected arity zero the result is the ordered set Ramsey statement. -/
example (A B : FiniteColoredStructure Colors)
    (K : Type*) [Fintype K] [Nonempty K] :
    ∃ C : FiniteColoredStructure Colors, ∀ χ : Finset (Fin C.size) → K,
      ∃ φ : Fin B.size ↪o Fin C.size, ∃ c : K,
        ∀ ψ : Fin A.size ↪o Fin B.size,
          χ (Finset.univ.map (ψ.trans φ).toEmbedding) = c := by
  obtain ⟨C, hC⟩ := exists_colored_ramsey 0 A B K
  refine ⟨C, ?_⟩
  intro χ
  obtain ⟨f, c, hf⟩ := hC χ
  refine ⟨f.toOrderEmbedding, c, ?_⟩
  intro ψ
  exact hf ⟨ψ, by intro q hq hQ; omega⟩

/-- An empty target is allowed without an artificial nonemptiness premise. -/
example (Q : ℕ) (A : FiniteColoredStructure Colors)
    (K : Type*) [Fintype K] [Nonempty K] :
    ∃ C : FiniteColoredStructure Colors, ∀ χ : Finset (Fin C.size) → K,
      ∃ f : ColoredEmbedding Q
        (fun q (_ : Finset (Fin 0)) => A.color q ∅) C.color,
        ∃ c : K, ∀ g : ColoredEmbedding Q A.color
          (fun q (_ : Finset (Fin 0)) => A.color q ∅),
          χ (copyImage (g.trans f)) = c :=
  exists_colored_ramsey Q A ⟨0, fun q _ => A.color q ∅⟩ K

/-- The finite partite step is a theorem, not a new premise of Ramsey. -/
example (Q : ℕ) (A : FiniteColoredStructure Colors)
    (K : Type*) [Fintype K] [Nonempty K] (N : ℕ) :
    ∀ B : FinitePartiteStructure Colors N, ∀ ι : Fin A.size ↪o Fin N,
      ∃ C : FinitePartiteStructure Colors N, ∀ χ : Finset (Fin C.size) → K,
        ∃ f : PartiteEmbedding Q B C,
          CanonicalAt (Q := Q) (C := B.color) B.part ι
            (fun s => χ (s.map f.toEmbedding)) :=
  hasCanonicalExtensions Q A K N

/-- Simultaneous homogeneity allows any finite index type, including an empty one. -/
example (Q : ℕ) {ι : Type*} [Fintype ι]
    (P : ι → FiniteColoredStructure Colors) (K : ι → Type*)
    [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] (B : FiniteColoredStructure Colors) :
    ∃ C : FiniteColoredStructure Colors,
      ∀ χ : (i : ι) → Finset (Fin C.size) → K i,
        ∃ f : ColoredEmbedding Q B.color C.color,
          ∀ i, ∃ c : K i, ∀ g : ColoredEmbedding Q (P i).color B.color,
            χ i (copyImage (g.trans f)) = c :=
  exists_finitely_colored_ramsey Q P K B
