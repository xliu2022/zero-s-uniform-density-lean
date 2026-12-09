/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.OrderedColoredRamsey
public import GeneralUniformTuran.ColoredLawMesh

/-!
# Canonization of finite laws on ordered face-colored structures

We homogenize the full configuration law for every induced type of the
target on at most `K` vertices. Only types occurring in the target are
needed, so the structural color sets need not be finite. The selected copy
depends on the law but is fixed before a configuration is sampled. The
conclusion concerns actual restrictions of that law, without conditioning.
-/

@[expose] public section

namespace GeneralUniformTuran.ColoredLaw

open Finset ColoredRamsey UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

universe u

variable {Colors : ℕ → Type u}

/-- Increasing occurrences in the target of all orders at most `K`. -/
abbrev TypeIndex (A : FiniteColoredStructure Colors) (K : ℕ) :=
  Σ q : Fin (K + 1), Fin q.val ↪o Fin A.size

local instance (A : FiniteColoredStructure Colors) (K : ℕ) :
    Fintype (TypeIndex A K) := Fintype.ofFinite _

/-- The actual induced colored type of a target occurrence. -/
def inducedType (A : FiniteColoredStructure Colors) {K : ℕ} (i : TypeIndex A K) :
    FiniteColoredStructure Colors where
  size := i.1.val
  color := pullbackColoring A.color i.2.toEmbedding

def inducedEmbedding (Q : ℕ) (A : FiniteColoredStructure Colors) {K : ℕ}
    (i : TypeIndex A K) : ColoredEmbedding Q (inducedType A i).color A.color where
  toOrderEmbedding := i.2
  map_color := preserves_pullback Q A.color i.2.toEmbedding

theorem enumeration_copyImage {Q : ℕ} {A B : FiniteColoredStructure Colors}
    (f : ColoredEmbedding Q A.color B.color) :
    (copyImage f).orderEmbOfFin (copyImage_card f) = f.toOrderEmbedding := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro j
  exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩

/-- Extend the mesh color on `q`-sets arbitrarily to all finite sets. -/
def meshAt {r N : ℕ} (q M : ℕ) (ν : FinLaw (Configuration r N))
    (s : Finset (Fin N)) : Configuration r q → Fin (M + 1) :=
  if h : s.card = q then
    FinLaw.meshColor M (ν.restrict (s.orderEmbOfFin h).toEmbedding)
  else fun _ => 0

theorem meshAt_copyImage {Q r M : ℕ} {A B : FiniteColoredStructure Colors}
    (ν : FinLaw (Configuration r B.size)) (f : ColoredEmbedding Q A.color B.color) :
    meshAt A.size M ν (copyImage f) = FinLaw.meshColor M (ν.restrict f.toEmbedding) := by
  rw [meshAt, dite_eq_left (copyImage_card f), enumeration_copyImage]

/-- Full configuration mesh colors agree on any two same-type restrictions. -/
def MeshHomogeneous (Q : ℕ) (A : FiniteColoredStructure Colors) {r : ℕ}
    (ν : FinLaw (Configuration r A.size)) (K M : ℕ) : Prop :=
  ∀ q, q ≤ K → ∀ f g : Fin q ↪o Fin A.size,
    Preserves Q (pullbackColoring A.color f.toEmbedding) A.color g.toEmbedding →
      FinLaw.meshColor M (ν.restrict f.toEmbedding) =
        FinLaw.meshColor M (ν.restrict g.toEmbedding)

/-- Actual colored Ramsey gives a common mesh for all relevant induced
types on one copy of the target. -/
theorem exists_mesh_homogeneous_restriction (Q r K M : ℕ)
    (A : FiniteColoredStructure Colors) :
    ∃ B : FiniteColoredStructure Colors, ∀ ν : FinLaw (Configuration r B.size),
      ∃ f : ColoredEmbedding Q A.color B.color,
        MeshHomogeneous Q A (ν.restrict f.toEmbedding) K M := by
  let P : TypeIndex A K → FiniteColoredStructure Colors := inducedType A
  let C : TypeIndex A K → Type := fun i => Configuration r i.1.val → Fin (M + 1)
  obtain ⟨B, hB⟩ := exists_finitely_colored_ramsey Q P C A
  refine ⟨B, ?_⟩
  intro ν
  let χ : (i : TypeIndex A K) → Finset (Fin B.size) → C i :=
    fun i => meshAt i.1.val M ν
  obtain ⟨f, hf⟩ := hB χ
  refine ⟨f, ?_⟩
  intro q hq g h htype
  let i : TypeIndex A K := ⟨⟨q, by omega⟩, g⟩
  let g' : ColoredEmbedding Q (P i).color A.color := inducedEmbedding Q A i
  let h' : ColoredEmbedding Q (P i).color A.color :=
    ⟨h, htype⟩
  obtain ⟨c, hc⟩ := hf i
  have hmesh := (hc g').trans (hc h').symm
  change meshAt (P i).size M ν (copyImage (g'.trans f)) =
    meshAt (P i).size M ν (copyImage (h'.trans f)) at hmesh
  rw [meshAt_copyImage, meshAt_copyImage] at hmesh
  rw [FinLaw.restrict_restrict, FinLaw.restrict_restrict]
  exact hmesh

/-- The full colored canonization statement. The host is chosen before
the law, and the copy is chosen before sampling. Both total variation and
every `[0,1]`-valued test are controlled for same-type substructures. -/
theorem exists_colored_law_canonization (Q r K : ℕ)
    (A : FiniteColoredStructure Colors) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FiniteColoredStructure Colors, ∀ ν : FinLaw (Configuration r B.size),
      ∃ f : ColoredEmbedding Q A.color B.color,
        ∀ q, q ≤ K → ∀ g h : Fin q ↪o Fin A.size,
          Preserves Q (pullbackColoring A.color g.toEmbedding) A.color h.toEmbedding →
            variation ((ν.restrict f.toEmbedding).restrict g.toEmbedding)
                ((ν.restrict f.toEmbedding).restrict h.toEmbedding) ≤ ε ∧
              ∀ test : Configuration r q → ℝ,
                (∀ x, test x ∈ Set.Icc (0 : ℝ) 1) →
                  |((ν.restrict f.toEmbedding).restrict g.toEmbedding).expect test -
                    ((ν.restrict f.toEmbedding).restrict h.toEmbedding).expect test| ≤ ε := by
  obtain ⟨M, hM, hmesh⟩ := exists_uniform_mesh r K hε
  obtain ⟨B, hB⟩ := exists_mesh_homogeneous_restriction Q r K M A
  refine ⟨B, ?_⟩
  intro ν
  obtain ⟨f, hf⟩ := hB ν
  refine ⟨f, ?_⟩
  intro q hq g h htype
  have heq := hf q hq g h htype
  constructor
  · have hv := variation_close_of_mesh_eq hM _ _ heq
    have hbound := hmesh q hq
    linarith
  · intro test htest
    exact (test_close_of_mesh_eq hM _ _ heq test htest).trans (hmesh q hq)

end

end GeneralUniformTuran.ColoredLaw
