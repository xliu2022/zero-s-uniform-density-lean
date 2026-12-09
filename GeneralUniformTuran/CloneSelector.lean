/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.CloneSplitting
public import GeneralUniformTuran.PositionSelector
public import GeneralUniformTuran.SimultaneousSelector

/-!
# A common positive bound for every fully split variant

The original graph need not be position-consistent. Splitting each vertex
by its edge positions makes it so. The position selector and finite-family
simultaneous selection give one colored copy on which every permutation of
the clone assignments has its own uniform positive probability bound.

This is the fully split starting point for inverse splitting. It does not
assert a positive bound for the unsplit graph or for the intersection of all
the split-variant events.
-/

@[expose] public section

namespace GeneralUniformTuran.CloneSplitting

open UniformTuran UniformTuran.Probability PositionPartiteModel Selector
open scoped Classical

noncomputable section

variable {r : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
variable {Colors : ℕ → Type*}

local instance : DecidableEq (SplitHost V r) := LinearOrder.toDecidableEq

/-- The clone variants each satisfy the actual distribution property. -/
theorem distributionProperty (G : UHypergraph r V)
    (C : FaceColoring Colors V) (base : ∀ q, Finset (Fin r) → Colors q)
    (fallback : ∀ q, Colors q) (hpattern : CommonPattern G C base)
    (σ : V → Equiv.Perm (Fin r)) :
    DistributionProperty (r - 1) (CloneStructures.coloring C (fun _ => r) fallback)
      (graph G σ) :=
  PositionPartiteModel.distributionProperty (graph G σ) (position σ) (positionMap G σ)
    _ base (commonPattern G σ C base fallback hpattern)

/-- One host, one positive bound and one colored copy work for every permutation
of the position clones. Each variant has its own event and probability. -/
theorem exists_simultaneous_split_copy_bound (G : UHypergraph r V)
    (C : FaceColoring Colors V) (base : ∀ q, Finset (Fin r) → Colors q)
    (fallback : ∀ q, Colors q) (hpattern : CommonPattern G C base)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ B : FiniteColoredStructure Colors, ∃ δ : ℝ, 0 < δ ∧
      ∀ ν : FinLaw (Configuration r B.size), EdgeMarginals ν ρ →
        ∃ f : ColoredEmbedding (r - 1)
            (CloneStructures.coloring C (fun _ => r) fallback) B.color,
          ∀ σ : V → Equiv.Perm (Fin r),
            δ ≤ ν.prob (copyEvent (graph G σ) f.toEmbedding) := by
  exact DistributionProperty.simultaneous
    (fun σ => distributionProperty G C base fallback hpattern σ) ρ hρ hρ₁

end

end GeneralUniformTuran.CloneSplitting
