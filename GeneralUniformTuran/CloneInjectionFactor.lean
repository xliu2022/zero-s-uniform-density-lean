/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.CloneSelector
public import UniformTuran.Probability.OrderInvariance

/-!
# Factoring injections into clone blocks

Each injection into a larger block factors into a permutation of the source
clones followed by the increasing enumeration of its image. Applying this
independently at every original vertex gives one actual colored block embedding.
-/

@[expose] public section

namespace GeneralUniformTuran.ClonePlacement

open UniformTuran
open scoped Classical

noncomputable section

variable {V : Type*} {r M : ℕ}

/-- Each block injection is a permutation followed by an increasing injection. -/
theorem exists_block_factor (s : V → Fin r ↪ Fin M) :
    ∃ σ : V → Equiv.Perm (Fin r), ∃ f : V → Fin r ↪o Fin M,
      ∀ v i, f v (σ v i) = s v i := by
  choose σ f hf using fun v => OrderInvariance.factor_injection (s v)
  refine ⟨σ, f, ?_⟩
  intro v i
  exact congrArg (fun g : Fin r ↪ Fin M => g i) (hf v)

@[simp] theorem card_cloneHost [Fintype V] (m : ℕ) :
    Fintype.card (CloneStructures.Host V (fun _ => m)) = Fintype.card V * m := by
  change Fintype.card (Σ _v : V, Fin m) = _
  simp

end

end GeneralUniformTuran.ClonePlacement
