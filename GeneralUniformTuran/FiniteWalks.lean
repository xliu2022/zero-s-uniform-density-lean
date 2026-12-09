module

public import GeneralUniformTuran.PartitionCriterion
public import Mathlib.Logic.Function.Iterate

/-!
# Acyclicity from injectivity of bounded walks

A nonempty directed cycle supplies walks of every prescribed finite length.
Consequently, on at most `s` vertices, requiring every `s`-step directed walk
to be injective rules out every directed cycle. No rank function or acyclicity
certificate is assumed.
-/

@[expose] public section

namespace GeneralUniformTuran.FiniteWalks

universe u

variable {α : Type u}

/-- Keep following edges towards a cycle's base point, and start another
traversal whenever that point is reached. The result is an actual infinite walk. -/
theorem exists_infinite_walk_of_cycle {R : α → α → Prop} {a : α}
    (hcycle : Relation.TransGen R a a) :
    ∃ w : ℕ → α, w 0 = a ∧ ∀ n, R (w n) (w (n + 1)) := by
  classical
  let T := {b : α // Relation.ReflTransGen R b a}
  have hstep : ∀ b : T, ∃ c : T, R b.val c.val := by
    intro b
    obtain ⟨c, hbc, hca⟩ := Relation.TransGen.head'_iff.mp
      (Relation.TransGen.trans_right b.property hcycle)
    exact ⟨⟨c, hca⟩, hbc⟩
  choose next hnext using hstep
  let start : T := ⟨a, Relation.ReflTransGen.refl⟩
  refine ⟨fun n => ((next^[n]) start).val, rfl, ?_⟩
  intro n
  change R ((next^[n]) start).val ((next^[n + 1]) start).val
  rw [Function.iterate_succ_apply']
  exact hnext ((next^[n]) start)

/-- A cycle gives a directed walk with exactly the requested number of steps. -/
theorem exists_walk_of_cycle {R : α → α → Prop} {a : α}
    (hcycle : Relation.TransGen R a a) (s : ℕ) :
    ∃ w : Fin (s + 1) → α, w 0 = a ∧
      ∀ i : Fin s, R (w i.castSucc) (w i.succ) := by
  obtain ⟨w, hw0, hstep⟩ := exists_infinite_walk_of_cycle hcycle
  exact ⟨fun i => w i.val, hw0, fun i => hstep i.val⟩

/-- On at most `s` vertices, an injective `s`-step walk would need one vertex
too many. Since every cycle gives such a walk, there can be no cycle. -/
theorem acyclic_of_injective_walks [Fintype α] (R : α → α → Prop) (s : ℕ)
    (hcard : Fintype.card α ≤ s)
    (hwalk : ∀ w : Fin (s + 1) → α,
      (∀ i : Fin s, R (w i.castSucc) (w i.succ)) → Function.Injective w) :
    Acyclic R := by
  intro a hcycle
  obtain ⟨w, _, hsteps⟩ := exists_walk_of_cycle hcycle s
  have hbound : s + 1 ≤ Fintype.card α := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective w (hwalk w hsteps)
  exact Nat.not_succ_le_self s (hbound.trans hcard)

end GeneralUniformTuran.FiniteWalks
