module

import GeneralUniformTuran.SelectorFaceColors
import GeneralUniformTuran.PartiteColoredRamsey
import GeneralUniformTuran.InputCylinder

/-!
# Fixed ordered colored copies and the original test family

These statements expose the same embedding in the order, color, and edge
conclusions. The dimension is chosen before the probability law or the edge
coloring. The input-cylinder check keeps the original native density premise.
-/

open GeneralUniformTuran GeneralUniformTuran.ConsecutiveSelector
open UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

section Colored

variable {r : ℕ} {V : Fin r → Type}

local instance (i : Fin r) : DecidableEq (V i) := Classical.decEq _

example {A : Type} [Fintype A] [Nonempty A]
    [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    (x : A → ∀ i, V i) (Colors : ℕ → Type)
    (color : ∀ q, Finset (Σ i, V i) → Colors q)
    (base : ∀ q, Finset (Fin r) → Colors q) (fallback : ∀ q, Colors q)
    (hedge : ∀ q, 0 < q → q < r → ∀ a I, I.card = q →
      color q (edgeFace x a I) = base q I)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Type} [Fintype Ω] (μ : FinLaw Ω)
        (X : Ω → UHypergraph r (Σ i, Fin m → V i)),
        (∀ e : Finset (Σ i, Fin m → V i), e.card = r →
          ρ ≤ μ.prob (fun ω => e ∈ (X ω).edges)) →
        ∃ φ : OrderedSource V ↪o OrderedHost V m,
          (∀ v, (φ v).fst = v.fst) ∧
          (∀ q, 0 < q → q < r → ∀ F : Finset (Σ i, V i), F.card = q →
            liftedFaceColor (color q) (base q) (fallback q) (F.map φ.toEmbedding) =
              color q F) ∧
          δ ≤ μ.prob (fun ω =>
            ∀ e ∈ (partiteGraph x).edges, e.map φ.toEmbedding ∈ (X ω).edges) :=
  exists_uniform_colored_ordered_partite_copy_bound x Colors color base fallback hedge hρ

end Colored

example {r : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {S : TestFamily r} {H : UHypergraph r V} {d η : ℝ}
    (hH : Dense S d η H)
    (P : (A : ProperCoordinate r) → (A.val → V) → Prop) :
    ∃ Q : TestSystem.Relations S V,
      (∀ x : Fin r ↪ V, x ∈ TestSystem.domain S Q ↔
        ∀ A ∈ faceInputMask S, P A (fun i => x i.val)) ∧
      d * (InputCylinder.cylinder S P).card - η * (Fintype.card V : ℝ) ^ r ≤
        (((InputCylinder.cylinder S P).filter
          (fun x => tupleImage x ∈ H.edges)).card : ℝ) := by
  refine ⟨InputCylinder.relations S P, ?_, InputCylinder.dense_cylinder_lower hH P⟩
  intro x
  rw [InputCylinder.domain_relations, InputCylinder.mem_cylinder]

end
