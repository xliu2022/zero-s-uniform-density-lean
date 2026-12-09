/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.SelectorFaceColors
public import GeneralUniformTuran.SelectorModel
public import GeneralUniformTuran.ColoredJointExtension
public import UniformTuran.InducedDensity

/-!
# The consecutive-position distribution property

The Hales--Jewett selector already supplies an increasing colored copy. Here
its actual word host is enumerated by `Fin`, and a configuration law is pulled
back along that enumeration. This gives the distribution property used in the
interval and order arguments, with the same edge event and with its host and
positive bound chosen before the law.
-/

@[expose] public section

namespace GeneralUniformTuran.ConsecutiveSelector

open UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

variable {r : ℕ} {A : Type*} {V : Fin r → Type*}

local instance (i : Fin r) : DecidableEq (V i) := Classical.decEq _

local instance [∀ i, DecidableEq (V i)] : DecidableEq (OrderedSource V) :=
  inferInstanceAs (DecidableEq (Σ i, V i))

local instance [∀ i, DecidableEq (V i)] (m : ℕ) : DecidableEq (OrderedHost V m) :=
  inferInstanceAs (DecidableEq (Σ i, Fin m → V i))

/-- Every finite consecutive partite graph whose edges have the prescribed
proper-face colors has the distribution property. Isolated vertices in the
parts are included in the actual colored copy. -/
theorem distributionProperty [Fintype A] [Nonempty A]
    [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    (x : A → ∀ i, V i) (Colors : ℕ → Type*)
    (color : FaceColoring Colors (OrderedSource V))
    (base : ∀ q, Finset (Fin r) → Colors q) (fallback : ∀ q, Colors q)
    (hedge : ∀ q, 0 < q → q < r → ∀ a I, I.card = q →
      color q (edgeFace x a I) = base q I) :
    Selector.DistributionProperty (r - 1) color (partiteGraph x) := by
  intro ρ hρ _
  obtain ⟨m, _hm, δ, hδ, hhost⟩ :=
    exists_uniform_colored_ordered_partite_copy_bound x Colors color base fallback hedge hρ
  let D : FaceColoring Colors (OrderedHost V m) :=
    fun q => liftedFaceColor (color q) (base q) (fallback q)
  let B := ColoredRamsey.normalize D
  let g := ColoredRamsey.normalizeFrom (r - 1) D
  refine ⟨B, δ, hδ, ?_⟩
  intro ν hν
  let X : Configuration r B.size → UHypergraph r (OrderedHost V m) :=
    fun ω => ω.toHypergraph.induced g.toEmbedding
  have hmarginal : ∀ e : Finset (OrderedHost V m), e.card = r →
      ρ ≤ ν.prob (fun ω => e ∈ (X ω).edges) := by
    intro e he
    have he' : (e.map g.toEmbedding).card = r := by simpa using he
    have hprob := hν (⟨e.map g.toEmbedding, he'⟩ : RSubset r B.size)
    apply hprob.trans_eq
    apply ν.prob_congr
    intro ω
    simpa only [X, UHypergraph.mem_induced, he, true_and] using
      (Configuration.mem_toHypergraph ω ⟨e.map g.toEmbedding, he'⟩).symm
  obtain ⟨φ, _hpart, hcolor, hprob⟩ := hhost ν X hmarginal
  let f : ColoredEmbedding (r - 1) color D :=
    { toOrderEmbedding := φ
      map_color := by
        intro q hq hqr s hs
        exact hcolor q hq (by omega) s hs }
  let φ' : (Σ i, V i) ↪ (Σ i, Fin m → V i) := φ.toEmbedding
  let g' : (Σ i, Fin m → V i) ↪ Fin B.size := g.toEmbedding
  refine ⟨f.trans g, hprob.trans_eq ?_⟩
  apply ν.prob_congr
  intro ω
  constructor
  · intro h e he
    have hmem := (UHypergraph.mem_induced.mp (h e he)).2
    change (e.map φ.toEmbedding).map g.toEmbedding ∈ ω.toHypergraph.edges at hmem
    rw [Finset.map_map] at hmem
    exact hmem
  · intro h e he
    apply UHypergraph.mem_induced.mpr
    refine ⟨?_, ?_⟩
    · change (e.map φ').card = r
      rw [Finset.card_map]
      exact (partiteGraph x).uniform e he
    · change (e.map φ').map g' ∈ ω.toHypergraph.edges
      rw [Finset.map_map]
      exact h e he

end

end GeneralUniformTuran.ConsecutiveSelector
