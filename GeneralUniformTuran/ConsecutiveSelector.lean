/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.SelectorDHJ
public import UniformTuran.Basic

/-!
# From a combinatorial line to an actual partite copy

An edge alphabet specifies one vertex in each of the `r` parts. A word in the
edge alphabet specifies an edge between the word powers of those parts. Every
nontrivial combinatorial line induces an injective map of all original
vertices, preserves their parts, and sends each original edge to the word edge
indexed by the corresponding letter on the line.

Combining this identity with the proved DHJ probability selector gives a
uniform positive probability for one fixed actual partite copy in an
arbitrarily dependent random hypergraph. The statements here concern the
underlying hypergraph. Preservation of orders and higher-face colors is a
separate step of the full consecutive-position selector.
-/

@[expose] public section

namespace GeneralUniformTuran.ConsecutiveSelector

open Finset Combinatorics UniformTuran UniformTuran.Probability
open scoped Classical

noncomputable section

variable {r m : ℕ} {A : Type*} {V : Fin r → Type*}

/-- One edge, given by one vertex in every part. -/
def partiteEdge (v : ∀ i, V i) : Finset (Σ i, V i) :=
  Finset.univ.map ⟨fun i => ⟨i, v i⟩, fun _ _ h => congrArg Sigma.fst h⟩

@[simp] theorem card_partiteEdge (v : ∀ i, V i) : (partiteEdge v).card = r := by
  simp [partiteEdge]

/-- The finite hypergraph encoded by the edge alphabet. Repeated descriptions
of one edge are harmless. -/
def partiteGraph [Fintype A] (x : A → ∀ i, V i) : UHypergraph r (Σ i, V i) where
  edges := Finset.univ.image (fun a => partiteEdge (x a))
  uniform := by
    intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    exact card_partiteEdge _

/-- Reading a word of edges in one vertex part. -/
def wordVertices (x : A → ∀ i, V i) (w : Fin m → A) (i : Fin r) : Fin m → V i :=
  fun j => x (w j) i

/-- The `r`-edge associated to a word of original edges. -/
def wordEdge (x : A → ∀ i, V i) (w : Fin m → A) :
    Finset (Σ i, Fin m → V i) := partiteEdge (wordVertices x w)

@[simp] theorem card_wordEdge (x : A → ∀ i, V i) (w : Fin m → A) :
    (wordEdge x w).card = r := card_partiteEdge _

/-- A variable coordinate makes the induced map injective in each part. -/
def linePartEmbedding (x : A → ∀ i, V i) (l : Line A (Fin m)) (i : Fin r) :
    V i ↪ (Fin m → V i) where
  toFun v j := (l.idxFun j).elim v (fun a => x a i)
  inj' := by
    intro v v' h
    obtain ⟨j, hj⟩ := l.proper
    have heq := congrFun h j
    simpa [hj] using heq

/-- The line induces one injective map on the entire vertex set, including
isolated vertices. -/
def lineVertexEmbedding (x : A → ∀ i, V i) (l : Line A (Fin m)) :
    (Σ i, V i) ↪ (Σ i, Fin m → V i) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl _) (linePartEmbedding x l)

@[simp] theorem lineVertexEmbedding_part (x : A → ∀ i, V i)
    (l : Line A (Fin m)) (v : Σ i, V i) :
    (lineVertexEmbedding x l v).fst = v.fst := rfl

@[simp] theorem linePartEmbedding_edgeVertex (x : A → ∀ i, V i)
    (l : Line A (Fin m)) (a : A) (i : Fin r) :
    linePartEmbedding x l i (x a i) = wordVertices x (l a) i := by
  funext j
  cases h : l.idxFun j <;> simp [linePartEmbedding, wordVertices, Line.coe_apply, h]

/-- The key deterministic identity: the image of an original edge is exactly
the word edge on the chosen combinatorial line. -/
theorem map_partiteEdge (x : A → ∀ i, V i) (l : Line A (Fin m)) (a : A) :
    (partiteEdge (x a)).map (lineVertexEmbedding x l) = wordEdge x (l a) := by
  unfold partiteEdge wordEdge
  rw [Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro i
  change (⟨i, linePartEmbedding x l i (x a i)⟩ : Σ i, Fin m → V i) =
    ⟨i, wordVertices x (l a) i⟩
  rw [linePartEmbedding_edgeVertex]

/-- Words whose associated edge is present in a particular host. -/
def presentWords [Fintype A] (x : A → ∀ i, V i)
    (H : UHypergraph r (Σ i, Fin m → V i)) : Finset (Fin m → A) :=
  Finset.univ.filter (fun w => wordEdge x w ∈ H.edges)

@[simp] theorem mem_presentWords [Fintype A] (x : A → ∀ i, V i)
    (H : UHypergraph r (Σ i, Fin m → V i)) (w : Fin m → A) :
    w ∈ presentWords x H ↔ wordEdge x w ∈ H.edges := by
  simp [presentWords]

/-- Every letter of a line being present is equivalent to every edge of the
same fixed embedded hypergraph being present. -/
theorem line_present_iff_copy [Fintype A] (x : A → ∀ i, V i)
    (l : Line A (Fin m)) (H : UHypergraph r (Σ i, Fin m → V i)) :
    (∀ a, l a ∈ presentWords x H) ↔
      ∀ e ∈ (partiteGraph x).edges, e.map (lineVertexEmbedding x l) ∈ H.edges := by
  constructor
  · intro h e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    rw [map_partiteEdge]
    exact (mem_presentWords x H _).mp (h a)
  · intro h a
    apply (mem_presentWords x H _).mpr
    rw [← map_partiteEdge]
    exact h _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)

/-- A fixed genuine partite embedding has uniformly positive probability of
preserving every edge. Only the marginals of word edges are required. -/
theorem exists_partite_copy_probability [Fintype A] [Nonempty A]
    (x : A → ∀ i, V i) {Ω : Type*} [Fintype Ω] {ρ : ℝ} (hρ : 0 < ρ)
    (hm : SelectorDHJ.dimension (Fintype.card A) ρ ≤ m)
    (μ : FinLaw Ω) (X : Ω → UHypergraph r (Σ i, Fin m → V i))
    (hmarginal : ∀ w, ρ ≤ μ.prob (fun ω => wordEdge x w ∈ (X ω).edges)) :
    ∃ φ : (Σ i, V i) ↪ (Σ i, Fin m → V i),
      (∀ v, (φ v).fst = v.fst) ∧
      SelectorDHJ.lineProbability (Fintype.card A) m ρ ≤
        μ.prob (fun ω => ∀ e ∈ (partiteGraph x).edges, e.map φ ∈ (X ω).edges) := by
  obtain ⟨l, hl⟩ := SelectorDHJ.exists_line_probability hρ hm μ
    (fun ω => presentWords x (X ω)) (by simpa using hmarginal)
  refine ⟨lineVertexEmbedding x l, lineVertexEmbedding_part x l, ?_⟩
  rwa [μ.prob_congr (fun ω => line_present_iff_copy x l (X ω))] at hl

/-- A host size and a positive copy bound are chosen before the random host
law. This is the uncolored partite form of the consecutive-position selector. -/
theorem exists_uniform_partite_copy_bound [Fintype A] [Nonempty A]
    (x : A → ∀ i, V i) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Type*} [Fintype Ω] (μ : FinLaw Ω)
        (X : Ω → UHypergraph r (Σ i, Fin m → V i)),
        (∀ e : Finset (Σ i, Fin m → V i), e.card = r →
          ρ ≤ μ.prob (fun ω => e ∈ (X ω).edges)) →
        ∃ φ : (Σ i, V i) ↪ (Σ i, Fin m → V i),
          (∀ v, (φ v).fst = v.fst) ∧
          δ ≤ μ.prob (fun ω =>
            ∀ e ∈ (partiteGraph x).edges, e.map φ ∈ (X ω).edges) := by
  refine ⟨SelectorDHJ.dimension (Fintype.card A) ρ, SelectorDHJ.dimension_pos _ _,
    SelectorDHJ.lineProbability (Fintype.card A)
      (SelectorDHJ.dimension (Fintype.card A) ρ) ρ,
    SelectorDHJ.lineProbability_pos _ _ hρ, ?_⟩
  intro Ω _ μ X hmarginal
  exact exists_partite_copy_probability x hρ le_rfl μ X
    (fun w => hmarginal (wordEdge x w) (card_wordEdge x w))

end

end GeneralUniformTuran.ConsecutiveSelector
