module

public import UniformTuran.CoordinateDensity

/-!
# General test systems on distinct ordered tuples

The domains in this file consist of embeddings `Fin r ↪ V`, exactly as in
mainV3.  Each test is an arbitrary relation on one set of positions.
The support-absorption argument follows the finite-domain construction in
`SingletonTransfer.Hypergraph.TestSystem`, adapted here to injective tuples.

Formalization author and maintainer: Xizhi Liu.
-/

@[expose] public section

namespace GeneralUniformTuran

noncomputable section

attribute [local instance] Classical.propDecidable

abbrev TestSystem (r : ℕ) := Finset (Finset (Fin r))

namespace TestSystem

variable {r : ℕ} {V : Type*}

/-- One relation on the assignments to each tested coordinate set. -/
abbrev Relations (S : TestSystem r) (V : Type*) :=
  ∀ U : S, Finset (U.val → V)

/-- Every position set of a specified cardinality. -/
def layer (r j : ℕ) : TestSystem r := Finset.univ.powersetCard j

@[simp] theorem mem_layer {j : ℕ} {U : Finset (Fin r)} :
    U ∈ layer r j ↔ U.card = j := by
  simp [layer]

@[simp] theorem card_layer (r j : ℕ) : (layer r j).card = r.choose j := by
  simp [layer]

/-- Every test in `S` can be imposed on some face tested by `T`. -/
def SupportedBy (S T : TestSystem r) : Prop :=
  ∀ U ∈ S, ∃ W ∈ T, U ⊆ W

theorem supportedBy_refl (S : TestSystem r) : SupportedBy S S :=
  fun U hU => ⟨U, hU, Finset.Subset.refl _⟩

theorem SupportedBy.trans {S T R : TestSystem r}
    (hST : SupportedBy S T) (hTR : SupportedBy T R) : SupportedBy S R := by
  intro U hU
  obtain ⟨W, hW, hUW⟩ := hST U hU
  obtain ⟨Z, hZ, hWZ⟩ := hTR W hW
  exact ⟨Z, hZ, hUW.trans hWZ⟩

theorem supportedBy_of_subset {S T : TestSystem r} (hST : S ⊆ T) :
    SupportedBy S T := fun U hU => ⟨U, hST hU, Finset.Subset.refl _⟩

/-- The inclusion-maximal tested faces. -/
def maximalFaces (S : TestSystem r) : TestSystem r :=
  S.filter fun U => ∀ W ∈ S, U ⊆ W → W = U

@[simp] theorem mem_maximalFaces {S : TestSystem r} {U : Finset (Fin r)} :
    U ∈ maximalFaces S ↔ U ∈ S ∧ ∀ W ∈ S, U ⊆ W → W = U := by
  simp [maximalFaces]

/-- A finite family has a maximal member above every covered face. -/
theorem exists_maximal_cover (S : TestSystem r) (U : Finset (Fin r))
    (h : ∃ W ∈ S, U ⊆ W) :
    ∃ M ∈ S, U ⊆ M ∧ ∀ W ∈ S, M ⊆ W → W = M := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty => simp at h
  | @insert a S ha ih =>
      by_cases hUa : U ⊆ a
      · by_cases hsuper : ∃ b ∈ S, a ⊆ b
        · obtain ⟨M, hM, haM, hmax⟩ := ih a hsuper
          refine ⟨M, Finset.mem_insert_of_mem hM, hUa.trans haM, ?_⟩
          intro W hW hMW
          rcases Finset.mem_insert.mp hW with rfl | hWS
          · exact Finset.Subset.antisymm haM hMW
          · exact hmax W hWS hMW
        · refine ⟨a, Finset.mem_insert_self _ _, hUa, ?_⟩
          intro W hW haW
          rcases Finset.mem_insert.mp hW with rfl | hWS
          · rfl
          · exact False.elim (hsuper ⟨W, hWS, haW⟩)
      · obtain ⟨W, hW, hUW⟩ := h
        have hWS : W ∈ S := by
          rcases Finset.mem_insert.mp hW with rfl | hWS
          · exact False.elim (hUa hUW)
          · exact hWS
        obtain ⟨M, hM, hUM, hmax⟩ := ih U ⟨W, hWS, hUW⟩
        refine ⟨M, Finset.mem_insert_of_mem hM, hUM, ?_⟩
        intro Z hZ hMZ
        rcases Finset.mem_insert.mp hZ with rfl | hZS
        · exact False.elim (hUa (hUM.trans hMZ))
        · exact hmax Z hZS hMZ

theorem supportedBy_maximalFaces (S : TestSystem r) :
    SupportedBy S (maximalFaces S) := by
  intro U hU
  obtain ⟨M, hM, hUM, hmax⟩ :=
    exists_maximal_cover S U ⟨U, hU, Finset.Subset.refl _⟩
  exact ⟨M, mem_maximalFaces.mpr ⟨hM, hmax⟩, hUM⟩

theorem maximalFaces_supportedBy (S : TestSystem r) :
    SupportedBy (maximalFaces S) S :=
  supportedBy_of_subset (Finset.filter_subset _ _)

theorem maximalFaces_antichain (S : TestSystem r)
    {U W : Finset (Fin r)} (hU : U ∈ maximalFaces S)
    (hW : W ∈ maximalFaces S) (hUW : U ⊆ W) : U = W :=
  ((mem_maximalFaces.mp hU).2 W (mem_maximalFaces.mp hW).1 hUW).symm

section Finite

variable [Fintype V] [DecidableEq V]

/-- The accepted distinct ordered tuples. -/
def domain (S : TestSystem r) (Q : Relations S V) : Finset (Fin r ↪ V) :=
  Finset.univ.filter fun x => ∀ U : S, (fun i : U.val => x i.val) ∈ Q U

@[simp] theorem mem_domain {S : TestSystem r} {Q : Relations S V}
    {x : Fin r ↪ V} :
    x ∈ domain S Q ↔ ∀ U : S, (fun i : U.val => x i.val) ∈ Q U := by
  simp [domain]

theorem domain_card_le (S : TestSystem r) (Q : Relations S V) :
    (domain S Q).card ≤ Fintype.card V ^ r := by
  calc
    (domain S Q).card ≤ Fintype.card (Fin r ↪ V) := Finset.card_le_univ _
    _ ≤ Fintype.card (Fin r → V) :=
      Fintype.card_le_of_injective
        (fun x : Fin r ↪ V => (x : Fin r → V))
        (fun x y h => Function.Embedding.ext fun i => congrFun h i)
    _ = Fintype.card V ^ r := by simp

/-- All distinct ordered tuples that form an actual edge. -/
def edgeTuples (H : UniformTuran.UHypergraph r V) : Finset (Fin r ↪ V) :=
  Finset.univ.filter fun x => UniformTuran.tupleImage x ∈ H.edges

@[simp] theorem mem_edgeTuples {H : UniformTuran.UHypergraph r V}
    {x : Fin r ↪ V} : x ∈ edgeTuples H ↔ UniformTuran.tupleImage x ∈ H.edges := by
  simp [edgeTuples]

/-- Accepted ordered tuples that form edges of the host. -/
def edgeDomain (H : UniformTuran.UHypergraph r V)
    (S : TestSystem r) (Q : Relations S V) : Finset (Fin r ↪ V) :=
  (domain S Q).filter fun x => UniformTuran.tupleImage x ∈ H.edges

@[simp] theorem mem_edgeDomain {H : UniformTuran.UHypergraph r V}
    {S : TestSystem r} {Q : Relations S V} {x : Fin r ↪ V} :
    x ∈ edgeDomain H S Q ↔
      x ∈ domain S Q ∧ UniformTuran.tupleImage x ∈ H.edges := by
  simp only [edgeDomain, Finset.mem_filter]

theorem edgeDomain_card_le (H : UniformTuran.UHypergraph r V)
    (S : TestSystem r) (Q : Relations S V) :
    (edgeDomain H S Q).card ≤ (domain S Q).card :=
  Finset.card_filter_le _ _

def Relations.full (S : TestSystem r) : Relations S V := fun _ => Finset.univ

@[simp] theorem domain_full (S : TestSystem r) :
    domain S (Relations.full S : Relations S V) = Finset.univ := by
  ext x
  simp [domain, Relations.full]

@[simp] theorem edgeDomain_full (H : UniformTuran.UHypergraph r V)
    (S : TestSystem r) : edgeDomain H S (Relations.full S) = edgeTuples H := by
  simp only [edgeDomain, domain_full, edgeTuples]

@[simp] theorem domain_empty (Q : Relations (∅ : TestSystem r) V) :
    domain ∅ Q = Finset.univ := by
  ext x
  simp [domain]

@[simp] theorem edgeDomain_empty (H : UniformTuran.UHypergraph r V)
    (Q : Relations (∅ : TestSystem r) V) :
    edgeDomain H ∅ Q = edgeTuples H := by
  simp only [edgeDomain, domain_empty, edgeTuples]

/-- A relation on no positions either accepts every distinct tuple or none. -/
theorem domain_singleton_empty_cases
    (Q : Relations ({∅} : TestSystem r) V) :
    domain {∅} Q = ∅ ∨ domain {∅} Q = Finset.univ := by
  classical
  by_cases h : (domain {∅} Q).Nonempty
  · right
    obtain ⟨x₀, hx₀⟩ := h
    ext x
    simp only [mem_domain, Finset.mem_univ, iff_true]
    intro U
    have hU : U.val = ∅ := Finset.mem_singleton.mp U.property
    have heq : (fun i : U.val => x i.val) = (fun i : U.val => x₀ i.val) := by
      funext i
      have hi := i.property
      simp [hU] at hi
    rw [heq]
    exact (mem_domain.mp hx₀) U
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp h

/-- Absorb every old supported relation into each applicable new test. -/
def Relations.lift {S : TestSystem r} (Q : Relations S V) (T : TestSystem r) :
    Relations T V := fun W => Finset.univ.filter fun y =>
      ∀ U : S, ∀ h : U.val ⊆ W.val,
        (fun i : U.val => y ⟨i.val, h i.property⟩) ∈ Q U

theorem domain_lift {S T : TestSystem r} (Q : Relations S V)
    (hST : SupportedBy S T) : domain T (Q.lift T) = domain S Q := by
  ext x
  simp only [mem_domain, Relations.lift, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx U
    obtain ⟨W, hW, hUW⟩ := hST U.val U.property
    exact hx ⟨W, hW⟩ U hUW
  · intro hx W U hUW
    exact hx U

theorem edgeDomain_lift (H : UniformTuran.UHypergraph r V)
    {S T : TestSystem r} (Q : Relations S V) (hST : SupportedBy S T) :
    edgeDomain H T (Q.lift T) = edgeDomain H S Q := by
  rw [edgeDomain, domain_lift Q hST]
  rfl

end Finite
end TestSystem
end
end GeneralUniformTuran
