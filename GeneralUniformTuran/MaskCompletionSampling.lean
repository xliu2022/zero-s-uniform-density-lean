module

public import GeneralUniformTuran.ProductExposure
public import GeneralUniformTuran.HostCompletionRepair
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Uniform sampling after fixing arbitrary coordinates

The input coordinates need not form an initial interval of ranks. Independent
uniform choices on the remaining coordinates are exactly uniform choices from
the finite fiber of completions. For cluster labels, conditioning on distinct
labels leaves the uniform law on injections into the unused clusters.
-/

@[expose] public section

namespace GeneralUniformTuran.MaskCompletionSampling

open UniformTuran.Probability ProductExposure
open scoped BigOperators Classical

noncomputable section

section Uniform

variable {Ω Δ : Type*} [Fintype Ω] [Fintype Δ]

/-- Finite laws are determined by their point masses. -/
theorem law_ext (μ ν : FinLaw Ω) (h : ∀ x, μ.weight x = ν.weight x) : μ = ν := by
  cases μ
  cases ν
  congr 1
  exact funext h

/-- A bijection transports the uniform law without a density correction. -/
theorem expect_uniform_equiv [Nonempty Ω] [Nonempty Δ]
    (e : Ω ≃ Δ) (f : Δ → ℝ) :
    (FinLaw.uniform Ω).expect (fun x => f (e x)) =
      (FinLaw.uniform Δ).expect f := by
  simp only [FinLaw.expect_uniform, Fintype.card_congr e, e.sum_comp]

theorem prob_uniform_equiv [Nonempty Ω] [Nonempty Δ]
    (e : Ω ≃ Δ) (p : Δ → Prop) :
    (FinLaw.uniform Ω).prob (fun x => p (e x)) =
      (FinLaw.uniform Δ).prob p := by
  classical
  simpa only [FinLaw.prob_eq_expect] using
    expect_uniform_equiv e (fun x => if p x then (1 : ℝ) else 0)

/-- Independent uniform factors give the uniform law on their product. -/
theorem prod_uniform [Nonempty Ω] [Nonempty Δ] :
    (FinLaw.uniform Ω).prod (FinLaw.uniform Δ) = FinLaw.uniform (Ω × Δ) := by
  apply law_ext
  intro x
  simp [FinLaw.prod, FinLaw.uniform, Fintype.card_prod, mul_inv_rev, mul_comm]

/-- A heterogeneous finite product of uniform laws is uniform. -/
theorem pi_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] :
    (FinLaw.pi fun i => FinLaw.uniform (β i)) = FinLaw.uniform ((i : ι) → β i) := by
  apply law_ext
  intro x
  simp [FinLaw.pi, FinLaw.uniform, Fintype.card_pi, Finset.prod_inv_distrib]

/-- The elementary sum identity underlying finite conditioning. -/
theorem sum_indicator_subtype (p : Ω → Prop) (f : Ω → ℝ) :
    (∑ x, if p x then f x else 0) = ∑ x : {x // p x}, f x.val := by
  classical
  calc
    _ = (∑ x : {x // p x}, if p x.val then f x.val else 0) +
        ∑ x : {x // ¬p x}, if p x.val then f x.val else 0 :=
      (Fintype.sum_subtype_add_sum_subtype p _).symm
    _ = _ := by
      have ha (x : {x // p x}) : (if p x.val then f x.val else 0) = f x.val :=
        by simp [x.property]
      have hb (x : {x // ¬p x}) : (if p x.val then f x.val else 0) = 0 :=
        by simp [x.property]
      simp only [ha, hb, Finset.sum_const_zero, add_zero]

/-- Restricting a uniform law to a nonempty event leaves a uniform law on
that event. This is a multiplicative identity, with no conditional-law axiom. -/
theorem uniform_subtype_expect [Nonempty Ω] (p : Ω → Prop)
    [Nonempty {x // p x}] (f : Ω → ℝ) :
    (FinLaw.uniform Ω).expect (fun x => if p x then f x else 0) =
      (FinLaw.uniform Ω).prob p *
        (FinLaw.uniform {x // p x}).expect (fun x => f x.val) := by
  classical
  have hc : (Fintype.card {x // p x} : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [FinLaw.prob_eq_expect]
  simp only [FinLaw.expect_uniform, sum_indicator_subtype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

theorem uniform_subtype_prob [Nonempty Ω] (p q : Ω → Prop)
    [Nonempty {x // p x}] :
    (FinLaw.uniform Ω).prob (fun x => p x ∧ q x) =
      (FinLaw.uniform Ω).prob p *
        (FinLaw.uniform {x // p x}).prob (fun x => q x.val) := by
  classical
  rw [FinLaw.prob_eq_expect, FinLaw.prob_eq_expect]
  have hi (x : Ω) :
      (if p x ∧ q x then (1 : ℝ) else 0) =
        if p x then (if q x then 1 else 0) else 0 := by
    by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]
  simp_rw [hi]
  exact uniform_subtype_expect p (fun x => if q x then 1 else 0)

/-- Conditioning followed by an actual equivalence gives the uniform law
on the explicitly described completion space. -/
theorem uniform_event_equiv [Nonempty Ω] [Nonempty Δ]
    (p q : Ω → Prop) (e : {x // p x} ≃ Δ) :
    (FinLaw.uniform Ω).prob (fun x => p x ∧ q x) =
      (FinLaw.uniform Ω).prob p *
        (FinLaw.uniform Δ).prob (fun y => q (e.symm y).val) := by
  have : Nonempty {x // p x} := e.nonempty
  rw [uniform_subtype_prob]
  congr 1
  exact (prob_uniform_equiv e.symm (fun x => q x.val)).symm

end Uniform

section Mask

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {β : ι → Type*} [∀ i, Fintype (β i)]

/-- All full assignments agreeing with the prescribed coordinates. -/
abbrev Completion (S : Finset ι) (input : Old (β := β) S) :=
  {x : (i : ι) → β i // (fun i : S => x i.val) = input}

/-- An arbitrary masked fiber is equivalent to its free coordinates. -/
def completionEquivFuture (S : Finset ι) (input : Old (β := β) S) :
    Completion S input ≃ Future (β := β) S where
  toFun x := fun i => x.val i.val
  invFun future := ⟨assemble S input future, by funext i; simp⟩
  left_inv x := by
    apply Subtype.ext
    change assemble S input (fun i => x.val i.val) = x.val
    exact (congrArg (fun old => assemble S old (fun i => x.val i.val))
      x.property.symm).trans (assemble_restrict S x.val)
  right_inv future := by funext i; simp

instance nonempty_completion [∀ i, Nonempty (β i)]
    (S : Finset ι) (input : Old (β := β) S) : Nonempty (Completion S input) :=
  (completionEquivFuture S input).nonempty

/-- Independent head labels implement the uniform completion experiment
for every input mask, including empty and full masks. -/
theorem prob_future_uniform_completion [∀ i, Nonempty (β i)]
    (S : Finset ι) (input : Old (β := β) S) (p : ((i : ι) → β i) → Prop) :
    (futureLaw (fun i => FinLaw.uniform (β i)) S).prob
        (fun future => p (assemble S input future)) =
      (FinLaw.uniform (Completion S input)).prob (fun x => p x.val) := by
  rw [show futureLaw (fun i => FinLaw.uniform (β i)) S =
    FinLaw.uniform (Future (β := β) S) from pi_uniform]
  exact prob_uniform_equiv (completionEquivFuture S input).symm (fun x => p x.val)

/-- The joint probability of a fixed input and a successful completion is
its input mass times the uniform proportion of successful completions. -/
theorem prob_input_atom_and_completion [∀ i, Nonempty (β i)]
    (S : Finset ι) (input : Old (β := β) S) (p : ((i : ι) → β i) → Prop) :
    (FinLaw.pi fun i => FinLaw.uniform (β i)).prob
        (fun x => (fun i : S => x i.val) = input ∧ p x) =
      (oldLaw (fun i => FinLaw.uniform (β i)) S).weight input *
        (FinLaw.uniform (Completion S input)).prob (fun x => p x.val) := by
  have h := prob_old_atom_and_future (fun i => FinLaw.uniform (β i)) S input
    (fun future => p (assemble S input future))
  rw [prob_future_uniform_completion] at h
  rw [← h]
  apply FinLaw.prob_congr
  intro x
  constructor
  · rintro ⟨hx, hp⟩
    refine ⟨hx, ?_⟩
    rw [← hx, assemble_restrict]
    exact hp
  · rintro ⟨hx, hp⟩
    refine ⟨hx, ?_⟩
    rw [← hx, assemble_restrict] at hp
    exact hp

end Mask

section AlphabetTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {β γ : ι → Type*} [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]
  [∀ i, Nonempty (β i)] [∀ i, Nonempty (γ i)]

/-- Coordinatewise alphabet bijections transport independent uniform
products exactly, including heterogeneous alphabets. -/
theorem prob_pi_alphabet_equiv (e : ∀ i, β i ≃ γ i) (p : ((i : ι) → γ i) → Prop) :
    (FinLaw.pi fun i => FinLaw.uniform (β i)).prob (fun x => p (fun i => e i (x i))) =
      (FinLaw.pi fun i => FinLaw.uniform (γ i)).prob p := by
  rw [pi_uniform, pi_uniform]
  exact prob_uniform_equiv (Equiv.piCongrRight e) p

/-- Changing each alphabet by a bijection commutes with freezing an
arbitrary input mask. Thus it also preserves the actual head law. -/
theorem prob_future_alphabet_equiv (e : ∀ i, β i ≃ γ i) (S : Finset ι)
    (input : Old (β := β) S) (p : ((i : ι) → γ i) → Prop) :
    (futureLaw (fun i => FinLaw.uniform (β i)) S).prob
      (fun heads => p (fun i => e i (assemble S input heads i))) =
    (futureLaw (fun i => FinLaw.uniform (γ i)) S).prob
      (fun heads => p (assemble S (fun i => e i.val (input i)) heads)) := by
  have hc (heads : Future (β := β) S) :
      (fun i => e i (assemble S input heads i)) =
        assemble S (fun i => e i.val (input i)) (fun i => e i.val (heads i)) := by
    funext i
    by_cases hi : i ∈ S <;> simp [assemble, hi]
  calc
    _ = (futureLaw (fun i => FinLaw.uniform (β i)) S).prob
        (fun heads => p (assemble S (fun i => e i.val (input i))
          (fun i => e i.val (heads i)))) := by
      apply FinLaw.prob_congr
      intro heads
      rw [hc]
    _ = _ := prob_pi_alphabet_equiv (fun i : {i : ι // i ∉ S} => e i.val)
      (fun heads => p (assemble S (fun i => e i.val (input i)) heads))

end AlphabetTransport

section Clusters

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype K] [DecidableEq K]

/-- The unused positions are sent injectively into the unused clusters. -/
abbrev ClusterCompletion (C : Finset ι) (κ : C ↪ K) :=
  {i : ι // i ∉ C} ↪ ↥(Set.range κ)ᶜ

/-- Join the fixed cluster injection to a disjoint free cluster injection. -/
def assembleCluster (C : Finset ι) (κ : C ↪ K) (v : ClusterCompletion C κ) : ι ↪ K where
  toFun := assemble C (fun i => κ i) (fun i => (v i).val)
  inj' := by
    intro i j hij
    by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
    · have h : κ ⟨i, hi⟩ = κ ⟨j, hj⟩ := by simpa [assemble, hi, hj] using hij
      exact congrArg Subtype.val (κ.injective h)
    · have h : κ ⟨i, hi⟩ = (v ⟨j, hj⟩).val := by simpa [assemble, hi, hj] using hij
      exact False.elim ((v ⟨j, hj⟩).property ⟨⟨i, hi⟩, h⟩)
    · have h : (v ⟨i, hi⟩).val = κ ⟨j, hj⟩ := by simpa [assemble, hi, hj] using hij
      exact False.elim ((v ⟨i, hi⟩).property ⟨⟨j, hj⟩, h.symm⟩)
    · have h : v ⟨i, hi⟩ = v ⟨j, hj⟩ :=
        Subtype.ext (by simpa [assemble, hi, hj] using hij)
      exact congrArg Subtype.val (v.injective h)

omit [Fintype ι] [Fintype K] [DecidableEq K] in
@[simp] theorem assembleCluster_input (C : Finset ι) (κ : C ↪ K)
    (v : ClusterCompletion C κ) (i : C) : assembleCluster C κ v i.val = κ i := by
  exact assemble_old (β := fun _ : ι => K) C (fun i => κ i) (fun i => (v i).val) i

omit [Fintype ι] [Fintype K] [DecidableEq K] in
@[simp] theorem assembleCluster_head (C : Finset ι) (κ : C ↪ K)
    (v : ClusterCompletion C κ) (i : {i : ι // i ∉ C}) :
    assembleCluster C κ v i.val = (v i).val := by
  exact assemble_future (β := fun _ : ι => K) C (fun i => κ i) (fun i => (v i).val) i

/-- Every distinct completion of fixed input clusters is precisely one
injection of the free positions into the complement of the fixed range. -/
def noCollisionEquiv (C : Finset ι) (κ : C ↪ K) :
    {future : Future (β := fun _ : ι => K) C //
      Function.Injective (assemble C (fun i => κ i) future)} ≃ ClusterCompletion C κ where
  toFun future := {
    toFun := fun i => ⟨future.val i, by
      rintro ⟨j, hj⟩
      have he : assemble C (fun i => κ i) future.val j.val =
          assemble C (fun i => κ i) future.val i.val := by
        simpa only [assemble_old, assemble_future] using hj
      exact i.property (future.property he ▸ j.property)⟩
    inj' := by
      intro i j hij
      apply Subtype.ext
      apply future.property
      simpa only [assemble_future] using congrArg Subtype.val hij }
  invFun v := ⟨fun i => (v i).val, (assembleCluster C κ v).injective⟩
  left_inv future := by apply Subtype.ext; rfl
  right_inv v := by ext i; rfl

omit [Fintype ι] [Fintype K] [DecidableEq K] in
@[simp] theorem noCollisionEquiv_symm_val (C : Finset ι) (κ : C ↪ K)
    (v : ClusterCompletion C κ) :
    ((noCollisionEquiv C κ).symm v).val = (fun i => (v i).val) := rfl

/-- There are enough unused clusters whenever there are enough clusters
for all positions. In particular the conditioned sample space is nonempty. -/
theorem nonempty_clusterCompletion (C : Finset ι) (κ : C ↪ K)
    (hcard : Fintype.card ι ≤ Fintype.card K) : Nonempty (ClusterCompletion C κ) := by
  apply Function.Embedding.nonempty_of_card_le
  have hc : Fintype.card ↥(Set.range κ) = Fintype.card C :=
    (Fintype.card_congr (Equiv.ofInjective κ κ.injective)).symm
  simp only [Fintype.card_compl_set, hc]
  simpa only [Fintype.card_subtype_compl] using Nat.sub_le_sub_right hcard (Fintype.card C)

/-- Conditioning independent uniform cluster labels on no collision gives
exactly the uniform law on the explicit injections into unused clusters. -/
theorem prob_cluster_noncollision [Nonempty K] (C : Finset ι) (κ : C ↪ K)
    [Nonempty (ClusterCompletion C κ)] (good : (ι → K) → Prop) :
    (futureLaw (fun _ : ι => FinLaw.uniform K) C).prob (fun future =>
      Function.Injective (assemble C (fun i => κ i) future) ∧
        good (assemble C (fun i => κ i) future)) =
      (futureLaw (fun _ : ι => FinLaw.uniform K) C).prob
        (fun future => Function.Injective (assemble C (fun i => κ i) future)) *
      (FinLaw.uniform (ClusterCompletion C κ)).prob
        (fun v => good (assembleCluster C κ v)) := by
  rw [show futureLaw (fun _ : ι => FinLaw.uniform K) C =
    FinLaw.uniform (Future (β := fun _ : ι => K) C) from pi_uniform]
  exact uniform_event_equiv _ _ (noCollisionEquiv C κ)

omit [Fintype ι] [Fintype K] [DecidableEq K] in
/-- Colliding fixed inputs cannot acquire an injective completion. -/
theorem no_injective_of_input_collision (C : Finset ι) (κ : C → K)
    (hκ : ¬Function.Injective κ) (future : Future (β := fun _ : ι => K) C) :
    ¬Function.Injective (assemble C κ future) := by
  intro hf
  apply hκ
  intro i j hij
  apply Subtype.ext
  apply hf
  simpa only [assemble_old] using hij

/-- Full injective cluster assignments extending the fixed input. -/
abbrev ClusterExtension (C : Finset ι) (κ : C ↪ K) :=
  {φ : ι ↪ K // ∀ i : C, φ i.val = κ i}

/-- Extract the unused-cluster injection from a full extension. -/
def clusterRemainder (C : Finset ι) (κ : C ↪ K)
    (φ : ClusterExtension C κ) : ClusterCompletion C κ where
  toFun i := ⟨φ.val i.val, by
    rintro ⟨j, hj⟩
    have hij : j.val = i.val := φ.val.injective ((φ.property j).trans hj)
    exact i.property (hij ▸ j.property)⟩
  inj' := by
    intro i j hij
    exact Subtype.ext (φ.val.injective (congrArg Subtype.val hij))

/-- The explicit free cluster space also parametrizes full injections with
the prescribed covered coordinates. -/
def clusterCompletionEquivExtension (C : Finset ι) (κ : C ↪ K) :
    ClusterCompletion C κ ≃ ClusterExtension C κ where
  toFun v := ⟨assembleCluster C κ v, assembleCluster_input C κ v⟩
  invFun φ := clusterRemainder C κ φ
  left_inv v := by ext i; exact assembleCluster_head C κ v i
  right_inv φ := by
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ C
    · exact (assembleCluster_input C κ (clusterRemainder C κ φ) ⟨i, hi⟩).trans
        (φ.property ⟨i, hi⟩).symm
    · exact assembleCluster_head C κ (clusterRemainder C κ φ) ⟨i, hi⟩

end Clusters

section JointCompletion

variable {ι K J : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype J] [DecidableEq J]
  {β : J → Type*} [∀ j, Fintype (β j)] [∀ j, Nonempty (β j)]

/-- The actual free experiment consists of cluster coordinates and numerical
face coordinates, each still sampled independently after the input is fixed. -/
abbrev jointFutureLaw (C : Finset ι) (D : Finset J) :=
  (futureLaw (fun _ : ι => FinLaw.uniform K) C).prod
    (futureLaw (fun j => FinLaw.uniform (β j)) D)

/-- Distinct cluster choices together with arbitrary head labels are in
bijection with explicit cluster and numerical completions. -/
def jointCompletionEquiv (C : Finset ι) (κ : C ↪ K)
    (D : Finset J) (input : Old (β := β) D) :
    {x : Future (β := fun _ : ι => K) C × Future (β := β) D //
      Function.Injective (assemble C (fun i => κ i) x.1)} ≃
      ClusterCompletion C κ × Completion D input :=
  Equiv.prodSubtypeFstEquivSubtypeProd.trans
    ((noCollisionEquiv C κ).prodCongr (completionEquivFuture D input).symm)

/-- Exact joint law after conditioning on distinct cluster labels. The
numerical input mask is arbitrary and may cut across many face ranks. -/
theorem prob_joint_noncollision (C : Finset ι) (κ : C ↪ K)
    [Nonempty (ClusterCompletion C κ)] (D : Finset J) (input : Old (β := β) D)
    (good : (ι → K) → ((j : J) → β j) → Prop) :
    (jointFutureLaw (K := K) (β := β) C D).prob (fun x =>
      Function.Injective (assemble C (fun i => κ i) x.1) ∧
        good (assemble C (fun i => κ i) x.1) (assemble D input x.2)) =
      (jointFutureLaw (K := K) (β := β) C D).prob
        (fun x => Function.Injective (assemble C (fun i => κ i) x.1)) *
      (FinLaw.uniform (ClusterCompletion C κ × Completion D input)).prob
        (fun x => good (assembleCluster C κ x.1) x.2.val) := by
  have hlaw : jointFutureLaw (K := K) (β := β) C D =
      FinLaw.uniform (Future (β := fun _ : ι => K) C × Future (β := β) D) := by
    unfold jointFutureLaw futureLaw
    rw [pi_uniform, pi_uniform, prod_uniform]
  rw [hlaw]
  have h := uniform_event_equiv
    (fun x : Future (β := fun _ : ι => K) C × Future (β := β) D =>
      Function.Injective (assemble C (fun i => κ i) x.1))
    (fun x => good (assemble C (fun i => κ i) x.1) (assemble D input x.2))
    (jointCompletionEquiv C κ D input)
  rw [h]
  congr 1
  apply FinLaw.prob_congr
  intro x
  change good (assembleCluster C κ x.1)
      (assemble D input (fun i => x.2.val i.val)) ↔ _
  have hx : assemble D input (fun i => x.2.val i.val) = x.2.val :=
    (congrArg (fun old => assemble D old (fun i => x.2.val i.val))
      x.2.property.symm).trans (assemble_restrict D x.2.val)
  rw [hx]

/-- Accepting collisions converts the uniform completion lower bound into
the required lower bound for the original independent head variables. -/
theorem prob_accept_collision_lower (C : Finset ι) (κ : C ↪ K)
    [Nonempty (ClusterCompletion C κ)] (D : Finset J) (input : Old (β := β) D)
    (good : (ι → K) → ((j : J) → β j) → Prop) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hgood : ρ ≤
      (FinLaw.uniform (ClusterCompletion C κ × Completion D input)).prob
        (fun x => good (assembleCluster C κ x.1) x.2.val)) :
    ρ ≤ (jointFutureLaw (K := K) (β := β) C D).prob (fun x =>
      ¬Function.Injective (assemble C (fun i => κ i) x.1) ∨
        good (assemble C (fun i => κ i) x.1) (assemble D input x.2)) := by
  apply HostCompletionRepair.collision_acceptance_lower _ _ _ hρ
  simpa only [not_not, prob_joint_noncollision, mul_comm ρ] using
    mul_le_mul_of_nonneg_left hgood
      ((jointFutureLaw (K := K) (β := β) C D).prob_nonneg
        (fun x => Function.Injective (assemble C (fun i => κ i) x.1)))

omit [DecidableEq K] in
/-- If the fixed cluster inputs already collide, the paper's kernel is
identically one, independently of the remaining numerical coordinates. -/
theorem prob_accept_colliding_input (C : Finset ι) (κ : C → K)
    (hκ : ¬Function.Injective κ) (D : Finset J) (input : Old (β := β) D)
    (good : (ι → K) → ((j : J) → β j) → Prop) :
    (jointFutureLaw (K := K) (β := β) C D).prob (fun x =>
      ¬Function.Injective (assemble C κ x.1) ∨
        good (assemble C κ x.1) (assemble D input x.2)) = 1 := by
  have h : ∀ x : Future (β := fun _ : ι => K) C × Future (β := β) D,
      (¬Function.Injective (assemble C κ x.1) ∨
        good (assemble C κ x.1) (assemble D input x.2)) ↔ True :=
    fun x => iff_true_intro (Or.inl (no_injective_of_input_collision C κ hκ x.1))
  rw [FinLaw.prob_congr _ h, FinLaw.prob_true]

end JointCompletion

end

end GeneralUniformTuran.MaskCompletionSampling
