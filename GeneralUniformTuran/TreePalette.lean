module

public import GeneralUniformTuran.Palette
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.BigOperators

/-!
# The finite ordered-tree palette

This file constructs the finite palette and proves positive completion.
The later extraction from a bounded-variable admission is a separate
theorem: it is not assumed in any definition below.
-/

@[expose] public section

namespace GeneralUniformTuran
namespace OrderedTree

universe uB uN

variable {B : Type uB} {X : Type uB} {N : Type uN}

/-- A complete ordered tree of the indicated depth. -/
def Tree (B : Type uB) (X : Type uB) : ℕ → Type uB
  | 0 => X
  | s + 1 => X × (B → Tree B X s)

noncomputable instance [Fintype B] [Fintype X] (s : ℕ) : Fintype (Tree B X s) := by
  classical
  induction s with
  | zero => exact inferInstanceAs (Fintype X)
  | succ s ih =>
      letI := ih
      exact inferInstanceAs (Fintype (X × (B → Tree B X s)))

def root : {s : ℕ} → Tree B X s → X
  | 0, A => A
  | _ + 1, A => A.1

def branch {s : ℕ} (A : Tree B X (s + 1)) (k : B) : Tree B X s := A.2 k

/-- Delete the last level, retaining all coordinate positions. -/
def truncate : (s : ℕ) → Tree B X (s + 1) → Tree B X s
  | 0, A => A.1
  | s + 1, A => (A.1, fun k => truncate s (A.2 k))

@[simp] theorem root_truncate (s : ℕ) (A : Tree B X (s + 1)) :
    root (truncate s A) = root A := by cases s <;> rfl

@[simp] theorem branch_truncate {s : ℕ} (A : Tree B X (s + 2)) (k : B) :
    branch (truncate (s + 1) A) k = truncate s (branch A k) := rfl

variable [Fintype B] [DecidableEq N]

/-- Numerical labels appearing anywhere in a tree. -/
def numbers (num : X → N) : {s : ℕ} → Tree B X s → Finset N
  | 0, A => {num A}
  | _ + 1, A => insert (num A.1) (Finset.univ.biUnion fun k => numbers num (A.2 k))

theorem root_mem_numbers (num : X → N) {s : ℕ} (A : Tree B X s) :
    num (root A) ∈ numbers num A := by
  cases s <;> simp [root, numbers]

theorem numbers_branch_subset (num : X → N) {s : ℕ}
    (A : Tree B X (s + 1)) (k : B) :
    numbers num (branch A k) ⊆ numbers num A := by
  intro x hx
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hx⟩)

theorem numbers_truncate_subset (num : X → N) (s : ℕ)
    (A : Tree B X (s + 1)) : numbers num (truncate s A) ⊆ numbers num A := by
  induction s with
  | zero =>
      intro x hx
      have hx' : x = num A.1 := Finset.mem_singleton.mp hx
      subst x
      exact root_mem_numbers num A
  | succ s ih =>
      intro x hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact Finset.mem_insert.mpr (Or.inl hx)
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ih (A.2 k) hk⟩)

/-- Every root number differs from every number below that root. -/
def Valid (num : X → N) : {s : ℕ} → Tree B X s → Prop
  | 0, _ => True
  | _ + 1, A => (∀ k, Valid num (A.2 k)) ∧
      ∀ k, num A.1 ∉ numbers num (A.2 k)

theorem valid_truncate (num : X → N) (s : ℕ) (A : Tree B X (s + 1))
    (h : Valid num A) : Valid num (truncate s A) := by
  induction s with
  | zero => trivial
  | succ s ih =>
      refine ⟨fun k => ih (A.2 k) (h.1 k), ?_⟩
      intro k hk
      exact h.2 k (numbers_truncate_subset num s (A.2 k) hk)

/-- A tree cannot have a branch equal to its own truncation. -/
theorem branch_ne_truncate (num : X → N) {s : ℕ}
    (A : Tree B X (s + 1)) (h : Valid num A) (k : B) :
    branch A k ≠ truncate s A := by
  intro heq
  have hroot := root_mem_numbers num (branch A k)
  have heqroot : num (root (branch A k)) = num A.1 := by
    rw [heq, root_truncate]
    rfl
  rw [heqroot] at hroot
  exact h.2 k hroot

/-- Number of nodes in a complete ordered tree. -/
def nodeCount (B : Type uB) [Fintype B] : ℕ → ℕ
  | 0 => 1
  | s + 1 => 1 + Fintype.card B * nodeCount B s

theorem numbers_card_le (num : X → N) {s : ℕ} (A : Tree B X s) :
    (numbers num A).card ≤ nodeCount B s := by
  induction s with
  | zero => simp [numbers, nodeCount]
  | succ s ih =>
      calc
        (numbers num A).card ≤
            (Finset.univ.biUnion fun k => numbers num (A.2 k)).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ (∑ k : B, (numbers num (A.2 k)).card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le 1
        _ ≤ (∑ _ : B, nodeCount B s) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum fun k _ => ih (A.2 k)) 1
        _ = nodeCount B (s + 1) := by simp [nodeCount, Nat.add_comm]

theorem nodeCount_pos (s : ℕ) : 0 < nodeCount B s := by
  cases s <;> simp [nodeCount]

theorem depth_lt_nodeCount [Nonempty B] (s : ℕ) : s < nodeCount B s := by
  induction s with
  | zero => simp [nodeCount]
  | succ s ih =>
      have hb : 1 ≤ Fintype.card B := Fintype.card_pos
      have hm := Nat.mul_le_mul_right (nodeCount B s) hb
      simp only [Nat.one_mul] at hm
      simp only [nodeCount]
      omega

variable {R : Type uB}

/-- Tree colors carry both a role and a bounded numerical label. -/
def Color (B : Type uB) [Fintype B] (R : Type uB) (Q s : ℕ) :=
  {A : Tree B (R × Fin Q) s // Valid Prod.snd A}

noncomputable instance [Fintype R] (Q s : ℕ) : Fintype (Color B R Q s) := by
  classical
  exact inferInstanceAs (Fintype {A : Tree B (R × Fin Q) s // Valid Prod.snd A})

def Color.truncate {Q : ℕ} (s : ℕ) (A : Color B R Q (s + 1)) : Color B R Q s :=
  ⟨OrderedTree.truncate s A.val, valid_truncate Prod.snd s A.val A.property⟩

def levelTree (role : R) (Q : ℕ) : (s : ℕ) → s < Q → Tree B (R × Fin Q) s
  | 0, h => (role, ⟨0, h⟩)
  | s + 1, h => ((role, ⟨s + 1, h⟩), fun _ => levelTree role Q s (Nat.lt_of_succ_lt h))

theorem levelTree_numbers_le (role : R) (Q s : ℕ) (h : s < Q)
    (x : Fin Q) (hx : x ∈ numbers Prod.snd (levelTree (B := B) role Q s h)) :
    x.val ≤ s := by
  induction s with
  | zero =>
      have hx' : x = ⟨0, h⟩ := Finset.mem_singleton.mp hx
      rw [hx']
  | succ s ih =>
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        exact Nat.le_refl _
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
        exact (ih _ hk).trans (Nat.le_succ s)

theorem levelTree_valid (role : R) (Q s : ℕ) (h : s < Q) :
    Valid Prod.snd (levelTree (B := B) role Q s h) := by
  induction s with
  | zero => trivial
  | succ s ih =>
      refine ⟨fun _ => ih _, ?_⟩
      intro k hk
      have hh := levelTree_numbers_le (B := B) role Q s _ _ hk
      exact Nat.not_succ_le_self s hh

theorem color_nonempty [Nonempty R] {Q s : ℕ} (h : s < Q) :
    Nonempty (Color B R Q s) := by
  obtain ⟨role⟩ := ‹Nonempty R›
  exact ⟨⟨levelTree role Q s h, levelTree_valid role Q s h⟩⟩

theorem tree_card [Fintype X] (s : ℕ) :
    Fintype.card (Tree B X s) = (Fintype.card X) ^ nodeCount B s := by
  classical
  induction s with
  | zero =>
      simp only [nodeCount, pow_one]
      exact Fintype.card_congr (show Tree B X 0 ≃ X from Equiv.refl X)
  | succ s ih =>
      rw [show Fintype.card (Tree B X (s + 1)) = Fintype.card (X × (B → Tree B X s))
        from Fintype.card_congr (Equiv.refl _)]
      rw [Fintype.card_prod, Fintype.card_fun, ih]
      simp only [nodeCount, pow_add, pow_one]
      rw [Nat.mul_comm (Fintype.card B) (nodeCount B s), pow_mul]

theorem color_card_le [Fintype R] (Q s : ℕ) :
    Fintype.card (Color B R Q s) ≤ (Fintype.card R * Q) ^ nodeCount B s := by
  classical
  calc
    Fintype.card (Color B R Q s) ≤ Fintype.card (Tree B (R × Fin Q) s) :=
      Fintype.card_subtype_le _
    _ = _ := by rw [tree_card, Fintype.card_prod, Fintype.card_fin]

end OrderedTree

namespace TreePalette

universe u uT

variable {C B Mask : Type u} {Θ : Type uT}

/-- A finite family of input masks, each with the same ordered tail type.
The tail enumeration is bijective onto the input mask. -/
structure MaskSystem (C B Mask : Type u) where
  input : Mask → Finset C
  tail : Mask → B → C
  tail_mem : ∀ m k, tail m k ∈ input m
  tail_injective : ∀ m, Function.Injective (tail m)
  tail_cover : ∀ m i, i ∈ input m → ∃ k, tail m k = i
  has_head : ∀ m, ∃ i, i ∉ input m

namespace MaskSystem

def masks (S : MaskSystem C B Mask) : Set (Finset C) := Set.range S.input

/-- A head role records both its mask and its original coordinate. -/
def Role (S : MaskSystem C B Mask) := {p : Mask × C // p.2 ∉ S.input p.1}

noncomputable instance [Fintype C] [Fintype Mask] (S : MaskSystem C B Mask) :
    Fintype S.Role := by
  classical
  exact inferInstanceAs (Fintype {p : Mask × C // p.2 ∉ S.input p.1})

instance [Nonempty Mask] (S : MaskSystem C B Mask) : Nonempty S.Role := by
  obtain ⟨m⟩ := ‹Nonempty Mask›
  obtain ⟨i, hi⟩ := S.has_head m
  exact ⟨⟨(m, i), hi⟩⟩

variable [Fintype B]

abbrev Colors (S : MaskSystem C B Mask) (Q s : ℕ) :=
  OrderedTree.Color B S.Role Q s

/-- Conditions (T1), (T2), and (T3) from the paper. -/
def Admissible (S : MaskSystem C B Mask) {Q s : ℕ} (m : Mask)
    (a : C → S.Colors Q (s + 1)) : Prop :=
  (∀ j, j ∉ S.input m → (OrderedTree.root (a j).val).1.val = (m, j)) ∧
  (∀ j, j ∉ S.input m → ∀ k, k ∉ S.input m →
    (OrderedTree.root (a j).val).2 = (OrderedTree.root (a k).val).2) ∧
  ∀ j, j ∉ S.input m → ∀ k,
    OrderedTree.branch (a j).val k =
      OrderedTree.truncate s (a (S.tail m k)).val

theorem admissible_truncate (S : MaskSystem C B Mask) {Q s : ℕ} {m : Mask}
    {a : C → S.Colors Q (s + 2)} (h : S.Admissible m a) :
    S.Admissible m (fun i => (a i).truncate (s + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    simpa only [OrderedTree.Color.truncate, OrderedTree.root_truncate] using h.1 j hj
  · intro j hj k hk
    simpa only [OrderedTree.Color.truncate, OrderedTree.root_truncate] using h.2.1 j hj k hk
  · intro j hj k
    change OrderedTree.branch (OrderedTree.truncate (s + 1) (a j).val) k = _
    rw [OrderedTree.branch_truncate, h.2.2 j hj k]
    rfl

theorem admissible_head_injective (S : MaskSystem C B Mask) {Q s : ℕ} {m : Mask}
    {a : C → S.Colors Q (s + 1)} (h : S.Admissible m a)
    {j k : C} (hj : j ∉ S.input m) (hk : k ∉ S.input m)
    (heq : a j = a k) : j = k := by
  have hrole := congrArg (fun A : S.Colors Q (s + 1) =>
    (OrderedTree.root A.val).1.val) heq
  rw [h.1 j hj, h.1 k hk] at hrole
  exact congrArg Prod.snd hrole

theorem admissible_head_ne_tail (S : MaskSystem C B Mask) {Q s : ℕ} {m : Mask}
    {a : C → S.Colors Q (s + 1)} (h : S.Admissible m a)
    {j i : C} (hj : j ∉ S.input m) (hi : i ∈ S.input m) : a j ≠ a i := by
  intro heq
  obtain ⟨k, hk⟩ := S.tail_cover m i hi
  have hbranch := h.2.2 j hj k
  rw [hk, ← heq] at hbranch
  exact OrderedTree.branch_ne_truncate Prod.snd (a j).val (a j).property k hbranch

/-- A shared head records the same mask and coordinate, and forces
coordinatewise equality after one truncation. This is the equality needed
to merge partition classes or to use a stable truncation partition. -/
theorem admissible_shared_head (S : MaskSystem C B Mask) {Q s : ℕ} {m n : Mask}
    {a b : C → S.Colors Q (s + 1)} (ha : S.Admissible m a) (hb : S.Admissible n b)
    {j k : C} (hj : j ∉ S.input m) (hk : k ∉ S.input n) (heq : a j = b k) :
    m = n ∧ j = k ∧ ∀ i, (a i).truncate s = (b i).truncate s := by
  have hrole := congrArg (fun A : S.Colors Q (s + 1) =>
    (OrderedTree.root A.val).1.val) heq
  rw [ha.1 j hj, hb.1 k hk] at hrole
  have hmn : m = n := congrArg Prod.fst hrole
  have hjk : j = k := congrArg Prod.snd hrole
  subst n
  subst k
  have hbranch (l : B) : OrderedTree.branch (a j).val l = OrderedTree.branch (b j).val l :=
    congrArg (fun A : S.Colors Q (s + 1) => OrderedTree.branch A.val l) heq
  have hnum : (OrderedTree.root (a j).val).2 = (OrderedTree.root (b j).val).2 :=
    congrArg (fun A : S.Colors Q (s + 1) => (OrderedTree.root A.val).2) heq
  refine ⟨rfl, rfl, ?_⟩
  intro i
  classical
  by_cases hi : i ∈ S.input m
  · obtain ⟨l, hl⟩ := S.tail_cover m i hi
    apply Subtype.ext
    change OrderedTree.truncate s (a i).val = OrderedTree.truncate s (b i).val
    calc
      _ = OrderedTree.branch (a j).val l := by rw [ha.2.2 j hj l, hl]
      _ = OrderedTree.branch (b j).val l := hbranch l
      _ = _ := by rw [hb.2.2 j hk l, hl]
  · have hi_eq : a i = b i := by
      apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext
        · apply Subtype.ext
          exact (ha.1 i hi).trans (hb.1 i hi).symm
        · exact (ha.2.1 i hi j hj).trans (hnum.trans (hb.2.1 j hk i hi))
      · funext l
        calc
          _ = OrderedTree.truncate s (a (S.tail m l)).val := ha.2.2 i hi l
          _ = OrderedTree.branch (a j).val l := (ha.2.2 j hj l).symm
          _ = OrderedTree.branch (b j).val l := hbranch l
          _ = OrderedTree.truncate s (b (S.tail m l)).val := hb.2.2 j hk l
          _ = _ := (hb.2.2 i hi l).symm
    exact congrArg (OrderedTree.Color.truncate s) hi_eq

/-- Any prescribed tails have an admissible completion as soon as there
is one more number than the total number of nodes in their truncations. -/
theorem exists_completion (S : MaskSystem C B Mask) {Q s : ℕ}
    (hQ : Fintype.card B * OrderedTree.nodeCount B s < Q)
    (m : Mask) (a : C → S.Colors Q (s + 1)) :
    ∃ b : C → S.Colors Q (s + 1), S.Admissible m b ∧
      ∀ i ∈ S.input m, b i = a i := by
  classical
  let forbidden : Finset (Fin Q) := Finset.univ.biUnion fun k : B =>
    OrderedTree.numbers Prod.snd (OrderedTree.truncate s (a (S.tail m k)).val)
  have hcard : forbidden.card ≤ Fintype.card B * OrderedTree.nodeCount B s := by
    calc
      forbidden.card ≤ ∑ k : B,
          (OrderedTree.numbers Prod.snd
            (OrderedTree.truncate s (a (S.tail m k)).val)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : B, OrderedTree.nodeCount B s :=
        Finset.sum_le_sum fun k _ => OrderedTree.numbers_card_le Prod.snd _
      _ = _ := by simp
  have hsmall : forbidden.card < (Finset.univ : Finset (Fin Q)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard.trans_lt hQ
  obtain ⟨gamma, _, hgamma⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  let newHead (j : C) (hj : j ∉ S.input m) : S.Colors Q (s + 1) :=
    ⟨((⟨(m, j), hj⟩, gamma),
      fun k => OrderedTree.truncate s (a (S.tail m k)).val),
      ⟨fun k => OrderedTree.valid_truncate Prod.snd s _ (a (S.tail m k)).property,
       fun k hk => hgamma (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩)⟩⟩
  let b (j : C) : S.Colors Q (s + 1) :=
    if hj : j ∈ S.input m then a j else newHead j hj
  have hb_head (j : C) (hj : j ∉ S.input m) : b j = newHead j hj := by simp [b, hj]
  have hb_input (j : C) (hj : j ∈ S.input m) : b j = a j := by simp [b, hj]
  refine ⟨b, ⟨?_, ?_, ?_⟩, hb_input⟩
  · intro j hj
    rw [hb_head j hj]
    rfl
  · intro j hj k hk
    rw [hb_head j hj, hb_head k hk]
    rfl
  · intro j hj k
    rw [hb_head j hj, hb_input (S.tail m k) (S.tail_mem m k)]
    rfl

/-- The actual typed finite palette: the role and tree tests are applied
to the underlying colors, while the tags enforce coordinate types. -/
def palette (S : MaskSystem C B Mask) (coordType : C → Θ) (Q s : ℕ) :
    TypedPalette coordType (Prod.fst : Θ × S.Colors Q (s + 1) → Θ) where
  allowed := {a | WellTyped coordType Prod.fst a ∧
    ∃ m, S.Admissible m (fun i => (a i).2)}
  wellTyped := fun _ h => h.1

theorem palette_positive_completion (S : MaskSystem C B Mask)
    (coordType : C → Θ) {Q s : ℕ}
    (hQ : Fintype.card B * OrderedTree.nodeCount B s < Q) :
    (S.palette coordType Q s).HasPositiveCompletion S.masks := by
  intro I hI a ha
  obtain ⟨m, rfl⟩ := hI
  obtain ⟨b, hb, hpreserve⟩ := S.exists_completion hQ m (fun i => (a i).2)
  refine ⟨fun i => (coordType i, b i), ⟨fun _ => rfl, m, hb⟩, ?_⟩
  intro i hi
  exact Prod.ext (ha i).symm (hpreserve i hi)

/-- Choosing `Q = 1 + t + ... + t^(s+1)` supplies the required spare number. -/
theorem palette_positive_completion_nodeCount (S : MaskSystem C B Mask)
    (coordType : C → Θ) (s : ℕ) :
    (S.palette coordType (OrderedTree.nodeCount B (s + 1)) s).HasPositiveCompletion
      S.masks := by
  apply S.palette_positive_completion
  simp only [OrderedTree.nodeCount]
  omega

theorem palette_colorType_surjective [Nonempty B] [Nonempty Mask]
    (S : MaskSystem C B Mask) (s : ℕ) :
    Function.Surjective
      (Prod.fst : Θ × S.Colors (OrderedTree.nodeCount B (s + 1)) (s + 1) → Θ) := by
  have hc := OrderedTree.color_nonempty (B := B) (R := S.Role)
    (OrderedTree.depth_lt_nodeCount (B := B) (s + 1))
  obtain ⟨c⟩ := hc
  intro theta
  exact ⟨(theta, c), rfl⟩

end MaskSystem
end TreePalette
end GeneralUniformTuran
