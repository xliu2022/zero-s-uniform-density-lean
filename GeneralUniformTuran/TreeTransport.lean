module

public import GeneralUniformTuran.TreePalette

/-!
# Bounded walks in valid ordered trees

A dependency transports a truncated source tree into one branch of the
target tree. A walk of length at most the tree depth cannot return to its
starting tree: its root number would occur strictly below itself.
-/

@[expose] public section

namespace GeneralUniformTuran

namespace LengthPath

variable {α β : Type*}

/-- An actual directed walk with exactly the specified number of edges. -/
inductive Path (R : α → α → Prop) : ℕ → α → α → Prop
  | nil (a : α) : Path R 0 a a
  | snoc {n : ℕ} {a b c : α} : Path R n a b → R b c → Path R (n + 1) a c

theorem map {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ a b, R a b → S (f a) (f b)) {n : ℕ} {a b : α}
    (h : Path R n a b) : Path S n (f a) (f b) := by
  induction h with
  | nil a => exact .nil _
  | snoc _ h ih => exact ih.snoc (hf _ _ h)

theorem of_segment {R : α → α → Prop} {d : ℕ} (w : Fin (d + 1) → α)
    (hw : ∀ i : Fin d, R (w i.castSucc) (w i.succ))
    (start len : ℕ) (hb : start + len ≤ d) :
    Path R len (w ⟨start, by omega⟩) (w ⟨start + len, by omega⟩) := by
  induction len with
  | zero => exact .nil _
  | succ len ih =>
      have hp := ih (by omega : start + len ≤ d)
      have he := hw ⟨start + len, by omega⟩
      exact hp.snoc he

end LengthPath

namespace OrderedTree

universe u uN

variable {B X Y : Type u} {N : Type uN}

def map (f : X → Y) : {d : ℕ} → Tree B X d → Tree B Y d
  | 0, A => f A
  | _ + 1, A => (f A.1, fun k => map f (A.2 k))

@[simp] theorem root_map (f : X → Y) {d : ℕ} (A : Tree B X d) :
    root (map f A) = f (root A) := by cases d <;> rfl

@[simp] theorem branch_map (f : X → Y) {s : ℕ} (A : Tree B X (s + 1)) (k : B) :
    branch (map f A) k = map f (branch A k) := rfl

theorem truncate_map (f : X → Y) (s : ℕ) (A : Tree B X (s + 1)) :
    truncate s (map f A) = map f (truncate s A) := by
  induction s with
  | zero => rfl
  | succ s ih =>
      apply Prod.ext
      · rfl
      · funext k
        exact ih (A.2 k)

/-- The source truncation appears as a branch of the target. -/
def Step : {d : ℕ} → Tree B X d → Tree B X d → Prop
  | 0, _, _ => False
  | s + 1, A, D => ∃ k, branch D k = truncate s A

theorem step_truncate {s : ℕ} {A D : Tree B X (s + 2)} (h : Step A D) :
    Step (truncate (s + 1) A) (truncate (s + 1) D) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [branch_truncate, hk]

theorem path_truncate {s n : ℕ} {A D : Tree B X (s + 1)}
    (h : LengthPath.Path Step n A D) (hn : n ≤ s) :
    LengthPath.Path Step n (truncate s A) (truncate s D) := by
  cases s with
  | zero =>
      have hn' : n = 0 := Nat.eq_zero_of_le_zero hn
      subst n
      cases h
      exact .nil _
  | succ s =>
      exact LengthPath.map (truncate (s + 1)) (fun _ _ h => step_truncate h) h

variable [Fintype B] [DecidableEq N]

theorem numbers_map (f : X → Y) (num : Y → N) {d : ℕ} (A : Tree B X d) :
    numbers num (map f A) = numbers (num ∘ f) A := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [map, numbers, ih, Function.comp_apply]

theorem valid_map (f : X → Y) (num : Y → N) {d : ℕ} {A : Tree B X d}
    (h : Valid (num ∘ f) A) : Valid num (map f A) := by
  induction d with
  | zero => trivial
  | succ d ih =>
      refine ⟨fun k => ih (h.1 k), ?_⟩
      intro k hk
      change num (f A.1) ∈ numbers num (map f (A.2 k)) at hk
      rw [numbers_map] at hk
      exact h.2 k hk

/-- Forget the role at every node while keeping the entire numerical
profile. `ULift` permits arbitrary universe levels for the branch type. -/
def numProfile {R : Type u} {Q d : ℕ} (A : Color B R Q d) :
    Tree B (ULift.{u} (Fin Q)) d :=
  map (fun x : R × Fin Q => ULift.up x.2) A.val

theorem numProfile_valid {R : Type u} {Q d : ℕ} (A : Color B R Q d) :
    Valid ULift.down (numProfile A) :=
  valid_map (fun x : R × Fin Q => ULift.up x.2) ULift.down A.property

theorem path_root_mem_numbers (num : X → N) {n d : ℕ}
    {A D : Tree B X d} (hn : n ≤ d) (h : LengthPath.Path Step n A D) :
    num (root A) ∈ numbers num D := by
  induction n generalizing d with
  | zero => cases h; exact root_mem_numbers num _
  | succ n ih =>
      cases d with
      | zero => omega
      | succ s =>
          cases h with
          | snoc hp he =>
              obtain ⟨k, hk⟩ := he
              have hmem := ih (by omega : n ≤ s) (path_truncate hp (by omega))
              rw [root_truncate, ← hk] at hmem
              exact numbers_branch_subset num _ k hmem

/-- Any positive walk within the available depth places the starting
root number in a proper branch of the final tree. -/
theorem path_root_mem_branch (num : X → N) {n s : ℕ}
    {A D : Tree B X (s + 1)} (hn : n ≤ s)
    (h : LengthPath.Path Step (n + 1) A D) :
    ∃ k, num (root A) ∈ numbers num (branch D k) := by
  cases h with
  | snoc hp he =>
      obtain ⟨k, hk⟩ := he
      have hmem := path_root_mem_numbers num hn (path_truncate hp hn)
      rw [root_truncate, ← hk] at hmem
      exact ⟨k, hmem⟩

theorem no_short_return (num : X → N) {n d : ℕ} {A : Tree B X d}
    (hvalid : Valid num A) (hpos : 0 < n) (hbound : n ≤ d)
    (h : LengthPath.Path Step n A A) : False := by
  cases n with
  | zero => omega
  | succ n =>
      cases d with
      | zero => omega
      | succ s =>
          obtain ⟨k, hk⟩ := path_root_mem_branch num (by omega : n ≤ s) h
          exact hvalid.2 k hk

/-- Among valid trees, every walk with at most `d` steps has distinct
vertices whenever equality of vertices entails equality of their trees. -/
theorem walk_injective {α : Type*} (num : X → N) {d : ℕ}
    (tree : α → Tree B X d) (hvalid : ∀ a, Valid num (tree a))
    (w : Fin (d + 1) → α)
    (hw : ∀ i : Fin d, Step (tree (w i.castSucc)) (tree (w i.succ))) :
    Function.Injective w := by
  have hne (i j : Fin (d + 1)) (hij : i.val < j.val) : w i ≠ w j := by
    intro heq
    have hp := LengthPath.of_segment (fun k => tree (w k)) hw
      i.val (j.val - i.val) (by omega)
    have hp' : LengthPath.Path Step (j.val - i.val) (tree (w i)) (tree (w j)) := by
      simpa only [Nat.add_sub_of_le (Nat.le_of_lt hij)] using hp
    rw [← heq] at hp'
    exact no_short_return num (hvalid (w i)) (by omega) (by omega) hp'
  intro i j heq
  rcases Nat.lt_trichotomy i.val j.val with hij | hij | hji
  · exact False.elim (hne i j hij heq)
  · exact Fin.ext hij
  · exact False.elim (hne j i hji heq.symm)

end OrderedTree

namespace TreePalette.MaskSystem

universe u

variable {C B Mask : Type u} [Fintype B]

/-- All heads of an admissible row have the same numerical profile. -/
theorem admissible_head_profiles (S : MaskSystem C B Mask) {Q s : ℕ} {m : Mask}
    {a : C → S.Colors Q (s + 1)} (h : S.Admissible m a)
    {i j : C} (hi : i ∉ S.input m) (hj : j ∉ S.input m) :
    OrderedTree.numProfile (a i) = OrderedTree.numProfile (a j) := by
  apply Prod.ext
  · exact congrArg ULift.up (h.2.1 i hi j hj)
  · funext k
    change OrderedTree.map _ (OrderedTree.branch (a i).val k) =
      OrderedTree.map _ (OrderedTree.branch (a j).val k)
    rw [h.2.2 i hi k, h.2.2 j hj k]

/-- Every tail-to-head dependency transports the complete numerical
profile into one branch of the head profile. -/
theorem admissible_profile_step (S : MaskSystem C B Mask) {Q s : ℕ} {m : Mask}
    {a : C → S.Colors Q (s + 1)} (h : S.Admissible m a)
    {i j : C} (hi : i ∈ S.input m) (hj : j ∉ S.input m) :
    OrderedTree.Step (OrderedTree.numProfile (a i)) (OrderedTree.numProfile (a j)) := by
  obtain ⟨k, hk⟩ := S.tail_cover m i hi
  refine ⟨k, ?_⟩
  change OrderedTree.branch (OrderedTree.map _ (a j).val) k =
    OrderedTree.truncate s (OrderedTree.map _ (a i).val)
  rw [OrderedTree.branch_map, OrderedTree.truncate_map, h.2.2 j hj k, hk]

end TreePalette.MaskSystem
end GeneralUniformTuran
