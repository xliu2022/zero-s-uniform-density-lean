module

public import GeneralUniformTuran.TreePalette

/-!
# Restricting ordered tree colors to a prescribed depth

Restriction preserves the root and every branch position. It composes
exactly, agrees with one-step truncation, and preserves numerical validity.
Consequently an admissible palette row remains admissible at every smaller
positive depth. The color types beyond the original depth are never used.
-/

@[expose] public section

namespace GeneralUniformTuran
namespace OrderedTree

universe u uN

variable {B X : Type u}

/-- Retain the levels through depth `s` of a tree of depth `M`. -/
def restrict : {s M : ℕ} → s ≤ M → Tree B X M → Tree B X s
  | 0, _, _, A => root A
  | s + 1, 0, h, _ => False.elim ((Nat.not_succ_le_zero s) h)
  | _s + 1, _M + 1, h, A =>
      (A.1, fun k => restrict (Nat.le_of_succ_le_succ h) (A.2 k))

@[simp] theorem restrict_zero {M : ℕ} (h : 0 ≤ M) (A : Tree B X M) :
    restrict h A = root A := rfl

@[simp] theorem root_restrict {s M : ℕ} (h : s ≤ M) (A : Tree B X M) :
    root (restrict h A) = root A := by
  cases s with
  | zero => rfl
  | succ s =>
      cases M with
      | zero => omega
      | succ M => rfl

@[simp] theorem branch_restrict {s M : ℕ} (h : s ≤ M)
    (A : Tree B X (M + 1)) (k : B) :
    branch (restrict (Nat.succ_le_succ h) A) k = restrict h (branch A k) := rfl

@[simp] theorem restrict_self {M : ℕ} (A : Tree B X M) :
    restrict (Nat.le_refl M) A = A := by
  induction M with
  | zero => rfl
  | succ M ih =>
      apply Prod.ext
      · rfl
      · funext k
        exact ih (A.2 k)

theorem restrict_restrict {s t M : ℕ} (hst : s ≤ t) (htM : t ≤ M)
    (A : Tree B X M) :
    restrict hst (restrict htM A) = restrict (hst.trans htM) A := by
  induction s generalizing t M with
  | zero => exact root_restrict htM A
  | succ s ih =>
      cases t with
      | zero => omega
      | succ t =>
          cases M with
          | zero => omega
          | succ M =>
              apply Prod.ext
              · rfl
              · funext k
                exact ih (Nat.le_of_succ_le_succ hst)
                  (Nat.le_of_succ_le_succ htM) (A.2 k)

@[simp] theorem restrict_one_level (M : ℕ) (A : Tree B X (M + 1)) :
    restrict (Nat.le_succ M) A = truncate M A := by
  induction M with
  | zero => rfl
  | succ M ih =>
      apply Prod.ext
      · rfl
      · funext k
        exact ih (A.2 k)

theorem restrict_truncate {s M : ℕ} (h : s ≤ M) (A : Tree B X (M + 1)) :
    restrict h (truncate M A) = restrict (h.trans (Nat.le_succ M)) A := by
  rw [← restrict_one_level]
  exact restrict_restrict h (Nat.le_succ M) A

theorem truncate_restrict {s M : ℕ} (h : s + 1 ≤ M) (A : Tree B X M) :
    truncate s (restrict h A) = restrict ((Nat.le_succ s).trans h) A := by
  rw [← restrict_one_level]
  exact restrict_restrict (Nat.le_succ s) h A

variable [Fintype B] {N : Type uN} [DecidableEq N]

theorem numbers_restrict_subset (num : X → N) {s M : ℕ} (h : s ≤ M)
    (A : Tree B X M) : numbers num (restrict h A) ⊆ numbers num A := by
  induction s generalizing M with
  | zero =>
      intro x hx
      have hx' : x = num (root A) := Finset.mem_singleton.mp hx
      subst x
      exact root_mem_numbers num A
  | succ s ih =>
      cases M with
      | zero => omega
      | succ M =>
          intro x hx
          rcases Finset.mem_insert.mp hx with hx | hx
          · exact Finset.mem_insert.mpr (Or.inl hx)
          · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨k, Finset.mem_univ k, ih (Nat.le_of_succ_le_succ h) (A.2 k) hk⟩)

theorem valid_restrict (num : X → N) {s M : ℕ} (h : s ≤ M)
    (A : Tree B X M) (hA : Valid num A) : Valid num (restrict h A) := by
  induction s generalizing M with
  | zero => trivial
  | succ s ih =>
      cases M with
      | zero => omega
      | succ M =>
          refine ⟨fun k => ih (Nat.le_of_succ_le_succ h) (A.2 k) (hA.1 k), ?_⟩
          intro k hk
          exact hA.2 k (numbers_restrict_subset num (Nat.le_of_succ_le_succ h) (A.2 k) hk)

namespace Color

variable {R : Type u} {Q : ℕ}

/-- Restriction of a valid tree color, retaining its numerical validity. -/
def restrict {s M : ℕ} (A : Color B R Q M) (h : s ≤ M) : Color B R Q s :=
  ⟨OrderedTree.restrict h A.val, OrderedTree.valid_restrict Prod.snd h A.val A.property⟩

@[simp] theorem restrict_val {s M : ℕ} (A : Color B R Q M) (h : s ≤ M) :
    (A.restrict h).val = OrderedTree.restrict h A.val := rfl

@[simp] theorem restrict_self {M : ℕ} (A : Color B R Q M) :
    A.restrict (Nat.le_refl M) = A := by
  apply Subtype.ext
  exact OrderedTree.restrict_self A.val

theorem restrict_restrict {s t M : ℕ} (A : Color B R Q M)
    (hst : s ≤ t) (htM : t ≤ M) :
    (A.restrict htM).restrict hst = A.restrict (hst.trans htM) := by
  apply Subtype.ext
  exact OrderedTree.restrict_restrict hst htM A.val

@[simp] theorem restrict_one_level {M : ℕ} (A : Color B R Q (M + 1)) :
    A.restrict (Nat.le_succ M) = A.truncate M := by
  apply Subtype.ext
  exact OrderedTree.restrict_one_level M A.val

theorem restrict_truncate {s M : ℕ} (h : s ≤ M) (A : Color B R Q (M + 1)) :
    (A.truncate M).restrict h = A.restrict (h.trans (Nat.le_succ M)) := by
  apply Subtype.ext
  exact OrderedTree.restrict_truncate h A.val

theorem truncate_restrict {s M : ℕ} (h : s + 1 ≤ M) (A : Color B R Q M) :
    (A.restrict h).truncate s = A.restrict ((Nat.le_succ s).trans h) := by
  apply Subtype.ext
  exact OrderedTree.truncate_restrict h A.val

end Color
end OrderedTree

namespace TreePalette.MaskSystem

universe u

variable {C B Mask : Type u} [Fintype B]

/-- Every smaller positive-depth restriction preserves the same witnessing
mask and all three tree-admissibility conditions. -/
theorem admissible_restrict (S : MaskSystem C B Mask) {Q s M : ℕ} {m : Mask}
    {a : C → S.Colors Q (M + 1)} (hdepth : s ≤ M) (h : S.Admissible m a) :
    S.Admissible m (fun i => (a i).restrict (Nat.succ_le_succ hdepth)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    simpa only [OrderedTree.Color.restrict, OrderedTree.root_restrict] using h.1 j hj
  · intro j hj k hk
    simpa only [OrderedTree.Color.restrict, OrderedTree.root_restrict] using h.2.1 j hj k hk
  · intro j hj k
    change OrderedTree.branch
        (OrderedTree.restrict (Nat.succ_le_succ hdepth) (a j).val) k =
      OrderedTree.truncate s
        (OrderedTree.restrict (Nat.succ_le_succ hdepth) (a (S.tail m k)).val)
    rw [OrderedTree.branch_restrict hdepth, h.2.2 j hj k,
      OrderedTree.restrict_truncate hdepth,
      OrderedTree.truncate_restrict (Nat.succ_le_succ hdepth)]

end TreePalette.MaskSystem
end GeneralUniformTuran
