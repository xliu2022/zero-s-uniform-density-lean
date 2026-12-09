module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

/-!
# Stable truncation kernels at a bounded depth

The number of colors appearing on a finite nonempty variable set is a
positive integer. Compatible truncations make these numbers nondecreasing
with depth. If depth `M` uses at most `M` colors, some positive depth has
the same color count as its predecessor, and its count is at most its depth.
At that depth truncation is injective on the colors actually used, so the
two colorings have the same equality classes.

The color types may be infinite. Only the variable carrier is finite.
The bounded-depth version needs no color types or colorings beyond `M`.
-/

@[expose] public section

open scoped Classical

namespace GeneralUniformTuran
namespace TruncationPlateau

/-- A bounded positive integer sequence with nondecreasing adjacent terms
has a plateau whose value fits within its positive depth. -/
theorem exists_plateau_of_step (c : ℕ → ℕ) (M : ℕ)
    (hpos : ∀ s, s ≤ M → 0 < c s)
    (hstep : ∀ s, s < M → c s ≤ c (s + 1)) (hbound : c M ≤ M) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ M ∧ c s = c (s - 1) ∧ c s ≤ s := by
  revert hpos hstep hbound
  induction M with
  | zero =>
      intro hpos _ hbound
      have hp := hpos 0 le_rfl
      omega
  | succ M ih =>
      intro hpos hstep hbound
      by_cases heq : c (M + 1) = c M
      · refine ⟨M + 1, by omega, le_rfl, ?_, hbound⟩
        simpa only [Nat.add_sub_cancel] using heq
      · have hle := hstep M (Nat.lt_succ_self M)
        have hprev : c M ≤ M := by omega
        obtain ⟨s, hspos, hsM, hseq, hsbound⟩ :=
          ih (fun k hk => hpos k (by omega))
            (fun k hk => hstep k (by omega)) hprev
        exact ⟨s, hspos, by omega, hseq, hsbound⟩

theorem exists_plateau (c : ℕ → ℕ) (hpos : ∀ s, 0 < c s)
    (hmono : Monotone c) (M : ℕ) (hbound : c M ≤ M) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ M ∧ c s = c (s - 1) ∧ c s ≤ s :=
  exists_plateau_of_step c M (fun s _ => hpos s)
    (fun s _ => hmono (Nat.le_succ s)) hbound

/-- A finite-index version; `s.succ` is the positive plateau depth and
`s.castSucc` its predecessor. -/
theorem exists_plateau_fin (M : ℕ) (c : Fin (M + 1) → ℕ)
    (hpos : ∀ s, 0 < c s)
    (hstep : ∀ s : Fin M, c s.castSucc ≤ c s.succ)
    (hbound : c (Fin.last M) ≤ M) :
    ∃ s : Fin M, c s.succ = c s.castSucc ∧ c s.succ ≤ s.val + 1 := by
  induction M with
  | zero =>
      have hp := hpos (Fin.last 0)
      omega
  | succ M ih =>
      by_cases heq : c (Fin.last (M + 1)) = c (Fin.last M).castSucc
      · exact ⟨Fin.last M, heq, hbound⟩
      · have hle := hstep (Fin.last M)
        have hprev : c (Fin.last M).castSucc ≤ M := by
          change c (Fin.last M).castSucc ≤ c (Fin.last (M + 1)) at hle
          omega
        obtain ⟨s, hs, hsbound⟩ := ih (fun i => c i.castSucc)
          (fun i => hpos i.castSucc) (fun i => hstep i.castSucc) hprev
        exact ⟨s.castSucc, hs, hsbound⟩

universe uV uA uB

variable {V : Type uV} [Fintype V]

/-- The finite set of colors actually used by a coloring. -/
noncomputable def colorImage {A : Type uA} (f : V → A) : Finset A :=
  Finset.univ.image f

noncomputable def imageCard {A : Type uA} (f : V → A) : ℕ := (colorImage f).card

@[simp] theorem mem_colorImage {A : Type uA} (f : V → A) (a : A) :
    a ∈ colorImage f ↔ ∃ v, f v = a := by
  simp [colorImage]

theorem imageCard_pos {A : Type uA} [Nonempty V] (f : V → A) :
    0 < imageCard f := by
  apply Finset.card_pos.mpr
  let v : V := Classical.choice inferInstance
  exact ⟨f v, (mem_colorImage f (f v)).mpr ⟨v, rfl⟩⟩

theorem imageCard_le_card {A : Type uA} (f : V → A) :
    imageCard f ≤ Fintype.card V := by
  simpa only [imageCard, colorImage, Finset.card_univ] using
    (Finset.card_image_le (s := (Finset.univ : Finset V)) (f := f))

theorem colorImage_truncation {A : Type uA} {B : Type uB}
    (coarse : V → A) (fine : V → B) (trunc : B → A)
    (hcompat : ∀ v, trunc (fine v) = coarse v) :
    (colorImage fine).image trunc = colorImage coarse := by
  simp only [colorImage, Finset.image_image, Function.comp_def, hcompat]

theorem imageCard_le_of_compatible {A : Type uA} {B : Type uB}
    (coarse : V → A) (fine : V → B) (trunc : B → A)
    (hcompat : ∀ v, trunc (fine v) = coarse v) :
    imageCard coarse ≤ imageCard fine := by
  unfold imageCard
  rw [← colorImage_truncation coarse fine trunc hcompat]
  exact Finset.card_image_le

/-- At equal image cardinalities, truncation loses no distinction between
colors appearing on actual variables. Ambient color finiteness is unnecessary. -/
theorem kernel_eq_of_imageCard_eq {A : Type uA} {B : Type uB}
    (coarse : V → A) (fine : V → B) (trunc : B → A)
    (hcompat : ∀ v, trunc (fine v) = coarse v)
    (hcard : imageCard coarse = imageCard fine) :
    ∀ u v, fine u = fine v ↔ coarse u = coarse v := by
  have hinj : Set.InjOn trunc (colorImage fine : Set B) := by
    apply Finset.card_image_iff.mp
    rw [colorImage_truncation coarse fine trunc hcompat]
    exact hcard
  intro u v
  constructor
  · intro h
    rw [← hcompat u, ← hcompat v, h]
  · intro h
    apply hinj ((mem_colorImage fine (fine u)).mpr ⟨u, rfl⟩)
      ((mem_colorImage fine (fine v)).mpr ⟨v, rfl⟩)
    simpa only [hcompat] using h

/-- The bounded-depth form used by tree-palette extraction. The positive
depth is `s.val + 1`, and the stable equality classes number at most that depth. -/
theorem exists_kernel_plateau_fin [Nonempty V] {M : ℕ}
    (C : Fin (M + 1) → Type uA) (color : (s : Fin (M + 1)) → V → C s)
    (trunc : (s : Fin M) → C s.succ → C s.castSucc)
    (hcompat : ∀ s v, trunc s (color s.succ v) = color s.castSucc v)
    (hsize : Fintype.card V ≤ M) :
    ∃ s : Fin M,
      imageCard (color s.succ) = imageCard (color s.castSucc) ∧
      imageCard (color s.succ) ≤ s.val + 1 ∧
      ∀ u v, color s.succ u = color s.succ v ↔ color s.castSucc u = color s.castSucc v := by
  obtain ⟨s, hs, hsbound⟩ := exists_plateau_fin M (fun s => imageCard (color s))
    (fun s => imageCard_pos (color s))
    (fun s => imageCard_le_of_compatible (color s.castSucc) (color s.succ)
      (trunc s) (hcompat s))
    ((imageCard_le_card (color (Fin.last M))).trans hsize)
  exact ⟨s, hs, hsbound, kernel_eq_of_imageCard_eq
    (color s.castSucc) (color s.succ) (trunc s) (hcompat s) hs.symm⟩

/-- An unbounded-index convenience version, with the same finite depth budget. -/
theorem exists_kernel_plateau [Nonempty V] (C : ℕ → Type uA)
    (color : (s : ℕ) → V → C s) (trunc : (s : ℕ) → C (s + 1) → C s)
    (hcompat : ∀ s v, trunc s (color (s + 1) v) = color s v)
    (M : ℕ) (hsize : Fintype.card V ≤ M) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ M ∧
      imageCard (color s) = imageCard (color (s - 1)) ∧
      imageCard (color s) ≤ s ∧
      ∀ u v, color s u = color s v ↔ color (s - 1) u = color (s - 1) v := by
  obtain ⟨s, hspos, hsM, hs, hsbound⟩ := exists_plateau_of_step
    (fun s => imageCard (color s)) M (fun s _ => imageCard_pos (color s))
    (fun s _ => imageCard_le_of_compatible (color s) (color (s + 1))
      (trunc s) (hcompat s)) ((imageCard_le_card (color M)).trans hsize)
  cases s with
  | zero => omega
  | succ k =>
      exact ⟨k + 1, hspos, hsM, hs, hsbound, kernel_eq_of_imageCard_eq
        (color k) (color (k + 1)) (trunc k) (hcompat k) hs.symm⟩

end TruncationPlateau
end GeneralUniformTuran
