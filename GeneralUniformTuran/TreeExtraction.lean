module

public import GeneralUniformTuran.TreeTransport
public import GeneralUniformTuran.TreeRestrictions
public import GeneralUniformTuran.RowPartitionCriterion
public import GeneralUniformTuran.TruncationPlateau
public import GeneralUniformTuran.FiniteWalks
public import GeneralUniformTuran.LabelRelabeling

/-!
# Extracting a layering from a stable tree coloring

At a depth where truncation identifies no additional occurring tagged
colors, the tree identities imply (Q1) and (Q2). The used colors, whose
number is bounded by the depth, support the numerical transport graph.
Injectivity of bounded walks makes that graph acyclic.
-/

@[expose] public section

namespace GeneralUniformTuran
namespace TreePalette.MaskSystem

universe u uV uE uT

variable {C B Mask : Type u} {V : Type uV} {E : Type uE} {Θ : Type uT}
variable [Fintype B]
variable {coordType : C → Θ} {varType : V → Θ}

def treeLabeling (S : MaskSystem C B Mask)
    (A : TypedArray (E := E) coordType varType) {Q d : ℕ}
    (color : V → S.Colors Q d) :
    A.Labeling (Prod.fst : Θ × S.Colors Q d → Θ) where
  label := fun v => (varType v, color v)
  wellTyped := fun _ => rfl

/-- The concrete row partition at a stable positive depth. -/
def stableRowPartition (S : MaskSystem C B Mask)
    (A : TypedArray (E := E) coordType varType) {Q s : ℕ}
    (color : V → S.Colors Q (s + 1)) (mask : E → Mask)
    (hadm : ∀ e, S.Admissible (mask e) (fun i => color (A.row e i)))
    (hstable : ∀ v w, varType v = varType w →
      (color v).truncate s = (color w).truncate s → color v = color w) :
    A.RowPartition (Prod.fst : Θ × S.Colors Q (s + 1) → Θ) S.masks where
  labeling := S.treeLabeling A color
  input := fun e => S.input (mask e)
  input_mem := fun e => ⟨mask e, rfl⟩
  has_head := fun e => S.has_head (mask e)
  head_injective := by
    intro e i hi j hj heq
    exact S.admissible_head_injective (hadm e) hi hj (congrArg Prod.snd heq)
  head_avoids_input := by
    intro e i hi j hj heq
    exact S.admissible_head_ne_tail (hadm e) hi hj (congrArg Prod.snd heq)
  shared_head := by
    intro e f i j hi hj heq
    obtain ⟨hm, hij, htrunc⟩ :=
      S.admissible_shared_head (hadm e) (hadm f) hi hj (congrArg Prod.snd heq)
    refine ⟨congrArg S.input hm, hij, ?_⟩
    funext k
    have htype : varType (A.row e k) = varType (A.row f k) :=
      (A.wellTyped e k).trans (A.wellTyped f k).symm
    exact Prod.ext htype (hstable _ _ htype (htrunc k))

theorem stableRowPartition_acyclic [Fintype V] (S : MaskSystem C B Mask)
    (A : TypedArray (E := E) coordType varType) {Q s : ℕ}
    (color : V → S.Colors Q (s + 1)) (mask : E → Mask)
    (hadm : ∀ e, S.Admissible (mask e) (fun i => color (A.row e i)))
    (hstable : ∀ v w, varType v = varType w →
      (color v).truncate s = (color w).truncate s → color v = color w)
    (hsize : TruncationPlateau.imageCard (fun v => (varType v, color v)) ≤ s + 1) :
    Acyclic (S.stableRowPartition A color mask hadm hstable).Depends := by
  classical
  let labels := TruncationPlateau.colorImage (fun v => (varType v, color v))
  let tree (x : ↥labels) : OrderedTree.Tree B (ULift.{u} (Fin Q)) (s + 1) :=
    OrderedTree.numProfile x.val.2
  let R (x y : ↥labels) : Prop := OrderedTree.Step (tree x) (tree y)
  have hcard : Fintype.card ↥labels ≤ s + 1 := by
    simpa only [Fintype.card_coe, TruncationPlateau.imageCard, labels] using hsize
  have hR : Acyclic R := by
    apply FiniteWalks.acyclic_of_injective_walks R (s + 1) hcard
    intro w hw
    exact OrderedTree.walk_injective ULift.down tree
      (fun x => OrderedTree.numProfile_valid x.val.2) w hw
  let head (e : E) : C := Classical.choose (S.has_head (mask e))
  have hhead (e : E) : head e ∉ S.input (mask e) :=
    Classical.choose_spec (S.has_head (mask e))
  let rep (e : E) : ↥labels :=
    ⟨(varType (A.row e (head e)), color (A.row e (head e))),
      (TruncationPlateau.mem_colorImage _ _).mpr ⟨A.row e (head e), rfl⟩⟩
  have hedge {e f : E}
      (h : (S.stableRowPartition A color mask hadm hstable).Depends e f) :
      R (rep e) (rep f) := by
    obtain ⟨i, hi, j, hj, heq⟩ := h
    have hcolor : color (A.row e i) = color (A.row f j) := congrArg Prod.snd heq
    have hsource : tree (rep e) = OrderedTree.numProfile (color (A.row f j)) :=
      (S.admissible_head_profiles (hadm e) (hhead e) hi).trans
        (congrArg OrderedTree.numProfile hcolor)
    change OrderedTree.Step (tree (rep e)) (tree (rep f))
    rw [hsource]
    exact S.admissible_profile_step (hadm f) hj (hhead f)
  have hpath {e f : E}
      (h : Relation.TransGen (S.stableRowPartition A color mask hadm hstable).Depends e f) :
      Relation.TransGen R (rep e) (rep f) := by
    induction h with
    | single h => exact .single (hedge h)
    | tail _ h ih => exact ih.tail (hedge h)
  intro e he
  exact hR (rep e) (hpath he)

/-- A stable tree coloring using at most its depth many tagged colors
gives the complete layered witness in the original coordinate positions. -/
theorem layering_of_stable_coloring [Fintype V] [Fintype E]
    (S : MaskSystem C B Mask) (A : TypedArray (E := E) coordType varType) {Q s : ℕ}
    (color : V → S.Colors Q (s + 1)) (mask : E → Mask)
    (hadm : ∀ e, S.Admissible (mask e) (fun i => color (A.row e i)))
    (hstable : ∀ v w, varType v = varType w →
      (color v).truncate s = (color w).truncate s → color v = color w)
    (hsize : TruncationPlateau.imageCard (fun v => (varType v, color v)) ≤ s + 1) :
    Nonempty (A.Layering (Prod.fst : Θ × S.Colors Q (s + 1) → Θ) S.masks) := by
  obtain ⟨p, hp⟩ := (S.stableRowPartition A color mask hadm hstable).exists_acyclic_patternPartition
    (S.stableRowPartition_acyclic A color mask hadm hstable hsize)
  exact p.toLayering hp

/-- Every admissible tree coloring on at most `d + 1` actual variables
has a layered labeling. The stable depth is selected by counting the
occurring truncated tagged colors, so no merging certificate is assumed. -/
theorem layering_of_bounded_coloring [Fintype C] [Fintype Mask]
    [Fintype V] [Fintype E] (S : MaskSystem C B Mask)
    (A : TypedArray (E := E) coordType varType) {Q d : ℕ}
    (color : V → S.Colors Q (d + 1)) (mask : E → Mask)
    (hadm : ∀ e, S.Admissible (mask e) (fun i => color (A.row e i)))
    (hsize : Fintype.card V ≤ d + 1) :
    Nonempty (A.Layering (Prod.fst : Θ × ℕ → Θ) S.masks) := by
  classical
  by_cases hv : Nonempty V
  · let : Nonempty V := hv
    let Col (k : Fin ((d + 1) + 1)) := Θ × S.Colors Q k.val
    let c (k : Fin ((d + 1) + 1)) (v : V) : Col k :=
      (varType v, (color v).restrict (Nat.le_of_lt_succ k.isLt))
    let trunc (k : Fin (d + 1)) (x : Col k.succ) : Col k.castSucc :=
      (x.1, x.2.truncate k.val)
    have hcompat (k : Fin (d + 1)) (v : V) : trunc k (c k.succ v) = c k.castSucc v := by
      exact Prod.ext rfl (OrderedTree.Color.truncate_restrict _ (color v))
    obtain ⟨k, _, hsmall, hkernel⟩ :=
      TruncationPlateau.exists_kernel_plateau_fin Col c trunc hcompat hsize
    have hk : k.val ≤ d := Nat.le_of_lt_succ k.isLt
    let fine (v : V) : S.Colors Q (k.val + 1) :=
      (color v).restrict (Nat.succ_le_succ hk)
    have hfine (e : E) : S.Admissible (mask e) (fun i => fine (A.row e i)) :=
      S.admissible_restrict hk (hadm e)
    have hstable (v w : V) (ht : varType v = varType w)
        (hc : (fine v).truncate k.val = (fine w).truncate k.val) : fine v = fine w := by
      have hlo : c k.castSucc v = c k.castSucc w := by
        apply Prod.ext ht
        simpa only [fine, OrderedTree.Color.truncate_restrict] using hc
      exact congrArg Prod.snd ((hkernel v w).mpr hlo)
    obtain ⟨layer⟩ := S.layering_of_stable_coloring A fine mask hfine hstable hsmall
    exact ⟨layer.numberColors⟩
  · refine ⟨{
      labeling := { label := fun v => (varType v, 0), wellTyped := fun _ => rfl }
      stages := []
      distinct := by simp
      covers := ?_
      occurs := ?_
      fresh := trivial
    }⟩
    · intro e
      obtain ⟨i, _⟩ := S.has_head (mask e)
      exact False.elim (hv ⟨A.row e i⟩)
    · intro s hs
      exact False.elim (List.not_mem_nil hs)

/-- The universal extraction theorem for the constructed finite palette.
It holds for every numerical alphabet size; the prescribed `nodeCount`
size is used separately to guarantee positive completion. -/
theorem admits_bounded_palette_layering [Fintype C] [Fintype Mask]
    [Fintype V] [Fintype E] (S : MaskSystem C B Mask)
    (A : TypedArray (E := E) coordType varType) {Q d : ℕ}
    (hsize : Fintype.card V ≤ d + 1)
    (hA : A.Admits (S.palette coordType Q d)) :
    Nonempty (A.Layering (Prod.fst : Θ × ℕ → Θ) S.masks) := by
  classical
  obtain ⟨chi, _, hrows⟩ := hA
  have hex (e : E) : ∃ m, S.Admissible m (fun i => (chi (A.row e i)).2) :=
    (hrows e).2
  choose mask hadm using hex
  exact S.layering_of_bounded_coloring A (fun v => (chi v).2) mask hadm hsize

/-- One finite positive-completion palette detects layering for all arrays
within the variable bound, with their coordinate positions unchanged. -/
theorem layering_iff_admits_tree_palette [Fintype C] [Fintype Mask]
    [Fintype V] [Fintype E] [Nonempty B] [Nonempty Mask]
    (S : MaskSystem C B Mask) (A : TypedArray (E := E) coordType varType)
    (d : ℕ) (hsize : Fintype.card V ≤ d + 1) :
    Nonempty (A.Layering (Prod.fst : Θ × ℕ → Θ) S.masks) ↔
      A.Admits (S.palette coordType (OrderedTree.nodeCount B (d + 1)) d) := by
  constructor
  · rintro ⟨w⟩
    exact w.admits _ (S.palette_positive_completion_nodeCount coordType d)
      (S.palette_colorType_surjective d)
  · exact S.admits_bounded_palette_layering A hsize

end TreePalette.MaskSystem
end GeneralUniformTuran
