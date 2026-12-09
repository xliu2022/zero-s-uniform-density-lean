module

public import GeneralUniformTuran.FaceLayered
public import UniformTuran.PositionConsistency
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Head shadows of different position classes

The head coordinates may have several different sizes. Upward closure, together
with uniqueness of the head colors in one common pattern, forces two incident
edges which place a vertex differently to have disjoint head shadows. The proof
uses actual shared faces, including singleton faces, rather than a cardinality
bound on the intersection of the edges.
-/

@[expose] public section

namespace GeneralUniformTuran.HeadShadowGeometry

open UniformTuran UniformTuran.UHypergraph

noncomputable section

variable {r n : ℕ}

/-- A head family is upward closed only among nonempty proper coordinates. -/
def UpwardClosed (H : Finset (ProperCoordinate r)) : Prop :=
  ∀ A ∈ H, ∀ B : ProperCoordinate r, A.val ⊆ B.val → B ∈ H

/-- Shared actual head faces must occupy the same coordinate set. -/
def HeadConsistent (F : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) : Prop :=
  ∀ e f : {e // e ∈ F.edges}, ∀ A ∈ H, ∀ B : ProperCoordinate r,
    orderedFace F e A = orderedFace F f B → A = B

/-- The heads complementary to any input downset are upward closed. -/
theorem upwardClosed_of_inputMask (S : TestFamily r) :
    UpwardClosed ((Finset.univ : Finset (ProperCoordinate r)) \ faceInputMask S) := by
  intro A hA B hAB
  have hhead : IsHead S A.val :=
    (not_mem_faceInputMask_iff_head S A).mp (Finset.mem_sdiff.mp hA).2
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    (not_mem_faceInputMask_iff_head S B).mpr (head_upward hhead hAB B.property)⟩

/-- Head color uniqueness in one common edge pattern implies the actual
geometric consistency condition. Labels belong to actual faces. -/
theorem headConsistent_of_common_pattern {L : Type*}
    (F : UHypergraph r (Fin n)) (H : Finset (ProperCoordinate r))
    (color : ActualFace r n → L) (R : ProperCoordinate r → L)
    (hpattern : ∀ e : {e // e ∈ F.edges}, ∀ A,
      color (orderedFace F e A) = R A)
    (hunique : ∀ A ∈ H, ∀ B, R A = R B → A = B) : HeadConsistent F H := by
  intro e f A hA B heq
  apply hunique A hA B
  rw [← hpattern e A, ← hpattern f B, heq]

/-- The two within-stage freshness clauses provide the needed uniqueness
against every coordinate, including input coordinates. -/
theorem headConsistent_of_fresh_pattern {L : Type*}
    (F : UHypergraph r (Fin n)) (color : ActualFace r n → L)
    (s : PatternStage (ProperCoordinate r) L) {seen : Set L}
    (hfresh : s.IsFresh seen)
    (hpattern : ∀ e : {e // e ∈ F.edges}, ∀ A,
      color (orderedFace F e A) = s.pattern A) :
    HeadConsistent F (Finset.univ \ s.input) := by
  apply headConsistent_of_common_pattern F _ color s.pattern hpattern
  intro A hA B heq
  have hhead : A ∉ s.input := (Finset.mem_sdiff.mp hA).2
  by_cases hB : B ∈ s.input
  · exact False.elim (hfresh.head_avoids_input A hhead B hB heq)
  · exact hfresh.head_injective A hhead B hB heq

theorem vertexRank_orderedEnumeration (F : UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (i : Fin r) :
    vertexRank e.val (e.val.orderEmbOfFin (F.uniform e.val e.property) i) = i.val := by
  let g := e.val.orderEmbOfFin (F.uniform e.val e.property)
  have hg : (Finset.univ : Finset (Fin r)).map g.toEmbedding = e.val :=
    Finset.map_orderEmbOfFin_univ _ _
  have hu : vertexRank (Finset.univ : Finset (Fin r)) i = i.val := by
    change (Finset.univ.filter (fun j : Fin r => j < i)).card = i.val
    have hset : Finset.univ.filter (fun j : Fin r => j < i) = Finset.Iio i := by
      ext j
      simp
    rw [hset, Fin.card_Iio]
  calc
    vertexRank e.val (g i) = vertexRank (Finset.univ.map g.toEmbedding) (g i) :=
      congrArg (fun s => vertexRank s (g i)) hg.symm
    _ = vertexRank Finset.univ i := vertexRank_map g _ i
    _ = i.val := hu

theorem facePositions_orderedFace (F : UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (A : ProperCoordinate r) :
    facePositions e.val (orderedFace F e A).val = A.val.image Fin.val := by
  change (A.val.map _).image (vertexRank e.val) = _
  rw [Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro i _
  exact vertexRank_orderedEnumeration F e i

theorem orderedFace_subset (F : UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (A : ProperCoordinate r) :
    (orderedFace F e A).val ⊆ e.val := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
  exact e.val.orderEmbOfFin_mem _ i

/-- Equal actual faces at equal coordinate sets give equal ranks for every
vertex of the shared face. -/
theorem ranks_eq_of_same_coordinate (F : UHypergraph r (Fin n))
    (e f : {e // e ∈ F.edges}) (A : ProperCoordinate r)
    (heq : orderedFace F e A = orderedFace F f A) :
    ∀ v ∈ (orderedFace F e A).val, vertexRank e.val v = vertexRank f.val v := by
  apply ranks_eq_of_facePositions_eq (orderedFace_subset F e A)
    (by rw [heq]; exact orderedFace_subset F f A)
  rw [facePositions_orderedFace, heq, facePositions_orderedFace]

/-- Recover the positions of an arbitrary actual face in an edge. -/
def coordinateSet (F : UHypergraph r (Fin n)) (e : {e // e ∈ F.edges})
    (s : Finset (Fin n)) : Finset (Fin r) :=
  Finset.univ.filter (fun i => e.val.orderEmbOfFin (F.uniform e.val e.property) i ∈ s)

@[simp] theorem mem_coordinateSet (F : UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (s : Finset (Fin n)) (i : Fin r) :
    i ∈ coordinateSet F e s ↔
      e.val.orderEmbOfFin (F.uniform e.val e.property) i ∈ s := by
  simp [coordinateSet]

theorem map_coordinateSet (F : UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (s : Finset (Fin n)) (hs : s ⊆ e.val) :
    (coordinateSet F e s).map
      (e.val.orderEmbOfFin (F.uniform e.val e.property)).toEmbedding = s := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
    exact (mem_coordinateSet F e s i).mp hi
  · intro hv
    have hvrange : v ∈ Set.range (e.val.orderEmbOfFin (F.uniform e.val e.property)) := by
      rw [Finset.range_orderEmbOfFin]
      exact hs hv
    obtain ⟨i, rfl⟩ := hvrange
    exact Finset.mem_map.mpr ⟨i, (mem_coordinateSet F e s i).mpr hv, rfl⟩

def coordinateOfFace (F : UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (s : ActualFace r n) (hs : s.val ⊆ e.val) :
    ProperCoordinate r :=
  ⟨coordinateSet F e s.val, by
    apply (isProperFace_iff_nonempty_card_lt _).mpr
    have hc : (coordinateSet F e s.val).card = s.val.card := by
      rw [← Finset.card_map (e.val.orderEmbOfFin (F.uniform e.val e.property)).toEmbedding,
        map_coordinateSet F e s.val hs]
    exact ⟨Finset.card_pos.mp (by rw [hc]; exact s.property.1.card_pos),
      hc ▸ s.property.2⟩⟩

@[simp] theorem orderedFace_coordinateOfFace (F : UHypergraph r (Fin n))
    (e : {e // e ∈ F.edges}) (s : ActualFace r n) (hs : s.val ⊆ e.val) :
    orderedFace F e (coordinateOfFace F e s hs) = s := by
  apply Subtype.ext
  exact map_coordinateSet F e s.val hs

/-- Heads used by a family of actual edges. Faces of different arities share
one carrier, so this disjointness statement includes all ranks at once. -/
def shadow (F : UHypergraph r (Fin n)) (H : Finset (ProperCoordinate r))
    (E : Finset {e // e ∈ F.edges}) : Finset (ActualFace r n) :=
  E.biUnion (fun e => H.image (orderedFace F e))

@[simp] theorem mem_shadow (F : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) (E : Finset {e // e ∈ F.edges})
    (s : ActualFace r n) :
    s ∈ shadow F H E ↔ ∃ e ∈ E, ∃ A ∈ H, orderedFace F e A = s := by
  simp [shadow]

/-- A shared head forces every shared vertex to have the same rank. The
extra vertex is adjoined to the head when it does not already belong to it. -/
theorem ranks_eq_of_shared_head_of_pair (F : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) (hup : UpwardClosed H)
    (e f : {e // e ∈ F.edges})
    (hconsistent : ∀ A ∈ H, ∀ B : ProperCoordinate r,
      orderedFace F e A = orderedFace F f B → A = B)
    (A : ProperCoordinate r) (hA : A ∈ H) (B : ProperCoordinate r)
    (hface : orderedFace F e A = orderedFace F f B)
    (v : Fin n) (hve : v ∈ e.val) (hvf : v ∈ f.val) :
    vertexRank e.val v = vertexRank f.val v := by
  have hAB := hconsistent A hA B hface
  subst B
  by_cases hvA : v ∈ (orderedFace F e A).val
  · exact ranks_eq_of_same_coordinate F e f A hface v hvA
  by_cases hef : e.val = f.val
  · rw [hef]
  let p : Finset (Fin n) := insert v (orderedFace F e A).val
  have hpe : p ⊆ e.val := Finset.insert_subset hve (orderedFace_subset F e A)
  have hpf : p ⊆ f.val := by
    apply Finset.insert_subset hvf
    rw [hface]
    exact orderedFace_subset F f A
  have hplt : p.card < r := by
    rw [← F.uniform e.val e.property]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hpe, ?_⟩
    intro hpeq
    apply hef
    apply Finset.eq_of_subset_of_card_le (hpeq ▸ hpf)
    rw [F.uniform e.val e.property, F.uniform f.val f.property]
  let P : ActualFace r n := ⟨p, Finset.insert_nonempty _ _, hplt⟩
  let C := coordinateOfFace F e P hpe
  let D := coordinateOfFace F f P hpf
  have hAC : A.val ⊆ C.val := by
    intro i hi
    apply (mem_coordinateSet F e P.val i).mpr
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  have hC : C ∈ H := hup A hA C hAC
  have hCDface : orderedFace F e C = orderedFace F f D := by
    simp [C, D]
  have hCD : C = D := hconsistent C hC D hCDface
  have hCCface : orderedFace F e C = orderedFace F f C := by
    exact hCDface.trans (congrArg (orderedFace F f) hCD.symm)
  apply ranks_eq_of_same_coordinate F e f C hCCface v
  rw [show orderedFace F e C = P by simp [C]]
  exact Finset.mem_insert_self _ _

theorem ranks_eq_of_shared_head (F : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) (hup : UpwardClosed H)
    (hconsistent : HeadConsistent F H) (e f : {e // e ∈ F.edges})
    (A : ProperCoordinate r) (hA : A ∈ H) (B : ProperCoordinate r)
    (hface : orderedFace F e A = orderedFace F f B)
    (v : Fin n) (hve : v ∈ e.val) (hvf : v ∈ f.val) :
    vertexRank e.val v = vertexRank f.val v :=
  ranks_eq_of_shared_head_of_pair F H hup e f (hconsistent e f) A hA B hface v hve hvf

/-- Only the two selected families need have the same pattern. Other edges of
the ambient hypergraph may belong to different stages. This is the version
used when a current stage is selected inside a complete layered model. -/
theorem shadows_disjoint_of_common_pattern {L : Type*}
    (F : UHypergraph r (Fin n)) (H : Finset (ProperCoordinate r))
    (hup : UpwardClosed H) (color : ActualFace r n → L) (R : ProperCoordinate r → L)
    (hunique : ∀ A ∈ H, ∀ B, R A = R B → A = B)
    (E G : Finset {e // e ∈ F.edges})
    (hE : ∀ e ∈ E, ∀ A, color (orderedFace F e A) = R A)
    (hG : ∀ e ∈ G, ∀ A, color (orderedFace F e A) = R A)
    (v : Fin n) (i j : ℕ) (hij : i ≠ j)
    (hvE : ∀ e ∈ E, v ∈ e.val ∧ vertexRank e.val v = i)
    (hvG : ∀ e ∈ G, v ∈ e.val ∧ vertexRank e.val v = j) :
    Disjoint (shadow F H E) (shadow F H G) := by
  apply Finset.disjoint_left.mpr
  intro s hsE hsG
  obtain ⟨e, he, A, hA, hAs⟩ := (mem_shadow F H E s).mp hsE
  obtain ⟨f, hf, B, _, hBs⟩ := (mem_shadow F H G s).mp hsG
  have hpair : ∀ C ∈ H, ∀ D : ProperCoordinate r,
      orderedFace F e C = orderedFace F f D → C = D := by
    intro C hC D hCD
    apply hunique C hC D
    rw [← hE e he C, ← hG f hf D, hCD]
  obtain ⟨hve, hei⟩ := hvE e he
  obtain ⟨hvf, hfj⟩ := hvG f hf
  apply hij
  rw [← hei, ← hfj]
  exact ranks_eq_of_shared_head_of_pair F H hup e f hpair A hA B
    (hAs.trans hBs.symm) v hve hvf

/-- The edges containing `v` in one specified position, on the edge-subtype
carrier used by the actual face array. -/
def positionClass (F : UHypergraph r (Fin n)) (v : Fin n) (i : ℕ) :
    Finset {e // e ∈ F.edges} :=
  Finset.univ.filter (fun e => v ∈ e.val ∧ vertexRank e.val v = i)

/-- Distinct position classes have disjoint entire mixed-rank head shadows. -/
theorem positionClass_shadows_disjoint (F : UHypergraph r (Fin n))
    (H : Finset (ProperCoordinate r)) (hup : UpwardClosed H)
    (hconsistent : HeadConsistent F H) (v : Fin n) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (shadow F H (positionClass F v i))
      (shadow F H (positionClass F v j)) := by
  apply Finset.disjoint_left.mpr
  intro s hsi hsj
  obtain ⟨e, he, A, hA, hAs⟩ := (mem_shadow F H _ s).mp hsi
  obtain ⟨f, hf, B, _, hBs⟩ := (mem_shadow F H _ s).mp hsj
  obtain ⟨hve, hei⟩ := (Finset.mem_filter.mp he).2
  obtain ⟨hvf, hfj⟩ := (Finset.mem_filter.mp hf).2
  apply hij
  rw [← hei, ← hfj]
  exact ranks_eq_of_shared_head F H hup hconsistent e f A hA B
    (hAs.trans hBs.symm) v hve hvf

end

end GeneralUniformTuran.HeadShadowGeometry
