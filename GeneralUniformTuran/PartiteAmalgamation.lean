/-
Copyright (c) 2026 Heng Li and Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heng Li, Xizhi Liu
-/
module

public import GeneralUniformTuran.ColoredStructures
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Free amalgamation over a collection of consecutive parts

The selected parts form a common core. For every embedding of that core into
an enlarged core, attach one copy of all remaining vertices. Vertices outside
the core are private to their attached copy. The order first compares parts,
then uses the enlarged core order or the order inside a private copy.
-/

@[expose] public section

namespace GeneralUniformTuran.PartiteAmalgamation

open Finset
open scoped Classical

noncomputable section

universe u v w z

variable {P : Type u} {V : Type v} {W : Type w} {T : Type z}

/-- The old vertices in the selected parts. -/
abbrev Core (part : V → P) (I : Set P) := {v : V // part v ∈ I}

/-- The old vertices outside the selected parts. -/
abbrev Outside (part : V → P) (I : Set P) := {v : V // part v ∉ I}

/-- A shared enlarged core and one private complement for each attaching map. -/
structure Host (part : V → P) (I : Set P) (corePart : W → P) (T : Type z) where
  val : W ⊕ (T × Outside part I)

namespace Host

variable {part : V → P} {I : Set P} {corePart : W → P}

@[ext] theorem ext {x y : Host part I corePart T} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- The underlying disjoint union, before the order is installed. -/
def equivSum : Host part I corePart T ≃ W ⊕ (T × Outside part I) where
  toFun := Host.val
  invFun := Host.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype V] [Fintype W] [Fintype T] : Fintype (Host part I corePart T) :=
  Fintype.ofEquiv (W ⊕ (T × Outside part I)) equivSum.symm

/-- The part of a host vertex. -/
def projection (x : Host part I corePart T) : P :=
  match x.val with
  | Sum.inl w => corePart w
  | Sum.inr (_, v) => part v

/-- The secondary order keeps every private copy in its original order. -/
def secondary (x : Host part I corePart T) : W ⊕ₗ (T ×ₗ Outside part I) :=
  match x.val with
  | Sum.inl w => toLex (Sum.inl w)
  | Sum.inr (t, v) => toLex (Sum.inr (toLex (t, v)))

theorem secondary_injective : Function.Injective
    (secondary (part := part) (I := I) (corePart := corePart) (T := T)) := by
  rintro ⟨x⟩ ⟨y⟩ h
  cases x <;> cases y <;> simp only [secondary, toLex_inj] at h
  · exact congrArg Host.mk h
  · cases h
  · cases h
  · exact congrArg Host.mk h

/-- The first coordinate makes all parts consecutive. -/
def key (x : Host part I corePart T) : P ×ₗ (W ⊕ₗ (T ×ₗ Outside part I)) :=
  toLex (x.projection, x.secondary)

theorem key_injective : Function.Injective
    (key (part := part) (I := I) (corePart := corePart) (T := T)) := by
  intro x y h
  exact secondary_injective (congrArg Prod.snd h)

instance [LinearOrder P] [LinearOrder V] [LinearOrder W] [LinearOrder T] :
    LinearOrder (Host part I corePart T) := LinearOrder.lift' key key_injective

/-- The host has consecutive parts independently of the attaching maps. -/
theorem part_monotone [LinearOrder P] [LinearOrder V] [LinearOrder W] [LinearOrder T] :
    Monotone (Host.projection (part := part) (I := I) (corePart := corePart) (T := T)) := by
  intro x y h
  exact Prod.Lex.monotone_fst (key x) (key y) h

end Host

variable (part : V → P) (I : Set P) (corePart : W → P)

/-- Inclusion of the common enlarged core. -/
def coreEmbedding : W ↪ Host part I corePart T where
  toFun w := ⟨Sum.inl w⟩
  inj' := by intro x y h; exact Sum.inl.inj (congrArg Host.val h)

@[simp] theorem coreEmbedding_part (w : W) :
    (coreEmbedding (T := T) part I corePart w).projection = corePart w := rfl

/-- Attach a source copy along the given embedding of its selected parts. -/
def attach (f : T → Core part I ↪ W) (t : T) : V ↪ Host part I corePart T where
  toFun v := if h : part v ∈ I then ⟨Sum.inl (f t ⟨v, h⟩)⟩
    else ⟨Sum.inr (t, ⟨v, h⟩)⟩
  inj' := by
    intro v v' h
    have h' := congrArg Host.val h
    by_cases hv : part v ∈ I <;> by_cases hv' : part v' ∈ I
    · simp only [dite_eq_left hv, dite_eq_left hv'] at h'
      exact congrArg Subtype.val ((f t).injective (Sum.inl.inj h'))
    · simp [hv, hv'] at h'
    · simp [hv, hv'] at h'
    · simp only [dite_eq_right hv, dite_eq_right hv'] at h'
      exact congrArg (fun x : T × Outside part I => x.2.val) (Sum.inr.inj h')

@[simp] theorem attach_core (f : T → Core part I ↪ W) (t : T) (v : Core part I) :
    attach part I corePart f t v = coreEmbedding (T := T) part I corePart (f t v) := by
  simp [attach, coreEmbedding, v.property]

@[simp] theorem attach_outside (f : T → Core part I ↪ W) (t : T)
    (v : Outside part I) :
    (attach part I corePart f t v).val = Sum.inr (t, v) := by
  simp [attach, v.property]

theorem attach_part (f : T → Core part I ↪ W)
    (hf : ∀ t v, corePart (f t v) = part v) (t : T) (v : V) :
    (attach part I corePart f t v).projection = part v := by
  by_cases hv : part v ∈ I
  · simpa [attach, Host.projection, hv] using hf t ⟨v, hv⟩
  · simp [attach, Host.projection, hv]

/-- The enlarged core keeps its order in the host. -/
def coreOrderEmbedding [LinearOrder P] [LinearOrder V] [LinearOrder W] [LinearOrder T]
    (hp : Monotone corePart) : W ↪o Host part I corePart T :=
  OrderEmbedding.ofStrictMono (coreEmbedding (T := T) part I corePart) (by
    intro x y hxy
    change Host.key (coreEmbedding (T := T) part I corePart x) <
      Host.key (coreEmbedding (T := T) part I corePart y)
    apply Prod.Lex.toLex_lt_toLex'.mpr
    exact ⟨hp hxy.le, fun _ => Sum.Lex.inl hxy⟩)

/-- Each attached source copy keeps its order and its parts. -/
def attachOrderEmbedding [LinearOrder P] [LinearOrder V] [LinearOrder W] [LinearOrder T]
    (hp : Monotone part) (f : T → Core part I ↪o W)
    (hf : ∀ t v, corePart (f t v) = part v) (t : T) : V ↪o Host part I corePart T :=
  OrderEmbedding.ofStrictMono (attach part I corePart (fun t => (f t).toEmbedding) t) (by
    intro x y hxy
    change Host.key (attach part I corePart (fun t => (f t).toEmbedding) t x) <
      Host.key (attach part I corePart (fun t => (f t).toEmbedding) t y)
    apply Prod.Lex.toLex_lt_toLex'.mpr
    constructor
    · simpa only [Host.key, attach_part part I corePart (fun t => (f t).toEmbedding) hf]
        using hp hxy.le
    · intro hparts
      have hpartxy : part x = part y := by
        simpa only [Host.key, attach_part part I corePart (fun t => (f t).toEmbedding) hf]
          using hparts
      by_cases hx : part x ∈ I
      · have hy : part y ∈ I := hpartxy ▸ hx
        simpa [attach, Host.secondary, hx, hy] using
          ((f t).strictMono (show (⟨x, hx⟩ : Core part I) < ⟨y, hy⟩ from hxy))
      · have hy : part y ∉ I := hpartxy ▸ hx
        simpa [attach, Host.secondary, hx, hy, Prod.Lex.lt_iff] using hxy)


/-- The source inclusion of the selected parts. -/
def coreInclusion : Core part I ↪ V := Function.Embedding.subtype _

@[simp] theorem map_attach_core (f : T → Core part I ↪ W) (t : T)
    (s : Finset (Core part I)) :
    (s.map (coreInclusion part I)).map (attach part I corePart f t) =
      (s.map (f t)).map (coreEmbedding (T := T) part I corePart) := by
  rw [Finset.map_map, Finset.map_map]
  congr 1
  ext v
  exact congrArg Host.val (attach_core part I corePart f t v)

/-- A source face whose attached image is in the enlarged core was already
entirely in the old core. -/
theorem subset_core_of_map_attach_eq_core (f : T → Core part I ↪ W) (t : T)
    (s : Finset V) (u : Finset W)
    (h : s.map (attach part I corePart f t) = u.map (coreEmbedding (T := T) part I corePart)) :
    ∀ v ∈ s, part v ∈ I := by
  intro v hv
  by_contra hvI
  have hm : attach part I corePart f t v ∈ u.map (coreEmbedding (T := T) part I corePart) :=
    h ▸ Finset.mem_map_of_mem _ hv
  obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hm
  have he := congrArg Host.val hw
  simp [coreEmbedding, attach, hvI] at he

/-- Distinct attached copies meet only in the enlarged core. -/
theorem subset_core_of_map_attach_eq_attach (f : T → Core part I ↪ W)
    {t t' : T} (ht : t ≠ t') (s u : Finset V)
    (h : s.map (attach part I corePart f t) = u.map (attach part I corePart f t')) :
    ∀ v ∈ s, part v ∈ I := by
  intro v hv
  by_contra hvI
  have hm : attach part I corePart f t v ∈ u.map (attach part I corePart f t') :=
    h ▸ Finset.mem_map_of_mem _ hv
  obtain ⟨v', _, hv'⟩ := Finset.mem_map.mp hm
  have he := congrArg Host.val hv'
  by_cases hv'I : part v' ∈ I
  · simp [attach, hvI, hv'I] at he
  · simp [attach, hvI, hv'I] at he
    exact ht he.1.symm

/-- A finite face contained in the selected parts has its actual subtype lift. -/
theorem exists_core_face (s : Finset V) (hs : ∀ v ∈ s, part v ∈ I) :
    ∃ u : Finset (Core part I), u.map (coreInclusion part I) = s := by
  let e : {v // v ∈ s} ↪ Core part I :=
    ⟨fun v => ⟨v, hs v v.property⟩,
      fun a b h => Subtype.ext
        (show a.val = b.val from congrArg (fun v : Core part I => v.val) h)⟩
  refine ⟨s.attach.map e, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨v', hv', he⟩ := Finset.mem_map.mp hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv'
    have heval : x.val = v := he
    exact heval ▸ x.property
  · intro hv
    refine Finset.mem_map.mpr ⟨⟨v, hs v hv⟩, ?_, rfl⟩
    exact Finset.mem_map.mpr ⟨⟨v, hv⟩, by simp, rfl⟩

variable {Colors : ℕ → Type*} {Q : ℕ}
variable (C : FaceColoring Colors V) (D : FaceColoring Colors W)
variable (f : T → Core part I ↪ W)
variable (hf : ∀ t, Preserves Q (pullbackColoring C (coreInclusion part I)) D (f t))

include hf in
/-- The two prescribed colors agree when an attached face also lies in the core. -/
theorem color_eq_of_map_attach_eq_core (t : T) (q : ℕ) (hq : 0 < q) (hQ : q ≤ Q)
    (s : Finset V) (hs : s.card = q) (u : Finset W)
    (h : s.map (attach part I corePart f t) = u.map (coreEmbedding (T := T) part I corePart)) :
    C q s = D q u := by
  obtain ⟨s₀, rfl⟩ := exists_core_face part I s
    (subset_core_of_map_attach_eq_core part I corePart f t s u h)
  rw [map_attach_core] at h
  have hu : s₀.map (f t) = u := Finset.map_injective _ h
  simpa only [pullbackColoring, hu] using
    (hf t q hq hQ s₀ (by simpa using hs)).symm

include hf in
/-- All prescribed source colors agree on intersections of attached copies. -/
theorem color_eq_of_map_attach_eq_attach (t t' : T) (q : ℕ) (hq : 0 < q) (hQ : q ≤ Q)
    (s : Finset V) (hs : s.card = q) (u : Finset V) (hu : u.card = q)
    (h : s.map (attach part I corePart f t) = u.map (attach part I corePart f t')) :
    C q s = C q u := by
  by_cases htt : t = t'
  · subst t'
    exact congrArg (C q) (Finset.map_injective _ h)
  · obtain ⟨s₀, hs₀⟩ := exists_core_face part I s
      (subset_core_of_map_attach_eq_attach part I corePart f htt s u h)
    have hcore : s.map (attach part I corePart f t) =
        (s₀.map (f t)).map (coreEmbedding (T := T) part I corePart) := by
      rw [← hs₀, map_attach_core]
    exact (color_eq_of_map_attach_eq_core part I corePart C D f hf t q hq hQ
      s hs (s₀.map (f t)) hcore).trans
      (color_eq_of_map_attach_eq_core part I corePart C D f hf t' q hq hQ
        u hu (s₀.map (f t)) (h.symm.trans hcore)).symm

/-- Color the common core first, then each attached copy, and assign a fixed
color to faces meeting several private copies. The compatibility theorems show
that all source copies retain their colors. -/
def coloring (fallback : ∀ q, Colors q) : FaceColoring Colors (Host part I corePart T) :=
  fun q s =>
    if h : ∃ u : Finset W, u.map (coreEmbedding (T := T) part I corePart) = s then
      D q h.choose
    else if h' : ∃ t : T, ∃ u : Finset V, u.map (attach part I corePart f t) = s then
      C q h'.choose_spec.choose
    else fallback q

/-- The common core embeds with all its face colors unchanged. -/
theorem preserves_core (fallback : ∀ q, Colors q) :
    Preserves Q D (coloring part I corePart C D f fallback)
      (coreEmbedding (T := T) part I corePart) := by
  intro q _ _ s _
  have h : ∃ u : Finset W,
      u.map (coreEmbedding (T := T) part I corePart) = s.map (coreEmbedding (T := T) part I corePart) := ⟨s, rfl⟩
  rw [coloring, dite_eq_left h]
  exact congrArg (D q) (Finset.map_injective _ h.choose_spec)

include hf in
/-- Every attached source copy embeds with all relevant face colors unchanged. -/
theorem preserves_attach (fallback : ∀ q, Colors q) (t : T) :
    Preserves Q C (coloring part I corePart C D f fallback)
      (attach part I corePart f t) := by
  intro q hq hQ s hs
  unfold coloring
  split_ifs with hcore
  · exact (color_eq_of_map_attach_eq_core part I corePart C D f hf t q hq hQ
      s hs hcore.choose hcore.choose_spec.symm).symm
  · rename_i hcopy
    have hmap := hcopy.choose_spec.choose_spec
    have hcard : hcopy.choose_spec.choose.card = q := by
      have := congrArg Finset.card hmap
      simpa only [Finset.card_map, hs] using this
    exact color_eq_of_map_attach_eq_attach part I corePart C D f hf
      hcopy.choose t q hq hQ hcopy.choose_spec.choose hcard s hs hmap
  · rename_i hcopy
    exact (hcopy ⟨t, s, rfl⟩).elim

/-- The common core as an actual increasing color-preserving embedding. -/
def coreColoredEmbedding [LinearOrder P] [LinearOrder V] [LinearOrder W] [LinearOrder T]
    (hp : Monotone corePart) (fallback : ∀ q, Colors q) :
    ColoredEmbedding Q D (coloring part I corePart C D f fallback) where
  toOrderEmbedding := coreOrderEmbedding part I corePart hp
  map_color := preserves_core part I corePart C D f fallback

/-- The entire source extends along every prescribed core embedding. -/
def attachColoredEmbedding [LinearOrder P] [LinearOrder V] [LinearOrder W] [LinearOrder T]
    (hp : Monotone part) (g : T → Core part I ↪o W)
    (hg : ∀ t v, corePart (g t v) = part v)
    (hgcolor : ∀ t, Preserves Q (pullbackColoring C (coreInclusion part I)) D
      (g t).toEmbedding)
    (fallback : ∀ q, Colors q) (t : T) :
    ColoredEmbedding Q C
      (coloring part I corePart C D (fun t => (g t).toEmbedding) fallback) where
  toOrderEmbedding := attachOrderEmbedding part I corePart hp g hg t
  map_color := preserves_attach part I corePart C D (fun t => (g t).toEmbedding)
    hgcolor fallback t

end

end GeneralUniformTuran.PartiteAmalgamation
