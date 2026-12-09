module

public import GeneralUniformTuran.Palette
public import Mathlib.Data.Fintype.EquivFin

/-!
# The universal palette when there are no input coordinates

This proves the zero-tail case of the universal-palette theorem. The palette
has one allowed tuple. A color carries its type and a coordinate tag; tag zero
is also available, so unused variable types have a color. Every admission
therefore gives one injective complete pattern, which is a layering.

The color alphabets are finite when the type set is finite. The additional zero
tag makes the construction valid even when the coordinate set is empty.
-/

@[expose] public section

namespace GeneralUniformTuran

universe uC uV uE uT

variable {C : Type uC} {V : Type uV} {E : Type uE} {Θ : Type uT}
variable [Fintype C] (coordType : C → Θ)

noncomputable def coordinateTag (i : C) : Fin (Fintype.card C + 1) :=
  (Fintype.equivFin C i).succ

theorem coordinateTag_injective : Function.Injective (@coordinateTag C _) := by
  intro i j hij
  apply (Fintype.equivFin C).injective
  exact Fin.succ_injective _ hij

/-- A finite color alphabet for each type, including a default unused tag. -/
abbrev EmptyInputColor (C : Type uC) [Fintype C] (Θ : Type uT) :=
  Θ × Fin (Fintype.card C + 1)

noncomputable def emptyInputPattern : C → EmptyInputColor C Θ :=
  fun i => (coordType i, coordinateTag i)

/-- A single correctly typed, coordinate-distinguishing allowed tuple. -/
noncomputable def emptyInputPalette :
    TypedPalette coordType (Prod.fst : EmptyInputColor C Θ → Θ) where
  allowed := {emptyInputPattern coordType}
  wellTyped := by
    intro p hp
    have hp' : p = emptyInputPattern coordType := hp
    subst p
    intro i
    rfl

theorem emptyInputPalette_colors_surjective :
    Function.Surjective (Prod.fst : EmptyInputColor C Θ → Θ) := by
  intro θ
  exact ⟨(θ, 0), rfl⟩

theorem emptyInputPalette_positive :
    (emptyInputPalette coordType).HasPositiveCompletion {∅} := by
  intro I hI a ha
  have hI' : I = ∅ := hI
  subst I
  exact ⟨emptyInputPattern coordType, rfl, by simp⟩

namespace TypedArray

variable {coordType} {varType : V → Θ}

/-- An admission of the singleton palette supplies the layering witness. -/
theorem nonempty_layering_of_admits_emptyInputPalette
    (A : TypedArray (E := E) coordType varType)
    (h : A.Admits (emptyInputPalette coordType)) :
    Nonempty (A.Layering (Prod.fst : Θ × ℕ → Θ) {∅}) := by
  classical
  obtain ⟨χ, hχ, hrows⟩ := h
  let lab : A.Labeling (Prod.fst : Θ × ℕ → Θ) :=
    { label := fun v => ((χ v).1, (χ v).2.val)
      wellTyped := hχ }
  let p : C → Θ × ℕ := fun i => (coordType i, (coordinateTag i).val)
  have hpattern (e : E) : lab.pattern e = p := by
    have he : (fun i => χ (A.row e i)) = emptyInputPattern coordType := hrows e
    funext i
    have hei := congrFun he i
    exact congrArg (fun c : EmptyInputColor C Θ => (c.1, c.2.val)) hei
  have hinjective : Function.Injective p := by
    intro i j hij
    apply coordinateTag_injective
    apply Fin.ext
    exact congrArg Prod.snd hij
  by_cases hE : Nonempty E
  · let s : PatternStage C (Θ × ℕ) := ⟨p, ∅⟩
    refine ⟨{
      labeling := lab
      stages := [s]
      distinct := by simp
      covers := ?_
      occurs := ?_
      fresh := ?_
    }⟩
    · intro e
      exact ⟨s, by simp, (hpattern e).symm⟩
    · intro t ht
      have ht' : t = s := List.mem_singleton.mp ht
      subst t
      exact ⟨Classical.choice hE, hpattern _⟩
    · refine ⟨rfl, ?_, ?_, trivial⟩
      · intro i
        rfl
      · refine ⟨?_, ?_, ?_⟩
        · intro i _ j _ hij
          exact hinjective hij
        · intro i hi j hj
          simp [s] at hj
        · intro i _
          exact Set.notMem_empty (s.pattern i)
  · refine ⟨{
      labeling := lab
      stages := []
      distinct := by simp
      covers := ?_
      occurs := ?_
      fresh := trivial
    }⟩
    · intro e
      exact False.elim (hE ⟨e⟩)
    · intro s hs
      exact False.elim (List.not_mem_nil hs)

/-- The empty-input universal-palette equivalence, with an explicit palette. -/
theorem layering_emptyInput_iff_admits
    (A : TypedArray (E := E) coordType varType) :
    Nonempty (A.Layering (Prod.fst : Θ × ℕ → Θ) {∅}) ↔
      A.Admits (emptyInputPalette coordType) := by
  constructor
  · rintro ⟨w⟩
    exact w.admits _ (emptyInputPalette_positive coordType)
      (emptyInputPalette_colors_surjective (C := C))
  · exact A.nonempty_layering_of_admits_emptyInputPalette

end TypedArray

end GeneralUniformTuran
