module

public import GeneralUniformTuran.Adapters.CompleteLayer
public import GeneralUniformTuran.SurveyDensityBridge
public import GeneralUniformTuran.FaceLayered

/-!
# The exact empty-head case

When every proper face is covered by the test downset, the top proper
complete layer is supported by the tests. The uploaded complete-layer
adapter identifies its density with the existing uniform density. The
proved strong-regularity characterization makes this density zero,
because full-rank position consistency is automatic for a simple
uniform hypergraph. This establishes the empty-head case of the new
characterization using the survey's native density.

No general face-layered embedding theorem is assumed here.
-/

@[expose] public section

namespace GeneralUniformTuran
namespace NoHeads

open UniformTuran UniformTuran.UHypergraph

variable {r : ℕ}

/-- Two uniform edges containing the same full-rank face are equal. -/
theorem positionConsistent_full_rank {V : Type*} [LinearOrder V]
    (F : UHypergraph r V) : PositionConsistent r F := by
  intro e he f hf A hA hAe hAf
  have heq : A = e :=
    Finset.eq_of_subset_of_card_le hAe (by rw [F.uniform e he, hA])
  have hfq : A = f :=
    Finset.eq_of_subset_of_card_le hAf (by rw [F.uniform f hf, hA])
  rw [← heq, ← hfq]

theorem hasPositionConsistentOrdering_full_rank {n : ℕ}
    (F : UHypergraph r (Fin n)) : HasPositionConsistentOrdering r F :=
  ⟨Equiv.refl _, positionConsistent_full_rank _⟩

/-- The full proper layer forces every fixed nonempty-edge hypergraph.
The imported strong-regularity existence theorem discharges the analytic
premise of the complete-level characterization. -/
theorem topProperLayer_density_singleton_zero (hr : 2 ≤ r) {n : ℕ}
    (F : UHypergraph r (Fin n)) (hF : F.edges.Nonempty) :
    density (TestSystem.layer r (r - 1)) ({⟨n, F⟩} : ForbiddenFamily r) = 0 := by
  rw [density_layer_eq_uniformTuranDensity (by omega) (by omega)]
  apply ((main_conclusions_of_strongRegularity (j := r - 1) hr (by omega) le_rfl
    (StrongRegularity.partitionExistence r hr)).1 n F hF).mpr
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
    hasPositionConsistentOrdering_full_rank F

theorem topProperLayer_density_zero (hr : 2 ≤ r)
    (family : ForbiddenFamily r) (hfamily : HasEdges family) (hne : family.Nonempty) :
    density (TestSystem.layer r (r - 1)) family = 0 := by
  obtain ⟨F, hF⟩ := hne
  apply le_antisymm _ (density_nonneg _ family hfamily)
  have hsub : ({F} : ForbiddenFamily r) ⊆ family := Set.singleton_subset_iff.mpr hF
  exact (density_antitone_family _ hsub hfamily).trans_eq
    (topProperLayer_density_singleton_zero hr F.2 (hfamily F hF))

/-- Covering every proper face covers in particular every `(r-1)`-face.
This remains true even if a full-edge test is present. -/
theorem topProperLayer_supported (hr : 2 ≤ r) (S : TestFamily r)
    (hheads : headCoordinates S = ∅) :
    TestSystem.SupportedBy (TestSystem.layer r (r - 1)) S := by
  intro I hI
  have hcard : I.card = r - 1 := TestSystem.mem_layer.mp hI
  have hnonempty : I.Nonempty := Finset.card_pos.mp (by omega)
  have hproper : IsProperFace I :=
    (isProperFace_iff_nonempty_card_lt I).mpr ⟨hnonempty, by omega⟩
  rcases (headCoordinates_eq_empty_iff S).mp hheads I hproper with hzero | hcover
  · exact False.elim (hnonempty.ne_empty hzero)
  · exact hcover

/-- Empty heads give zero native density for every nonempty forbidden
family whose members have edges. -/
theorem density_zero (hr : 2 ≤ r) (S : TestFamily r)
    (hheads : headCoordinates S = ∅) (family : ForbiddenFamily r)
    (hfamily : HasEdges family) (hne : family.Nonempty) : density S family = 0 := by
  apply le_antisymm _ (density_nonneg S family hfamily)
  exact (density_le_of_support (topProperLayer_supported hr S hheads) family hfamily).trans_eq
    (topProperLayer_density_zero hr family hfamily hne)

theorem single_density_zero (hr : 2 ≤ r) (S : TestFamily r)
    (hheads : headCoordinates S = ∅) {n : ℕ}
    (F : UHypergraph r (Fin n)) (hF : F.edges.Nonempty) :
    density S ({⟨n, F⟩} : ForbiddenFamily r) = 0 := by
  have hfamily : HasEdges ({⟨n, F⟩} : ForbiddenFamily r) := by
    simpa [HasEdges] using hF
  exact density_zero hr S hheads _ hfamily (Set.singleton_nonempty _)

/-- The main characterization is proved in the empty-head subcase.
Both sides are proved directly; neither implication is used as a premise. -/
theorem characterization (hr : 2 ≤ r) (S : TestFamily r)
    (hheads : headCoordinates S = ∅) {n : ℕ}
    (F : UHypergraph r (Fin n)) (hF : F.edges.Nonempty) :
    density S ({⟨n, F⟩} : ForbiddenFamily r) = 0 ↔ FaceLayered S F := by
  have hfl : FaceLayered S F := by
    apply faceLayered_of_no_heads S F
    intro A
    exact (headCoordinates_eq_empty_iff S).mp hheads A.val A.property
  exact ⟨fun _ => hfl, fun _ => single_density_zero hr S hheads F hF⟩

end NoHeads
end GeneralUniformTuran
