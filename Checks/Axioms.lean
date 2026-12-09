module

import all GeneralUniformTuran
import UniformTuran.StrongRegularity.RegularityConstruction
import UniformTuran.Regularity.AddressCounting
import UniformTuran.Regularity.PartiteEmbedding
import UniformTuran.Probability.MomentBounds
import DensityHalesJewett.Main
import ShelahHalesJewett.HalesJewett
import all Lean.Util.CollectAxioms

/-!
# Transitive axiom audit

The audit selects declarations by their source module, including private
declarations. It rejects every transitive axiom except Lean's standard three.
This audit mechanism is adapted from the uploaded Stage 10 project's
`Checks/Axioms.lean`. The exact main theorem has its own proof in
`Characterization.lean` and expanded statement checks in
`Checks/Characterization.lean`; this audit checks its transitive axioms as
well as those of every other declaration in the selected source modules.
-/

open Lean Elab Command

run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots : Array Name := #[`GeneralUniformTuran, `UniformTuran,
    `DensityHalesJewett, `ShelahHalesJewett]
  let env ← getEnv
  let mut selected : Array (Nat × Name) := #[]
  for (name, _) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    for i in [:roots.size] do
      if roots[i]!.isPrefixOf moduleName then
        selected := selected.push (i, name)
  let state := exportedAxiomsExt.getState (asyncMode := .mainOnly) env
  let audited := CollectAxioms.runM (env.setExporting false) do
    selected.mapM fun (i, name) => do
      let axs ← CollectAxioms.collectAndGet state.find? name
      return (i, name, axs)
  let mut counts : Array Nat := Array.replicate roots.size 0
  for (i, name, axs) in audited do
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected.toList}"
    counts := counts.modify i (· + 1)
  for i in [:roots.size] do
    logInfo m!"AXIOM_AUDIT_OK {roots[i]!}: {counts[i]!} declarations"
  if selected.isEmpty then
    throwError "Axiom audit unexpectedly checked no declarations"
  logInfo m!"AXIOM_AUDIT_TOTAL {selected.size}; allowed: propext, Classical.choice, Quot.sound"

#print axioms GeneralUniformTuran.TypedArray.Layering.admits
#print axioms GeneralUniformTuran.TypedArray.layering_iff_acyclic_rowPartition
#print axioms GeneralUniformTuran.TypedPalette.hasPositiveCompletion_iff_uniform_fraction
#print axioms GeneralUniformTuran.SurveyDensityBridge.sTuranDensity_eq_density
#print axioms GeneralUniformTuran.FiniteProbability.diagonal_product_average_test_abs_le_approx
#print axioms GeneralUniformTuran.NoHeads.characterization
#print axioms GeneralUniformTuran.TreePalette.MaskSystem.palette_positive_completion_nodeCount
#print axioms GeneralUniformTuran.MixedRankGeometry.typed_physical_update_frozen
#print axioms GeneralUniformTuran.TreePalette.MaskSystem.admits_bounded_palette_layering
#print axioms GeneralUniformTuran.faceLayered_iff_admits_every_finite_palette
#print axioms GeneralUniformTuran.PaletteCopyTransfer.isFree_of_forbids_all_orders
#print axioms GeneralUniformTuran.MixedRankRealization.exists_uniform_dense_threshold
#print axioms GeneralUniformTuran.MixedRankRealization.paletteRealization
#print axioms GeneralUniformTuran.positive_density_of_not_faceLayered
#print axioms GeneralUniformTuran.faceLayered_of_density_zero
#print axioms GeneralUniformTuran.SelectorDHJ.exists_uniform_line_bound
#print axioms GeneralUniformTuran.ConsecutiveSelector.exists_uniform_colored_ordered_partite_copy_bound
#print axioms GeneralUniformTuran.ConsecutiveSelector.exists_colored_partite_ramsey
#print axioms GeneralUniformTuran.HeadShadowGeometry.shadows_disjoint_of_common_pattern
#print axioms GeneralUniformTuran.HeadShadowGenerator.independent_position_classes_of_fresh_pattern
#print axioms GeneralUniformTuran.ProductExposure.prob_exists_continuation_ge_mul
#print axioms GeneralUniformTuran.LayeredProductModel.current_edge_prob_ge
#print axioms GeneralUniformTuran.LayeredProductModel.prob_prefixSuccess_step_ge
#print axioms GeneralUniformTuran.LayeredHeadIndependence.independent_frozen_indicator_families_of_shadows
#print axioms GeneralUniformTuran.LayeredHeadIndependence.independent_frozen_position_indicator_classes
#print axioms GeneralUniformTuran.HostCompletionRepair.good_completion_probability_of_dense_partition
#print axioms GeneralUniformTuran.HostCompletionRepair.exists_collision_free_adaptive_witness
#print axioms GeneralUniformTuran.DensityRestriction.dense_induced_of_vertex_loss
#print axioms GeneralUniformTuran.InputCylinder.domain_relations
#print axioms GeneralUniformTuran.RegularityCompletion.raw_cylinder_card
#print axioms GeneralUniformTuran.RegularityCompletion.crossing_cylinder_card
#print axioms GeneralUniformTuran.RegularityCompletion.good_completion_probability_from_counted_cylinder
#print axioms GeneralUniformTuran.AuxiliaryProduct.exists_auxiliary_product_bound
#print axioms GeneralUniformTuran.AuxiliaryProduct.exists_faceLayered_product_bound
#print axioms GeneralUniformTuran.AuxiliaryProduct.exists_native_product_selection
#print axioms GeneralUniformTuran.NativeSufficiency.faceLayered_forces
#print axioms GeneralUniformTuran.NativeSufficiency.density_eq_zero_of_faceLayered
#print axioms GeneralUniformTuran.density_zero_iff_faceLayered
#print axioms GeneralUniformTuran.characterization
