# Reuse of the uploaded Stage 10 development

This project identifies its finite-host density with the native density in
the user's uploaded general-uniform-Turán survey development. The adapter
proves equality of the two suprema; it does not assume that equality.

## Subsequent realization checkpoint

The four-file density adapter described below was the initial reuse stage.
The later mixed-rank realization proof has now added 17 unchanged survey
source files. The current copied subset therefore contains **21 files and
4,997 lines**, with the complete source/copy hashes recorded in
`survey-copied-source-manifest.json`. These sources have been rebuilt under
Lean 4.36.0. The uploaded 984-file project has still not been rebuilt as a
whole in this development.

`MixedRankRealization.paletteRealization` now proves the actual random-host
realization statement. Together with the finite obstruction and ordinary
copy transfer, `faceLayered_of_density_zero` proves the general necessary
direction using the survey's native density. Its final statement has no
`hreal` assumption. The converse, from face-layeredness to zero density,
remains unfinished. See the current [README](../README.md) for the latest
overall status and verification record.

The remainder of this document preserves the original density-adapter and
empty-head checkpoint. Its four-file count describes that smaller import
closure, not the current total copied subset.

## Initial source and exact copies

The user supplied `general-uniform-turan-lean-stage10-verified(1).zip`
(4,398,782 bytes). Its SHA-256 is:

```
6bb05fa39b5d2cd195a022f5d90675104d18a0806ef16b3e5319834e543e3bff
```

At the initial adapter checkpoint, exactly four source files were copied from the extracted archive.
All four copies are byte-for-byte identical to the originals, including their
authorship notices. None of the copied files needed a Lean migration patch.

| Original path and copied path | Bytes | Original SHA-256 | Copied SHA-256 |
| --- | ---: | --- | --- |
| `GeneralUniformTuran/Foundations/TestSystem.lean` | 8,671 | `17a71ba307bdf6d39ca30c2628ca14a8d3a97b388a507e6594393881001c7edc` | `17a71ba307bdf6d39ca30c2628ca14a8d3a97b388a507e6594393881001c7edc` |
| `GeneralUniformTuran/Foundations/Density.lean` | 9,692 | `6beba44818d9257b1f6acabdf67d7237156326401a721379614cf11fb86b5b78` | `6beba44818d9257b1f6acabdf67d7237156326401a721379614cf11fb86b5b78` |
| `GeneralUniformTuran/Adapters/OrderedCounting.lean` | 5,805 | `3e16ceb7ad8bfd0b2831639af3ed082f9d016d94783df4a005f0170cbc38de9b` | `3e16ceb7ad8bfd0b2831639af3ed082f9d016d94783df4a005f0170cbc38de9b` |
| `GeneralUniformTuran/Adapters/CompleteLayer.lean` | 6,546 | `63e2735167838f85a87058b799dc90916a3e85e0fefcd5d4efee6e501daeed0d` | `63e2735167838f85a87058b799dc90916a3e85e0fefcd5d4efee6e501daeed0d` |

The archive's toolchain declaration is `leanprover/lean4:v4.35.0-rc2`.
These four files have been rebuilt here under `leanprover/lean4:v4.36.0`.
This verification concerns the copied subset and the new adapter; it is
not a rebuild of the full Stage 10 archive.

## Minimal dependency closure

The copied `Foundations.Density` module imports only
`GeneralUniformTuran.Foundations.TestSystem`. That file imports only
`UniformTuran.CoordinateDensity`, which is already available from the
existing `uniformTuran` dependency. Its direct imports are
`UniformTuran.UniformDensity`, `UniformTuran.Probability.SpreadableLaw`,
and `Mathlib.Data.Fintype.EquivFin`.

Both projects pin `uniformTuran` at commit
`8d5cee317e7b805956f8c64131c1c38ebb0ad344`. No additional survey package,
`singleTuranClosure`, `singletonTransfer`, or `intervalsTuran` dependency
was added. The rest of the uploaded development is not in this import
closure. The pre-existing compatibility patches to the old `uniformTuran`
dependency are documented separately in `DEPENDENCY_STATUS.md`; this
adapter introduced no dependency patches.

The new `GeneralUniformTuran.SurveyDensityBridge` module imports the copied
`Foundations.Density` module and this project's `DensityInvariance` module.
The latter supplies the new downset and coordinate-permutation invariance
proofs and imports this project's density definition.

The empty-head subcase additionally imports `Adapters.CompleteLayer`, whose
only survey imports are `Foundations.Density` and `Adapters.OrderedCounting`.
Its external imports are the existing `UniformTuran.CoordinateConversionOne`
and `UniformTuran.Main`; `OrderedCounting` imports the existing
`UniformTuran.TupleKernel` and `UniformTuran.CoordinateDensity`. Thus this
subcase adds exactly two source files to the density bridge's survey
closure. It does not import `Foundations.StrongRemovalLayerZero`, the
survey's finite-approximation development, or any new external package.

## Exact mathematical overlap

| Present development | Uploaded survey | Relationship |
| --- | --- | --- |
| `TestFamily r` | `TestSystem r` | Both abbreviate `Finset (Finset (Fin r))`. |
| `maximalTests S` | `TestSystem.maximalFaces S` | Definitionally equal. |
| `orderedTupleImage x` | `UniformTuran.tupleImage x` | Definitionally equal. |
| `TestRelations r V` | `TestSystem.Relations S V` | The first assigns relations to every coordinate set; the second only to members of `S`. |
| `testTupleSet S G` | `TestSystem.domain S Q` | Equal after restriction or extension of the relation system. |
| `testEdgeTupleSet S H G` | `TestSystem.edgeDomain H S Q` | Equal under the same restriction or extension. |
| `SDense S d eta H` | `Dense S d eta H` | Equivalent for all real `d` and `eta`, every test family, and every finite host. |
| `SAdmissible S family d` | `Admissible S family d` | Equivalent, using the same forbidden families and actual finite hosts. |
| `sTuranDensity S family` | `density S family` | Equal as suprema of identical admissible sets. |

All host and forbidden-family types are the same `UniformTuran` types;
no conversion of hypergraphs or change of normalization is involved.
Both definitions count injective ordered tuples and use the error term
`eta * |V| ^ r`. The bridge also covers the empty test family, empty
coordinate tests, and tests containing all positions. It needs no
properness or nonnegative-error assumption.

The coordinate downset and head definitions in `TestSystem.lean` belong
to the current face-layered development. They are not claimed to be
definitions copied from the survey. Their density invariance results are
transferred to the survey's native `density` through the proved bridge.

## Adapter theorems

The new theorems are in `GeneralUniformTuran.SurveyDensityBridge`:

- `sDense_iff_dense`: equality of finite-host density conditions.
- `sAdmissible_iff_admissible`: equality of the admissible densities.
- `sTuranDensity_eq_density`: equality of the two suprema.
- `singleSTuranDensity_eq_density`: the corresponding singleton-family equality.
- `density_singleton_eq_zero_iff_forces`: native singleton density is zero
  exactly when every positive density forces the forbidden hypergraph,
  with the survey's `Dense` predicate in the quantified statement.
- `density_eq_of_downset_eq` and `density_permute`: the new invariance
  results stated for the survey's native density.

The forcing bridge requires that the forbidden hypergraph have an edge,
as in the original statement. It is a bridge between definitions and
quantifiers, not a proof of the face-layered characterization.

## Proved empty-head subcase

`GeneralUniformTuran.NoHeads` proves the characterization when
`headCoordinates S = ∅`. The proof is independent of the unresolved
general face-layered embedding argument:

1. At full face rank, a common face of two uniform edges equals both
   edges. Hence every hypergraph is position consistent at that rank.
2. `UniformTuran.main_conclusions_of_strongRegularity`, supplied with the
   proved `UniformTuran.StrongRegularity.partitionExistence`, gives zero
   uniform density at the top proper layer.
3. The copied `density_layer_eq_uniformTuranDensity` theorem identifies
   this parameter with the survey's native complete-layer density.
4. Empty heads imply that every `(r-1)`-face is covered by some test in
   `S`. Native density monotonicity transfers zero density to `S`.
5. The independently proved `faceLayered_of_no_heads` supplies the
   structural side. `NoHeads.characterization` combines the two results.

This proof requires `2 ≤ r` and a forbidden hypergraph with an edge. The
density-zero result also holds for every nonempty forbidden family all of
whose members have edges. No properness assumption on `S` is necessary
for this subcase, so it also covers a family containing the full-edge
test. It does not claim the characterization for nonempty head sets.

## Verification

The command

```bash
scripts/lake.sh build GeneralUniformTuran.SurveyDensityBridge
scripts/lake.sh build GeneralUniformTuran.NoHeads
```

successfully rebuilt the copied modules and the new proofs with Lean 4.36.0.
The six audited central adapter declarations depend only on Lean's usual
`propext`, `Classical.choice`, and `Quot.sound` axioms. No placeholder proof
or additional axiom was introduced.

The same axiom audit passed for `NoHeads.topProperLayer_density_singleton_zero`,
`NoHeads.density_zero`, and `NoHeads.characterization`, including their full
strong-regularity dependency closure. `Checks/Statements.lean` independently
checks expanded density and greedy statements, finite label images,
coordinate-permutation conventions, equal-pattern grouping, edgeless
layerings, and the exact no-head zero-density subcase.
