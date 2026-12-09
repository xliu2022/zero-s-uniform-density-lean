# Dependency verification

Dependency import audit first verified locally on 2026-12-08. This report concerns the imported results and their compatibility with Lean 4.36.0. The general test-system main theorem is now proved; its final source verification and statement audit are recorded in `CHARACTERIZATION_20261209_ZH.md` and `../verification/verification.json`.

## Pinned sources

| Component | Revision |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| UniformTuran | `8d5cee317e7b805956f8c64131c1c38ebb0ad344` |
| DensityHalesJewett | `3c6da9d0aadb653d44410ead321f86ca1e2b5b57` |
| ShelahHalesJewett | `ff6a03d77a4933514d47e7dac3f5a631493508e3` |

`lake-manifest.json` also records the exact Mathlib dependency revisions. The root Mathlib pin overrides both imported projects' transitive Mathlib versions.

## Compatibility changes

The patch `patches/uniformTuran-lean4.36.patch` makes exactly two changes to the pinned UniformTuran sources:

1. In `Probability/FiniteProducts.lean`, remove an `rfl` after a `simp only` that now closes the goal itself.
2. In `Regularity/AddressCounting.lean`, rename the strong-induction alternative from `h` to `ind`, matching the current recursor.

Neither change alters a theorem statement, a hypothesis, or a definition. No axiom or `sorry` is introduced. The patch was applied to pristine copies of the two files from the pinned commit; the results matched the compiled dependency files byte for byte. Reapplying the patch script to the patched checkout succeeds without changing it.

`scripts/lake.sh update` runs `scripts/apply-dependency-patches.sh` after Lake finishes successfully. If native `lake update` is used directly, run the patch script afterwards. The script checks the pinned source revision and fails if the patch cannot be applied cleanly.

## Reproduction

Use Lean 4.36.0 through `elan`, or set `GENERAL_UNIFORM_LEAN_BIN` to the directory containing that version's `lean` and `lake` executables.

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 scripts/lake.sh update
mapfile -t mathlib_imports < scripts/mathlib-imports.txt
scripts/lake.sh exe cache get "${mathlib_imports[@]}"
scripts/verify-dependencies.sh
```

The import list restricts the Mathlib cache request to the source dependencies needed by this project and the imported proof modules. Cache files can be stored elsewhere by setting `MATHLIB_CACHE_DIR`.

## Results

The following build completed successfully, including recompilation of the relevant UniformTuran, DensityHalesJewett, and ShelahHalesJewett source closures:

```bash
LEAN_NUM_THREADS=2 scripts/lake.sh build \
  UniformTuran.StrongRegularity.RegularityConstruction \
  UniformTuran.Regularity.PartiteEmbedding \
  UniformTuran.Regularity.AddressCounting \
  UniformTuran.Probability.MomentBounds \
  DensityHalesJewett.Main
```

Lake reported `Build completed successfully (6935 jobs).` Many Mathlib jobs were satisfied by the official cache. `UniformTuran.Basic`, `UniformTuran.Probability.FiniteLaw`, and `UniformTuran.UniformDensity` also compiled during this setup.

`Checks/UpstreamDependencies.lean` then compiled successfully. Its axiom checks cover:

- `UniformTuran.StrongRegularity.partitionExistence`;
- `UniformTuran.Regularity.LabelSystem.addressClass_nonempty_of_lowRegular`;
- `UniformTuran.Regularity.regular_complex_host_embedding`;
- `UniformTuran.Probability.FinLaw.diagonal_product_average_sq_sub_le`;
- `Combinatorics.Line.exists_of_density`.

Each reports only `propext`, `Classical.choice`, and `Quot.sound`, the usual logical axioms of classical Lean mathematics. The audit output contains no `sorryAx` and no extra mathematical axiom. The full printed theorem signatures and axiom reports are in `docs/dependency-audit.txt`.

## Scope of reuse

The imported library supplies checked strong regularity, address counting, a host embedding theorem, and finite probability estimates. The second import supplies the quantitative density Hales–Jewett theorem. Their assembly for arbitrary test systems is now proved in `AuxiliaryProductEmbedding`, `NativeProductSelection`, and `NativeSufficiency`; `Characterization` combines the completed sufficient direction with the actual palette-realization argument.

The existing UniformTuran density notion is the complete-level version. It is not a definition of arbitrary test-system density. The new project therefore introduces its own density and face-array interfaces. Likewise, the Graham–Rothschild material in DensityHalesJewett proves a result for lines; this audit does not identify it with a full ordered relational Ramsey theorem.
