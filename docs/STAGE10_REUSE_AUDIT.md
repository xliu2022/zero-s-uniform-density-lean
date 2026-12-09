# Reusing the Stage 10 survey formalization

Inspected on 2026-12-08 against the uploaded `general-uniform-turan-lean` Stage 10 source tree. This is an inspection of proof interfaces and source import closures. It is not a new full build of that project on Lean 4.36.0.

## Subsequent realization checkpoint

The mixed-rank adapter plan in this initial review has since been carried
out. `MixedRankAlphabet` supplies the common alphabet;
`MixedRankProbability` and `MixedRankRandomSlices` supply concentration at
all positive proper ranks, including rank one; the slicing and counting
modules turn it into native all-tests density.
`MixedRankRealization.paletteRealization` proves the formerly outstanding
realization obligation. The final `faceLayered_of_density_zero` theorem
therefore proves the general necessary direction without a realization
hypothesis. The reverse extraction and embedding direction is still open.

The current copied survey subset contains **21 byte-identical files and
4,997 lines**: the initial four files plus 17 added in this realization
stage. The authoritative file list and hashes are in
`survey-copied-source-manifest.json`. This remains a selective reuse and
rebuild, not a new verification of the entire 984-file archive.

The sections below retain the original interface audit, including its
then-outstanding tasks and candidate import-closure counts. Those counts
describe the named source closures, not necessarily the subset ultimately
selected. The current status is given above and in the
[README](../README.md).

## Original source review

The uploaded Stage 10 source tree's `README.md`, `STAGE10_VERIFICATION.md`, and `HANDOFF.md` describe version 0.10.0 on Lean 4.35.0-rc2. They report a stable build of 984 local Lean files and an axiom audit of 27,296 declarations. Those are the supplied Stage 10 results; they are distinct from our current toolchain's checks. The historical Stage 8 notes were not used as a statement of current scope.

## Useful source closures

Counts below include the entry module and its transitive local imports. They exclude Mathlib and external dependency source modules. Exact file lists and SHA-256 hashes are in `stage10-source-closures.json`.

| Entry under `GeneralUniformTuran` | Local modules | Local lines | What it supplies |
| --- | ---: | ---: | --- |
| `Foundations.TestSystem`, `Foundations.Density` | 2 | 462 | Native arbitrary test-system density and forbidden-family interfaces. |
| `Palettes.RandomLowerBoundModel` | 5 | 1,135 | Actual palette graphs, colorability, independent color laws, expectation and bounded differences. |
| `Palettes.ConditionalUniformRandomLower` | 12 | 3,130 | Concentration after freezing an arbitrary complementary environment. |
| `Palettes.GeneralLowerBound` | 19 | 4,375 | Conditional-capacity random lower bound for arbitrary test systems, with a fixed face rank. |
| `Palettes.ConditionalUniformHosts` | 26 | 5,699 | A stronger fixed-rank host theorem with one order threshold independent of the color alphabet. |
| `Palettes.ExtractionComplexBridge` | 22 | 5,626 | Exact passage from regularity addresses to actual physical color events. |
| `Palettes.ExtractionComplexFinite` | 35 | 7,790 | Ordered finite extraction with positive physical support and common product-law approximation. |
| `Palettes.ComplexRealization` | 46 | 10,046 | Exact conditional-capacity realization for fixed-rank palettes and suitably covering tests. |
| `Foundations.StrongRemovalProfileFacePalette` | 10 | 1,397 | Conversion of every proper-face address into a dependent face-palette profile. |
| `Foundations.StrongRemovalLiftingRepresentatives` | 79 | 14,945 | Actual host embeddings from compatible representatives, with possibly repeated vertex-cluster types. |

The union of the `ConditionalUniformHosts` and `ExtractionComplexFinite` closures has 52 modules and 11,201 lines. Thus the relevant infrastructure can be examined independently of most of the survey's spectrum and optimization arguments.

## Random-host construction

`FinitePalette.FacePalette r q C` is defined using coordinates `Face q (Fin r)`: all coordinates have the same face rank `q`, and all colors lie in one finite alphabet `C`. Its `Colorable` predicate assigns colors to actual unordered `q`-faces and checks increasing edge enumerations in a chosen vertex order.

The theorem `FinitePalette.conditionalCapacity_le_density` in `Palettes/GeneralLowerBound.lean` genuinely allows every `TestSystem r`. It uses the actual observed face set `observedFaces q S`; it does not require that observed set to be empty or full. Its palette remains a fixed-rank face palette, and its theorem assumes `2 ≤ q`.

For the current finite-palette obstruction argument, the color-independent host order in `ConditionalUniformHosts` is stronger than necessary. The smaller `GeneralLowerBound` closure already provides arbitrarily large hosts for each fixed palette and weight. For a direct mixed-rank generalization, the useful lower-level input is instead `ConditionalUniformRandomLower.centeredSum_abs_tail`, together with `exists_coordinate_supported_centeredSums`.

These latter results permit an arbitrary finite coordinate type `I`. A set of active coordinates is exposed against its complementary environment, and the function at each active coordinate may depend on that entire environment. The probability bound does not enumerate possible environments or colors. The remaining common-alphabet condition can be addressed by sampling a redundant product of all type alphabets at each physical face, then reading only the component belonging to that face's type. This is an adapter plan, not a theorem yet added to the project.

The concrete geometric extension has now been proved independently in the current project's `MixedRankGeometry.lean`. In `ConditionalSliceGeometry`, fix the vertices outside a position face `A`, and let active variables be physical faces of size `|A|` disjoint from those fixed vertices. For any other face `B ≠ A`:

- If `B ⊆ A`, then `|B| < |A|`, so its image cannot be an active face.
- If `B` is not a subset of `A`, its image contains one of the fixed outside vertices, so again it is not active.

The existing lemma proves the second alternative for two faces of the same rank. The new proof adds the first alternative, an actual typed physical-face update identity, and the bound `|activeFaces| ≤ choose(n, |A|)`. It includes singleton faces. The probability and host-construction arguments for rank-one variables still require a separate check because the published high-level host theorem starts at `q = 2`. See `MIXED_RANK_GEOMETRY.md` for the exact new statements and their remaining scope.

## Extraction and regularity

`ExtractionComplexFinite.exists_ordered_complex_extraction` is a substantive all-host theorem: it constructs ordered clusters, a real lower hypergraph, a positive support volume, and a common probability weight. Its approximation holds for every event in the actual color vector. The support and product-law bounds are conclusions, not unproved certificate assumptions.

However, its sampled vectors are still functions `Face q (Fin r) → C`. Likewise, `ComplexRealization.density_eq_conditionalCapacity` assumes

```lean
TestSystem.SupportedBy (TestSystem.layer r (q - 1)) S
```

Here `SupportedBy T S` means that each face of `T` lies in some face of `S`. Thus this exact realization theorem requires the tests to cover the complete `(q - 1)` layer. It is not already the desired arbitrary-test, mixed-rank zero-density characterization.

For the mixed-rank embedding side, the closer interface is `Foundations/StrongRemovalProfileFacePalette.lean`. A `StrongRemoval.Profile r t a` records allowed complete lower addresses. An address has one label in `Fin (a |J|)` for every face with `2 ≤ |J| ≤ r - 1`. Its `Profile.Model` assigns labels to actual source faces, so two occurrences of the same source face keep the same label. The vertex type map only needs to be injective within each source edge; vertices in unrelated edges may use the same cluster.

The following are proved conversions, not aliases for the target embedding theorem:

- `Profile.toLocalProfile` converts an address to `SingletonTransfer.FacePalette.LocalProfile`.
- `Profile.inducedAddress_val_image` and `Profile.inducedAddress_restrict` preserve actual source-face labels under transport and restriction.
- `Profile.Model.realizationAllows` sends a source profile model into the existing face-realization predicate.
- `Profile.Model.representative_realizationAllows`, in `StrongRemovalProfileCells`, preserves these conditions through compatible representatives of complete lower cells.

The pinned external dependency `singleton-transfer-lean` at `eb5aa7f860634f80ce1423f0cb63e97fb1649d19` contains the corresponding genuine counting and embedding conclusions. The inspected source interfaces are:

- `SingletonTransfer.Regularity.PartiteComplex.exists_top_tolerance_for_strong_typed_embedding`, in `Regularity/StrongTypedEmbedding.lean`. The top tolerance precedes all lower densities. The conclusion is an injective graph embedding with the prescribed, possibly repeating, cluster projection; regularity and actual edge membership remain explicit premises.
- `SingletonTransfer.Regularity.ComplexPartition.exists_top_tolerance_for_bounded_faceRealization_counting`, in `Regularity/BoundedFaceRealizationCounting.lean`. It gives a positive count of actual embeddings from the finite face-realization conditions, uniformly over source graphs of bounded order.
- `SingletonTransfer.FacePalette.mean_allowed_profile`, in `Palette/HigherFaceSampling.lean`. A single independently sampled proper-face profile preserves shared-face consistency and has the expected local allowed probabilities.

These four pinned external source files, including `Palette/FaceRealization.lean`, were read directly; no external dependency build was performed for this audit. The complete external import closure is not included in the local line counts above.

To connect the present `TypedPalette` definition, the next precise obligations are to encode each type fiber as a dependent alphabet, identify the allowed complete tuples with allowed local profiles, and carry actual face labels through that equivalence. Singleton labels must be represented through vertex types or an explicit initial vertex partition: the address alphabet above starts at rank two. Positivity for every test-system input must still be derived from the actual dense host. Neither an existing embedding theorem nor the survey's spectrum main theorem supplies that missing extraction implication automatically.

## Integration route

Keep the uploaded Stage 10 tree unchanged as a reference. Its Lake package and root library share the current project's names, so adding the entire tree as a second same-named Lake package would be inappropriate. Import only a checked source closure, retaining its relative module paths and source hashes, or use a separately named adapter package if a later module conflict requires it.

The initial two Foundations modules can coexist with the current modules: the current `GeneralUniformTuran/TestSystem.lean` defines `TestFamily`, rather than declaring a second `TestSystem`. Their byte-identical copies and the native density bridge have already been compiled by the density-bridge task. Module filenames alone are not evidence of a declaration collision; later imports should be checked individually.

Start subsequent compilation with the smaller useful interfaces, not the 984-module root import. The current project already has Lean 4.36.0, Mathlib 4.36.0, and the exact `uniformTuran` revision required by Stage 10. Adding SingletonTransfer would require its pinned revision and a separate compatibility build on this toolchain. The prior Stage 10 acceptance result on 4.35.0-rc2 does not replace that check.

## Completion boundary at the initial finite-core checkpoint

At that checkpoint, exactly four Stage 10 files had been copied and rebuilt in the
project: the two Foundations files and the two complete-layer adapters listed
in `SURVEY_REUSE.md`. The larger source closures inspected above have not been
imported or rebuilt as a whole, and the full 984-file archive has not been
revalidated here.

The new project's finite-palette characterization is now complete, including
the universal tree-palette extraction and one obstruction valid in all vertex
orders. Ordinary-copy transfer is also proved. These are new finite proofs;
they do not depend on completing the candidate host-realization adapters
described in this audit.

For the density theorem, `PaletteRealization.lean` states the outstanding
mixed-rank random-realization obligation and proves the necessary-direction
reduction with an explicit `hreal : PaletteRealization S` premise. It does not
prove that premise. General dense-host extraction, finite selection, and the
embedding implication remain additional work. The completed no-head density
subcase does not remove either gap for general nonempty head sets.
