# The mixed-rank freezing step

`GeneralUniformTuran/MixedRankGeometry.lean` proves the geometric extension identified in the Stage 10 source review. It imports the current `FaceLayered` module only; it does not import the survey's random-host source closure.

## Subsequent realization checkpoint

This document records the original geometric step. The probability and
counting steps that were still outstanding at that checkpoint have now
been completed in the separate mixed-rank modules. In particular,
`MixedRankRealization.paletteRealization` constructs genuine arbitrarily
large dense palette-colored hosts, including all positive proper face
ranks. `faceLayered_of_density_zero` consequently proves the general
necessary direction with no realization assumption. The converse
extraction and embedding direction remains unfinished.

The geometric statements and original audit below are unchanged; they
remain local results, while the completed host theorem uses them together
with the subsequent probability and counting proofs. See the current
[README](../README.md) for the combined status.

## Original argument and extension

The original Stage 10 theorem is `FinitePalette.ConditionalSliceGeometry.image_otherFace_not_mem_activeFaces`. Its position faces `A` and `B` both have cardinality `q`. If `B ≠ A`, some position of `B` lies outside `A`. After those outside vertices are fixed, the physical image of `B` meets a fixed outside vertex and cannot be active.

The new theorem has arbitrary position sets `A` and `B`. The case that needs to be added is `B ⊊ A`. Here the physical image of `B` has cardinality at most `|B| < |A|`, so it again cannot be an active face of rank `|A|`. The same two cases exhaust every `B ≠ A`, including singleton faces. This proof is written directly against the current coordinate definitions; the original uploaded file is unchanged.

The proved geometric statement does not assume injectivity of the merged tuple. It therefore remains valid before invalid tuples are discarded by an injectivity or order condition.

## Exact definitions

For a position set `A`, an outside assignment `y` is a function on the positions outside `A`; an inside assignment `x` is a function on the positions in `A`. `joinFace A y x` is their literal merge. The active variables are all physical vertex sets of cardinality `|A|` disjoint from the image of `y`.

The module proves the finite bound

\[
|\operatorname{activeFaces}(A,y)|\le \binom{n}{|A|}.
\]

It also proves that the image of `A` itself is active when the merged tuple is injective. This injectivity condition is required to read an actual edge's nonempty proper faces without rank collapse.

## Actual typed color updates

`physicalFace z B` is an `ActualFace r n`, and its arity equals `coordinateArity B`. The map in `B` is injective. For the increasing enumeration of an existing hypergraph edge, it is proved equal to the `orderedFace` map already used by `faceArray`.

`frozenColoring A y fallback color` keeps the actual complementary environment and assigns the fallback color to active variables. If the original coloring is well typed and the fallback has the rank of `A`, the resulting global face coloring is well typed.

The theorem `physical_update_frozen_eq` then updates the color of the actual physical image of `A`. Reading all nonempty proper faces of that edge gives exactly the original complete mixed-rank pattern with its `A` coordinate replaced by the candidate color. The proof uses the explicit active-face geometry above; there is no hypothesis merely asserting that the other faces are frozen.

`typed_physical_update_frozen` additionally proves that this global coloring is well typed when the candidate color has the correct rank. Together with `facePattern_wellTyped`, its complete edge pattern is also well typed.

The module compiled successfully on Lean 4.36.0 with no module warnings. `Checks/MixedRankGeometry.lean` printed the three central statements and their transitive axiom dependencies; each uses only `propext`, `Classical.choice`, and `Quot.sound`. The output is retained in `mixed-rank-geometry-audit.txt`.

## Scope at the original geometric checkpoint

This module proves a local geometric and typing step. By itself it does not prove the density of a random host, simultaneous discrepancy across all tests, or the typed palette extraction theorem. At the original checkpoint, the corresponding counting and probability arguments were still outstanding. The active-variable cardinal bound and the actual one-variable update identity have since been used in the completed random-host realization. The reverse extraction and embedding theorem remains separate and unfinished.
