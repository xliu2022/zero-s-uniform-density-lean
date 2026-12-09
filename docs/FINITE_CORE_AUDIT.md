# Finite palette core: statement and quantifier audit

Date: 2026-12-08. Scope: a separate read-only review of the finite face-palette
statements and their connection to the proved typed-tree construction. No
mathematical source module was changed during this review.

## Subsequent density checkpoint

This audit preserves the original finite-core review. The random-host gap
listed in Section 6 below has since been closed by
`MixedRankRealization.paletteRealization`. Combined with the finite results
reviewed here, `faceLayered_of_density_zero` now proves the general necessary
direction for the original density, with no `hreal` premise. The converse
from face-layeredness to zero density remains unfinished. This update does
not extend the scope of the original finite-core audit to the later
probability and counting proofs; those have separate verification and
review records. See the current [README](../README.md).

## Original finite-core conclusion

**Conclusion:** no mismatch affecting the finite obstruction, finite-palette
characterization, or ordinary-copy transfer was found. These results do not
prove the general density characterization. The construction also does not
yet reproduce the manuscript's displayed numerical bounds; the precise
differences are recorded below.

## 1. What the packed palette contains

`FiniteFacePalette r` contains an actual type `Color`, an actual `Fintype`
instance, a map `Color → Fin r`, a proof that this map is surjective, and a
`TypedPalette` on the proper nonempty coordinate faces. It has no field for
layeredness, universality, host realization, or a density conclusion.

The inverse images of the type map are finite and nonempty. Thus this is a
valid encoding of disjoint finite nonempty type-specific color alphabets;
their cardinalities need not be equal. For `r ≥ 2`, type `0` is unused by
the proper nonempty coordinates and actual faces. Its additional nonempty
color fiber creates no constraint on any allowed tuple.

`HasPositiveCompletion` initially quantifies over complete correctly typed
tuples. `TypedPalette.hasPositiveCompletion_iff_partial` proves agreement
with partial inputs, using the supplied type-surjectivity.
`hasPositiveCompletion_iff_uniform_fraction` proves the existence of one
strictly positive completion-fraction bound valid for all permitted masks
and all typed inputs. Positivity is therefore not merely a name attached
to an unverified density predicate.

## 2. The palette is selected before the vertex order

The proved obstruction has the form

```text
¬ FaceLayered S F →
  ∃ P : FiniteFacePalette r,
    PositiveCompletion(P, permutedInputMasks S) ∧
    ∀ σ : Perm(Fin n), ¬ Admits(faceArray(F.map σ), P).
```

The existential palette precedes the universal vertex permutation. Both
the tree branch and the no-input branch construct a fixed palette before
checking all orders. `obstructionTreePalette` uses `S`, `n`, and a proof
that heads exist; it contains no vertex-order parameter. Dependence on
that proof is immaterial by proof irrelevance.

Consequently the reverse implication in
`faceLayered_iff_admits_every_finite_palette` is valid even though its
right-hand side has the weaker-looking order `∀ P, ∃ σ`. If layeredness
failed, the single obstruction would contradict the order supplied for
that particular palette. The forward implication in fact reuses one
layering order for every palette.

## 3. Variable bound and exact mask interface

For every reordered hypergraph, the typed array has the same variable
carrier

```text
ActualFace r n = {A ⊆ Fin n : A ≠ ∅ and |A| < r}.
```

This includes unused actual faces. The chosen parameter is
`d = Fintype.card (ActualFace r n)`, and the tree depth is `d + 1`.
The hypothesis of `admits_bounded_palette_layering` is therefore the
literal inequality `d ≤ d + 1`, supplied by `Nat.le_succ`. There is no
assumption that the number of vertices, edges, or edge-face occurrences
bounds the number of actual face variables. The bound is unchanged by
every vertex permutation, including permutations of isolated vertices.

`faceMaskSystem_masks` identifies the mask-system range exactly with
`permutedInputMasks S`. Its tail enumeration is a bijection onto each
permuted input mask; it need not be an increasing enumeration. The tree
proof needs only this bijection, and records its mask index in each head
role. Coordinate arities are preserved by the underlying permutation.
No coordinatewise type assumptions or order-preservation assumptions
have been omitted from the specialization.

The extraction theorem actually constructs a stable truncation partition,
proves Q1 and Q2, proves acyclicity using numerical transport and bounded
walks, applies the full partition criterion, and renumbers the finite
colors into `Fin r × ℕ`. Its output is exactly the labeling type used by
`LayeredInOrder`.

## 4. Degenerate cases

- If there are no head coordinates, `faceLayered_of_no_heads` already
  proves layeredness. The obstruction proof derives nonempty heads from
  `¬ FaceLayered`; it does not assume this separately.
- If there are no input coordinates, all permuted masks are proved equal
  to the empty mask. The explicit singleton-tuple palette supplies the
  obstruction. Its extra default tag supplies a color of every type,
  including when the coordinate carrier is empty.
- In the tree branch, nonempty inputs supply the nonempty branch type
  required for the depth-based construction of a valid color. The mask
  type is the permutation group and is nonempty. Thus the proof of
  `colors_surjective` does not come from a possibly empty color subtype.
- Empty row families and empty variable carriers are handled in the
  generic layering and extraction proofs. The obstruction is only
  asserted under non-layeredness. No extra hypothesis that `F` has an
  edge is needed for the finite characterization.
- For `r = 0` or `r = 1`, the proper nonempty coordinate carrier is empty,
  and the no-head argument applies. The finite statements remain
  coherent. The density target separately requires `r ≥ 2` and an
  edge-bearing forbidden hypergraph.

## 5. Transfer to genuine forbidden copies

`PaletteCopyTransfer` keeps the palette unchanged. An increasing vertex
embedding commutes with the increasing enumeration of each edge, so its
map of actual faces preserves both face arity and coordinate position.
The host coloring pulls back on actual faces, not on their individual
occurrences in edges.

An arbitrary injection of all forbidden vertices factors as a permutation
followed by the increasing enumeration of its image. The argument includes
isolated vertices. Thus any ordinary injective copy in a palette-admitted
host yields an admission in some vertex order of the forbidden hypergraph.
`isFree_of_forbids_all_orders` consequently proves ordinary, not just
increasing, forbidden-copy freeness. It assumes neither density nor a
host-realization theorem.

## 6. Quantitative and density boundaries at the original checkpoint

Two harmless construction choices prevent identifying the current palette
with the specific displayed construction in the manuscript:

1. The face mask system is indexed by all `r!` coordinate permutations.
   Equal input masks may have different indices and hence different roles.
   The proved generic color bound uses the cardinality of this actual role
   type, not automatically `h` times the number of distinct masks.
2. The no-input palette uses `N + 1` tags to retain a default tag uniformly
   in the empty-coordinate case. For `N > 0`, this does not give the
   manuscript's exact `N^{-N}` value from its `N`-tag construction.

Both choices preserve finite colors, nonempty fibers, positive completion,
universality, and the obstruction quantifier order. No manuscript-specific
numerical bound is claimed by `exists_finite_palette_obstruction`.

The remaining density work is substantive: construct actual mixed-rank
`S`-dense palette-admitted hosts, and prove the converse host-extraction
and embedding implication. The pure copy-transfer theorem settles the
freeness of such hosts once constructed; it does not construct them.
`PaletteRealization.lean` gives the precise remaining random-realization
proposition and proves the necessary-direction reduction with the explicit
premise `hreal : PaletteRealization S`. That conditional reduction does not
establish `hreal`; the general embedding direction is also still open.
`CharacterizationStatement` in `Targets.lean` remains a proposition definition,
not a proof of the general zero-density characterization.

## Verification provenance

The reviewed declarations are in `FacePaletteObstruction.lean`,
`PaletteCopyTransfer.lean`, `FaceMasks.lean`, `FaceLayered.lean`,
`EmptyInputs.lean`, `FinitePalette.lean`, and `TreeExtraction.lean`.
The finite-tree and partition core was separately built and its principal
theorems were audited with `#print axioms`; each used only `propext`,
`Classical.choice`, and `Quot.sound`. A separate Lean invocation during this
review also checked the elaborated types of the obstruction, finite-palette
characterization, copy-transfer, bounded-extraction, and uniform-fraction
theorems. Its `#print axioms` checks for the obstruction, characterization,
and copy-transfer theorems again reported exactly those three standard
axioms. The project-wide `verification` outputs record the combined build,
independently expanded statement checks, and all-declaration axiom audit
for each completed verification run. The recorded source hashes identify
the checkpoint covered by a run. This source review is additional to those
checks and does not replace them.
