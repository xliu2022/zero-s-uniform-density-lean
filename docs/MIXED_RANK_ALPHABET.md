# Common alphabet and actual mixed-rank hosts

Implemented and compiled on 2026-12-08 in `MixedRankAlphabet.lean` and
`MixedRankHost.lean`. These results prepare the random-realization argument;
they do not themselves assert the density of the resulting hosts.

## Encoding finite typed colors

For `P : FiniteFacePalette r`, define

```lean
Fiber P t := {c : P.Color // P.colorType c = t}
Alphabet P := ∀ t : Fin r, Fiber P t
```

Each fiber is finite and nonempty by the palette's actual type-surjectivity.
The dependent product is therefore finite and nonempty, including when `r=0`.
At a coordinate face `A`, `decodeTuple` reads only the component of arity
`coordinateArity A`. At an actual face, `decodeColoring` reads the component
of `actualFaceArity`. These constructions preserve the literal face variable:
shared faces are not replaced by separate edge-face occurrences.

`commonPalette` expresses the decoded allowed relation as a constant-Unit
typed palette. `finitePalette` expresses exactly the same relation using the
uploaded survey's `FinitePalette (ProperCoordinate r) (Alphabet P)` interface.
Its allowed finite set is the filter of all complete common-alphabet tuples
whose decoding belongs to the original palette.

`exists_common_completion` lifts any original typed completion while keeping
the **entire** common-alphabet color at each prescribed input coordinate.
Consequently both `commonPalette_positive` and `finitePalette_completion`
preserve the original positive-completion hypothesis for the same masks.
The unused components of an input color do not introduce an extra constraint.

`commonPalette_uniform_fraction` supplies a single positive numerical lower
bound for all input masks and all partial common-alphabet inputs by applying
the already proved finite-completion-fraction theorem. The corresponding
old-interface `conditionalValue` argument is developed separately.

## Actual hosts

For an arbitrary common-alphabet finite palette `Q`,

```lean
MixedRankHost.graph Q color : UHypergraph r (Fin n)
```

uses `color : Finset (Fin n) → C`. It retains exactly those `r`-sets whose
proper nonempty face colors, read along their increasing enumeration, belong
to `Q.tuples`. Coordinates outside the proper nonempty ranks are redundant
physical variables and are never read by an edge.

The generic pattern has the literal form

```lean
pattern color x A = color (A.val.image x)
```

and is defined even for invalid or nonincreasing tuples. Counting arguments
can assign these tuples zero weight. `edgeFaces_pattern` identifies it with
the actual edge enumeration; `mem_graph_tupleImage_of_strictMono` identifies
acceptance of every increasing injective tuple with actual edge membership.

`graph_admits` proves that a host built from `finitePalette P` admits the
original typed palette `P.palette`. Decoding supplies one correctly typed
color per actual face. `graph_isFree` combines this with the existing arbitrary
copy-sorting theorem: a palette excluding every ordering of `F` produces an
ordinary `F`-free host, not merely a host without increasing copies.

## Checks and scope

Both new modules compiled under the pinned Lean 4.36.0 toolchain, with no
local module warnings. The independent invocation recorded in
`mixed-rank-alphabet-audit.txt` checked the elaborated interfaces and transitive
axioms of common-alphabet completion, its numerical fraction bound, host
admission, ordinary-copy exclusion, and increasing-tuple membership. Each
uses only `propext`, `Classical.choice`, and `Quot.sound`.

No positive-density or concentration claim is included in these statements.
The input is an actual palette and physical coloring; the output is an actual
finite hypergraph, its precise edge relation, and its typed admission or
freeness. Density is a separate conclusion to be established by the ongoing
random-realization proof.
