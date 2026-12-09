# Mixed-rank conditional averaging and actual counting

Date: 2026-12-08.

## Completed modules

`MixedRankAveraging.lean` and `MixedRankCounting.lean` have been compiled with
the current Lean 4.36.0 toolchain, without local warnings. They contain actual
finite-algebra and counting proofs. They do not assert the existence of a
discrepancy coloring; that probability statement belongs to the separate
random-slice construction.

The old conditional-completion algebra already allowed an arbitrary finite
coordinate carrier. It therefore works with `ProperCoordinate r`, containing
all proper nonempty face ranks, without changing the old proof. Two further
survey files were copied byte for byte:

| File under `GeneralUniformTuran/Palettes` | SHA-256 |
| --- | --- |
| `ConditionalCounting.lean` | `accdbe28c9ba6fdf14444e5bf8b3345706491883b0465ec6bf88446fb250ea65` |
| `ConditionalCompletion.lean` | `ffa09c1d73ba92f365ad2681831738a37a549012b07d0f96f64c2fb2dc0bbc4b` |

Their complete local source closure has seven modules, including the two
Foundations files, `Palettes.Finite`, `Palettes.Weights`, and
`Palettes.ConditionalCapacity`. The latter five were already present when
these two files were copied. No copy was modified.

## Fixed positive probability

For a nonempty finite common alphabet `C`, `MixedRankAveraging.uniformWeight`
is the uniform probability weight. The conservative constant

\[
d=|C|^{-|\iota|}>0
\]

works for every prescribed mask and every input that has an allowed
completion: a matching completion contributes a factor `1` at prescribed
positions and `1/|C|` at all other positions. Its product is at least `d`,
and all other terms in the actual conditional expectation are nonnegative.

`conditionalValue_uniform_lower_of_extension` proves this inequality directly
from an allowed tuple. `exists_positive_uniform_bound` uses the same `d` for
an arbitrary family of masks, including an empty family.
`facePalette_uniform_bound` specializes the result through the proved
common-alphabet encoding of the actual typed face palette. Its density is
chosen before the masks, input assignments, host size, or error tolerance.

## Actual host counting

`MixedRankCounting.CompletionDiscrepancy` is a property of an actual coloring
of physical subsets. It quantifies over every relative vertex order, every
original test relation system, every retained-coordinate set, and every
unobserved face. The summands use the literal increasing enumeration of each
actual edge-sized subset and the actual mixed-rank pattern read from the
coloring.

`order_class_lower_bound` invokes the survey's whole-completion telescoping
and the supplied pointwise conditional lower bound. Its error is at most
the number of proper face coordinates times the one-coordinate error.

`dense_of_completionDiscrepancy` uses the proved exact identities for the
native test-domain and edge-domain cardinalities, summing over all `r!`
relative orders. The conclusion is

```lean
Dense S d ((errorConstant r : ℝ) * ζ) (MixedRankHost.graph P color)
```

with `errorConstant r = r.factorial * Fintype.card (ProperCoordinate r)`.
This is the native all-test density of the actual palette graph, rather than
a newly defined surrogate property. No regularity or host-realization
assumption occurs in these finite counting identities. The input discrepancy
estimate remains explicit until it is discharged by random concentration.

## Why the singleton rank is viable

The low-level concentration theorem allows each active-coordinate function
to depend on the complete complementary environment. Thus no enumeration of
possible environments is required. After fixing the vertices outside a
singleton face that is not observed by the tests, every original test factor
is constant in the remaining vertex. The strict-order indicator can be
included in the bounded slice function itself. The omission-test family then
has only two possible weights, and the relevant union bound is a polynomial
in the host order times `exp(-c n)`.

For larger ranks, tests omit at least one of the remaining positions and
are grouped into omission tests; their logarithmic count has order
`n^(q-1)`, while the concentration exponent has order `n^q`. The same
fixed-outside geometry and whole-completion averaging therefore support all
proper ranks. This describes the interface used by the probability and slice
modules; these asymptotic and geometric claims must be proved there before
deducing unconditional palette realization.
