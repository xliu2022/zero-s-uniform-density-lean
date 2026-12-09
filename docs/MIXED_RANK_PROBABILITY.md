# Mixed-rank conditional concentration

Date: 2026-12-08.

## Reused source

The minimal source closure for the uploaded survey's
`Palettes.ConditionalUniformRandomLower` and
`Palettes.ConditionalUniformThreshold` contains 13 local modules. Four were
already present; nine `Palettes` modules have been copied byte for byte and
rebuilt under Lean 4.36.0. Their exact paths, hashes, and line counts are in
`mixed-probability-source-closure.json`. No copied module was modified.

The lower-level `ConditionalUniform.centeredSum_abs_tail` already permits an
arbitrary finite coordinate type. Each active-coordinate contribution is in
`[0,1]` and may depend on the entire complementary environment. Conditioning
and finite Fubini give the probability bound without enumerating possible
environments or colors.

## New results

`MixedRankProbability.exists_supported_centeredSums_variableBudget` allows
different variance budgets `N j` and thresholds `t j` at different slices.
If the sum of their actual two-sided exponential bounds is less than one,
it produces one coloring in the support of the original product law that
simultaneously obeys every slice bound. It does not assume the existence
of a good coloring.

For a slice whose target face has size `q`, the budget is

\[
B_q(n)=N2^N n^{r-q}2^{q n^{q-1}}
       \cdot 2\exp(-\zeta^2 n^q/2).
\]

The factor `N` bounds the target faces, `2^N` counts retained-coordinate
sets, `n^(r-q)` counts outside assignments, and the remaining power of two
counts omission tests. The environment is not counted.

The old elementary threshold proof covers `q ≥ 2`. The new rank-one proof
uses the proved real limit that a polynomial times a decaying exponential
tends to zero. At `q = 1` the budget is

\[
4N2^N n^{r-1}\exp(-\zeta^2n/2),
\]

which also tends to zero for every `zeta > 0`. No false assumption that
singleton variables have a higher-rank concentration exponent is made.

`exists_sliceBudget_threshold` makes any one positive-rank budget smaller
than an arbitrary positive tolerance. `exists_mixedSliceBudget_threshold`
chooses one threshold for the sum over every positive proper rank. It
allocates tolerance `1/(r+1)` to each possible rank, so the total is
strictly below one even when some rank classes are empty. The theorem
`exists_large_mixedSliceBudget` also enforces any specified lower bound on
the host order.

`exists_supported_centeredSums_mixedRanks` packages the actual finite union
bound with a rank function and explicit cardinality bounds for its fibers.
It retains the distinct `n^q` error and variance scales throughout.

## Actual slices

`MixedRankRandomSlices` applies those estimates to the actual bounded
function `MixedRankSliceGeometry.sliceCompletion`. Its index type includes
all positive proper ranks, target position faces, retained-coordinate sets,
outside assignments, and omission tests. The ordering indicator is already
inside the bounded slice function, so at rank one only the two constant
omission tests are needed.

`card_rankIndex` proves the exact size of each rank's test family, and
`card_rankIndex_le` bounds the number of target faces by the number of all
proper coordinates. `exists_supported_sliceDiscrepancy_at_order` produces
one actual common-alphabet coloring that satisfies every one of these
slice estimates. `exists_uniform_order_threshold` puts the host threshold
before the alphabet, palette, and probability weight in its quantifiers.

The conversion from these slice sums to the full ordered test discrepancy,
and then to density of the actual palette host, is handled by separate
counting and realization modules. Concentration by itself is not asserted
to be the density characterization.

## Verification

Both new modules compiled successfully under Lean 4.36.0 with no local
warnings. An independent statement check expanded the output discrepancy
into its literal centered-sum formula and derived a coloring above any
prescribed order. The variable-budget selection, mixed-rank threshold, and
actual slice-coloring threshold theorems each report only `propext`,
`Classical.choice`, and `Quot.sound` in `#print axioms`; the output is saved
in `mixed-rank-probability-audit.txt`. The project-wide final verification
is separate and should be rerun after integrating all current modules.
