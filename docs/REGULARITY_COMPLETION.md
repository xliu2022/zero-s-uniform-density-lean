# Exact cylinders with uncovered positions

`GeneralUniformTuran/RegularityCompletion.lean` proves the geometric
counting step required for arbitrary test systems in the host argument.
It uses the actual native `TestSystem.domain`, not a substitute density
predicate. The input relations may impose arbitrary constraints of several
face ranks at once.

## Covered and uncovered positions

For a test system `S`, the finite set `coveredPositions S` is its union.
Write `c` for its cardinality and `q = r-c`. A covered input is an injection
from these positions into the host vertices, satisfying the original test
relations when they are restricted to the covered positions. This property
is `inputAccepted S Q`.

`cylinderEquiv` gives an actual equivalence

\[
\{x\in K_S(Q)\}
\simeq
\coprod_{u\text{ accepted covered input}}
\operatorname{Inj}([q],V\setminus\operatorname{range}u).
\]

It is built from the standard equivalence splitting an injection on a sum
of domains into an injection on the first part and an injection avoiding
its image on the second part. Thus every accepted input has exactly
`(|V|-c)_q` completions. The theorem `raw_cylinder_card` concludes

\[
|K_S(Q)|=M_{\rm in}(|V|-c)_q.
\]

No nonemptiness assumptions on the covered set, its complement, or the
family of accepted inputs are needed. Empty tests and uncovered positions
are handled by the same equivalence.

## Fixing cluster roles in the actual native tests

`withClusterRoles S Q cluster κ` filters each native relation `Q U` by the
prescribed cluster role of every position in `U`. The existing cell
constraints are retained. The theorem `mem_domain_withClusterRoles` proves
that a tuple satisfies these relations precisely when it satisfies `Q`
and has the designated cluster labels at all covered positions. No cluster
constraint is imposed on an uncovered position.

This construction can be composed with a relation system obtained by
absorbing lower-face constraints into the original tests. It does not
require the tests to cover a complete face rank.

## Exact crossing count

For an equal-cluster host `K × W`, a vertex's first coordinate is its
cluster and the second coordinate is its position in that cluster. Fix an
injection `κ : coveredPositions S ↪ K`, representing noncolliding input
cluster labels. `InputData S Q κ` is the actual set of accepted covered
vertex assignments with those roles.

`crossingCylinder` filters the role-constrained native domain to tuples
whose cluster labels are injective. The central equivalence is

\[
\mathcal C_{\rm cr}\simeq
\mathrm{InputData}\times
\operatorname{Inj}([q],K\setminus\operatorname{range}\kappa)
\times W^{[q]}.
\]

The maps are explicit. `splitCrossing` reads the covered vertices and the
free cluster and vertex choices from a real tuple. `assembleCrossing`
reconstructs a real tuple from that data. Their inverse identities are
proved before using their cardinalities.

Consequently `crossing_cylinder_card` proves

\[
|\mathcal C_{\rm cr}|=M_{\rm in}(t-c)_q M^q,
\qquad t=|K|,\ M=|W|.
\]

These are ordered injective tuples, so there is no extra factorial in
either count. The formulas include `c=0` and `q=0`.

## The relative loss is independent of input volume

`completion_factor_comparison` bounds a single free step by the factor
`1-r/t`, assuming `r ≤ t` and `t>0`. The inequalities multiply to give a
factor `(1-r/t)^q`. Bernoulli's inequality and `q ≤ r` then give

\[
(1-r^2/t)(tM-c)_q\leq(t-c)_q M^q.
\]

Multiplying by the number of accepted inputs and substituting the exact
cardinality identities proves `crossing_cylinder_relative_lower`:

\[
|\mathcal C_{\rm cr}|
\geq(1-r^2/t)|\mathcal C_{\rm raw}|.
\]

The result does not divide by the input volume. It remains valid for an
empty input cylinder. This is the relative estimate needed for general
`S`; an ambient noncrossing bound would be insufficient when an input
cylinder is small.

## Direct connection to the completion probability

`good_completion_probability_from_counted_cylinder` combines this proved
relative estimate with `HostCompletionRepair` and native `Dense S d η H`.
It takes an actual disjoint partition of the crossing cylinder into cells,
the near-equal sizes of these cells, and a positive-scale lower size budget
`c |V|^r ≤ |crossing|`. With `η ≤ dc/16`, counting error at most `1/100`, and
`r²/t ≤ d/32`, it concludes

\[
\Pr_{\omega\text{ uniform}}[d_\omega\geq d/2]\geq d/4.
\]

Neither a crossing-ratio bound nor a weighted completion probability is
an input to this final theorem. Both are proved inside its dependency
chain.

What remains is to construct the cell family from the hierarchical
regularity addresses for every fixed input assignment, prove that it
partitions the constructed crossing cylinder, and apply the existing
address-counting theorems to its cell sizes. The actual independent
face-coordinate sampling must also be identified with uniform address
sampling conditional on distinct clusters. The finite product selector
and the final regular-complex embedding are separate remaining parts.

## Verification of these modules

Both modules build on the project's pinned Lean 4.36.0 toolchain with no
local warnings. `HostCompletionRepair.lean` has 461 lines and 22 explicit
declarations; `RegularityCompletion.lean` has 418 lines and 35 explicit
declarations, counting definitions, abbreviations, and named theorems.
The source check found no `sorry`, `admit`, or custom axiom. The complete
transitive axiom audit is recorded by the root project's `verification.json`,
which is the authoritative aggregate verification result.
