# Independent audit of mixed-rank realization and necessity

Date: 2026-12-08.

## Conclusion and scope

**No blocking mathematical or quantifier issue was found in the completed
mixed-rank realization chain.** The final declarations

```lean
MixedRankRealization.paletteRealization
positive_density_of_not_faceLayered
faceLayered_of_density_zero
```

are unconditional theorems with respect to realization. In particular, the
last two no longer have a `PaletteRealization S`, discrepancy, regularity,
embedding, or other unproved existence premise.

The audited conclusion is the necessary direction

\[
\pi_{\mathcal S}(F)=0\quad\Longrightarrow\quad
\mathrm{FL}_{\mathcal S}(F),
\]

equivalently the proved positive-density conclusion for non-layered `F`.
This review does not assert the converse for general test systems.

This was a read-only review of the mathematical modules. It examined the
actual definitions and proof chain, rather than inferring completeness from
successful compilation or theorem names. The reviewer had developed the
finite averaging and counting modules earlier; the probability, slice,
host-encoding, obstruction, and final assembly modules were separately
reviewed here. The project-wide frozen verification is an additional check.

## 1. Quantifier order

The elaborated type of `exists_uniform_dense_threshold` is

\[
\forall r\;\forall\eta>0\;\exists N>0\;\forall n\geq N\;
\forall C,P,w,\mathcal S,d,\quad
\text{conditional lower bounds}\Longrightarrow
\exists\text{ an actual coloring with native }(d,\eta,\mathcal S)\text{-density}.
\]

Thus `N` may depend on `r` and the requested error `eta`; it is chosen before
the finite alphabet, palette, probability weight, test system, and lower
density `d`. It is **not** claimed to be independent of the requested error.
The coloring is selected after those objects. There is no assertion that one
coloring simultaneously realizes every different palette or color law.

For a fixed positive-completion typed palette, the assembly first applies
`MixedRankAveraging.facePalette_uniform_bound` and obtains `d > 0`, `d ≤ 1`.
Only after this does it introduce `eta > 0` and `n0`. Its final host order is
`max n0 N`. Hence the exact quantifier order required by native admissibility
is respected: the density does not tend to zero with the error or host order.

The proof supplies the conservative choice

\[
d=|\text{common alphabet}|^{-|\text{proper coordinate faces}|}.
\]

This is finite and strictly positive because every type fiber is nonempty
and the common alphabet is their finite product.

## 2. Actual independent variables and the frozen environment

The probability space assigns a color independently to every physical
subset of the host vertex set. Different occurrences of the same subset
read the same variable. Unused subsets contribute redundant independent
coordinates and do not create extra degrees of freedom for shared faces.

For a target coordinate face `A` of size `q`, and fixed outside vertices,
the active variables are precisely the physical `q`-subsets disjoint from
those outside vertices. The geometry proof checks every other proper face
`B ≠ A`, including faces of a different size:

- If `B ⊊ A`, its image has fewer than `q` vertices and cannot be active.
- If `B` is not contained in `A`, its image contains a fixed outside vertex
  and cannot be active.

These conclusions also cover noninjective merged tuples. Invalid merges
are assigned zero by the strict-order indicator in the slice statistic.

`sliceCompletion` is a function of one active color and the complementary
environment. It does not read other active colors. Its `[0,1]` bound is
proved from the actual conditional completion probability and the omission
indicator. The exact update identity restores the genuine original pattern
when the target color is inserted.

The imported `ConditionalUniform.centeredSum_abs_tail` first freezes that
environment, proves the bounded-difference estimate for the independent
active colors, and then averages over the environment using finite Fubini.
It does not take a union bound over possible environments, and it requires
no independence between the random environment and the final centered
statistic. The only independence used is the proved product-law split.

## 3. All tests, including tests selected after the colors

For fixed target face and outside assignment, every original test omits
some position of an unobserved target face. The proof combines all factors
with the same omitted position into one omission relation. This remains
true for an arbitrary number and configuration of original test supports.

The finite family of random slice tests contains every target face, every
retained-coordinate set, every outside assignment, and every omission
relation. It does not need to enumerate original test systems or vertex
permutations separately. Each such test system and permutation is proved
to induce one of the already-covered omission relations.

Consequently, once a coloring satisfying all these slice tests has been
chosen, the subsequent counting proof can quantify over *every* original
relation system. Those relations may be selected after the coloring is
known. There is no step that assumes the final original tests are independent
of the coloring. The concentration theorem is applied before selection to
each fixed member of a complete finite test family; a union bound supplies
one outcome valid for the whole family.

The numerical count at rank `q` is bounded by

\[
M\,2^M\,n^{r-q}\,2^{q n^{q-1}},
\qquad M=|\text{proper coordinate faces}|.
\]

There is no factor counting palettes, palette tuples, colors, or complementary
environments. Each fixed bounded function is controlled uniformly by the
same bounded-difference estimate; the functions are not asserted to be
simultaneously controlled for every possible palette.

## 4. Singleton rank is genuinely included

The actual joint index is

```lean
Σ k : Fin (r - 1), RankIndex r k.val n
```

and its face rank is `k + 1`. Therefore `k = 0`, corresponding to singleton
faces, is included whenever `r ≥ 2`.

The new omission representation covers only the original test product.
The increasing-order indicator stays inside the bounded function being
concentrated. This avoids the old argument that needed a second coordinate
to absorb each unary order restriction.

At rank one, an unobserved singleton occurs in no test scope. Thus all
original test factors are constant along the remaining vertex coordinate.
The omission family has cardinality `2`; the fixed outside assignment
already determines the permissible order interval. The rank-one budget is
a constant times

\[
n^{r-1}\exp(-\zeta^2 n/2),
\]

and `singleton_sliceBudget_tendsto` proves that it tends to zero for every
fixed `zeta > 0`. Higher ranks use their separate exponential bounds. The
finite maximum of the rank thresholds supplies one order working for every
positive proper rank simultaneously. Neither the final realization theorem
nor its slice construction contains a hidden `q ≥ 2` premise.

## 5. Exact native density and actual host

`MixedRankHost.graph` retains an actual `r`-set exactly when its increasing
mixed-rank face-color pattern lies in the finite palette. It is a genuine
`UniformTuran.UHypergraph`, and the edge-uniformity proof is supplied.

`MixedRankSliceBridge` converts the actual centered slice estimates into
whole-host conditional discrepancies using the proved sorted Fubini
identity. The number of outside assignments is exactly `n^(r-q)`, so a
slice bound `zeta * n^q` becomes `zeta * n^r`.

Whole-function telescoping then removes the unobserved face coordinates.
The retained coordinate set is identified with
`faceInputMask (permuteTests σ S)`, using an actual proved equivalence with
the survey's observed-face set. The sum over all `r!` order chambers uses
exact identities for the original test-domain and edge-domain cardinalities.

The resulting conclusion is the original `Dense S d eta H` from the uploaded
`Foundations/Density.lean`: it quantifies over all original test relations,
counts injective ordered tuples, and has error `eta * n^r`. No new density
surrogate, weakened test family, or order-preserving-copy condition is used.

## 6. Positive density and ordinary forbidden-copy freeness

The finite obstruction theorem selects **one** finite positive-completion
palette before quantifying over all vertex orders of `F`. The random
construction realizes that fixed palette. `MixedRankHost.graph_admits`
decodes the common alphabet to one correctly typed color per actual face.

The proved ordinary-copy transfer factors any injective copy of `F` as a
vertex permutation followed by an increasing injection. It also includes
isolated vertices. A copy in the constructed host would therefore give a
legal coloring of one of the vertex orders already excluded by the same
obstruction. Thus the host is genuinely `F`-free.

`positive_density_of_not_faceLayered_of_realization` packages those actual
hosts into native `Admissible S {F} d` and invokes the proved inequality
`admissible_le_density`. The new unconditional theorem supplies its
realization argument using `MixedRankRealization.paletteRealization`, which
has now been proved. No realization hypothesis survives in the final type.

## 7. Degenerate cases and quantitative scope

For `r = 0` or `r = 1`, the proper nonempty coordinate type and positive-rank
slice index are empty. The finite sums and threshold arguments handle those
cases explicitly. The general necessity theorem is therefore stated without
`r ≥ 2`; the main equivalence target still carries its original hypotheses.
An edgeless `F` is already face-layered, so the positive-density theorem's
non-layeredness hypothesis does not accidentally assert a nontrivial
obstruction for such a graph.

The realization result suffices for the zero-versus-positive-density
direction. It does not yet identify the conservative constructed density
with the paper's exact minimum completion degree, and its final statement
does not assert the paper's explicit `C n^(-1/4)` error or a high-probability
rate. The underlying probability estimates are actual proved bounds, but
those particular quantitative conclusions have not been assembled here.

The converse from face-layeredness to general zero density still requires
the general dense-host extraction and embedding argument. None of the
theorems reviewed here proves that converse by definition or assumption.

## 8. Independent Lean invocation

A separate Lean process successfully checked the elaborated types of:

- `MixedRankRealization.exists_uniform_dense_threshold`;
- `MixedRankRealization.paletteRealization`;
- `positive_density_of_not_faceLayered`;
- `faceLayered_of_density_zero`.

For each of these four declarations, `#print axioms` reported exactly

```text
propext, Classical.choice, Quot.sound
```

The final two elaborated statements were, respectively,

```lean
¬ FaceLayered S F → 0 < density S {⟨n, F⟩}
density S {⟨n, F⟩} = 0 → FaceLayered S F
```

with only the displayed hypergraph and test-system parameters. The
project-wide verification adds expanded independent statement checks and
the all-declaration transitive axiom audit on the final frozen source.
