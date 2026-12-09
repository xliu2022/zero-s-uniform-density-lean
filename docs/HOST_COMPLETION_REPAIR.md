# Native host completion and global cleanup

The module `GeneralUniformTuran/HostCompletionRepair.lean` proves the
quantitative completion and cleanup steps in the host half of the manuscript.
It is a genuine bridge from the native `Dense` predicate, but it does not yet
construct regularity addresses or finish the sufficient direction.

## The native bridge

`good_completion_probability_of_dense_partition` starts with:

- `hH : Dense S d η H`, for an arbitrary test system `S`;
- an actual family `Q` of allowed test relations;
- an actual finite crossing subcylinder `crossing ⊆ TestSystem.domain S Q`;
- a finite family of actual cells, proved disjoint and whose union is
  `crossing`;
- the relative crossing-volume estimate
  `(1 - x) * |domain S Q| ≤ |crossing|`, with `0 ≤ x ≤ min(1/2,d/32)`;
- the error budget `η |V|^r ≤ (d/16) |crossing|`;
- near-equal cell sizes `(1-ε)b ≤ |cell i| ≤ (1+ε)b`, with `b > 0` and
  `0 ≤ ε ≤ 1/100`.

Its conclusion is an actual probability for a uniformly sampled cell:

\[
\frac d4\leq
\Pr_i\!\left[\frac{|\{x\in\mathrm{cell}_i:x\text{ is an edge of }H\}|}
                       {|\mathrm{cell}_i|}\geq\frac d2\right].
\]

The proof does not assume a completion probability or a weighted density
conclusion. It derives them in the following steps.

1. `dense_crossing_count_lower` applies the native all-tests inequality to
   `Q`. An edge of the raw cylinder either lies in the crossing subcylinder,
   or belongs to its actual set difference. Cardinalities of these finite
   sets bound the lost host edges. The relative crossing-volume estimate
   gives a loss of at most `d |crossing| / 16`; the density error costs at
   most another `d |crossing| / 16`. Thus the crossing edge count is at least
   `7d |crossing| / 8`.
2. `partition_card` and `partition_filter_card` sum the real cell sizes and
   real marked counts. `card_mul_cellDensity` proves the exact weighted
   density identity, including an empty-cell case.
3. `mean_lower_of_weighted_mean` proves the general comparison
   `((1-ε)a)/(1+ε) ≤ E f` from a weighted mean at least `a` and near-constant
   weights. At `a=7d/8`, the numerical margin gives `E f ≥ 3d/4`.
4. `excess_mean_le_superlevel_probability` proves
   `E f - a ≤ Pr[f ≥ a]` for `f ≤ 1` and `a ≥ 0`. Taking `a=d/2` gives the
   required `d/4` probability.

The statement permits uncovered positions. The subsequent module
`RegularityCompletion.lean` now constructs the actual role-constrained
cylinders and proves both cardinality identities and the relative crossing
bound. Its `good_completion_probability_from_counted_cylinder` supplies that
estimate to the bridge automatically; see `REGULARITY_COMPLETION.md`.

## Exceptional mass and accepted collisions

`uniform_exceptional_probability_le_twice` proves the actual conversion

\[
\sum_{i\text{ bad}}w_i\leq\sigma\sum_i w_i
\quad\Longrightarrow\quad
\Pr_{i\text{ uniform}}[i\text{ bad}]\leq 2\sigma
\]

under the same near-equal-size estimate. The more general law-based version
is `exceptional_probability_le_twice`.

The paper's local host kernel accepts every cluster collision. It does not
discard irregular addresses while proving its local completion bound, and
it does not need an exceptional-input repair at this stage. The precise
finite-probability statement is `collision_acceptance_lower`: if

\[
\rho\Pr[\neg C]\leq\Pr[\neg C\wedge G],\qquad \rho\leq 1,
\]

then `ρ ≤ Pr[C ∨ G]`. Its division-free premise also handles a condition of
probability zero. The later geometric construction must identify the
uniform completion experiment with the independent face-coordinate law
conditioned on distinct clusters.

## Cleanup before choosing the copy

`success_avoiding_probability_lower` proves

\[
\Pr\!\left[\mathrm{Success}\wedge\bigwedge_j\neg\mathrm{Bad}_j\right]
\geq\Pr[\mathrm{Success}]-\sum_j\Pr[\mathrm{Bad}_j].
\]

`exists_supported_adaptive_witness` applies this when success is the
existence of a witness. It obtains an outcome of positive probability weight
and a successful witness avoiding every prescribed bad event. There is no
independence assumption on the witness: it may depend on the entire random
outcome. This is the step required when the product selector first finds a
colored copy and the host embedding is performed afterward.

`exists_collision_free_adaptive_witness` supplies the actual product-law
specialization. The cluster labels of all formal vertices are sampled
independently and uniformly; an arbitrary finite law supplies the remaining
labels. It combines the already proved cluster-collision estimate with a
finite family of address-error estimates. A budget

\[
\frac{N^2}{t}+|J|\beta<\alpha
\]

produces injective cluster labels and a successful witness avoiding every
address error. The estimate deliberately uses the existing `N²/t` collision
bound instead of the paper's sharper `binom(N,2)/t`. Increasing the initial
cluster threshold satisfies this stronger numerical requirement before any
regularity parameters are chosen; the order of parameter dependence is
unchanged.

## Reuse audit and the remaining geometric interface

The existing `UniformTuran.Regularity.AddressCounting` already proves
near-equal sizes of every complete address:
`LabelSystem.addressClass_card_bounds_equal`. The positive global-size
lower bound is available as
`LabelSystem.addressClass_fraction_bound` in `AddressDensityBounds`.
The old `coordinateDense_expected_density_of_regular_partition` is more
specialized: it fixes a complete initial segment of face ranks and uses
`CoordinateDense j`. It cannot directly replace the missing construction
for an arbitrary downset of input faces.

For every permitted input mask and every numerical input assignment, the
remaining regularity-address adapter must supply the following actual
objects. The general cylinder-counting step is now available independently
of that adapter:

1. Evaluate its covered singleton positions and all prescribed lower cells;
   construct `Q` so that its raw cylinder imposes exactly these input
   constraints. If the covered cluster indices already collide, the local
   kernel accepts the input immediately.
2. Instantiate `RegularityCompletion.withClusterRoles` and its actual
   `crossingCylinder`. The new `raw_cylinder_card`,
   `crossing_cylinder_card`, and `crossing_cylinder_relative_lower` prove
   `|raw| = M_in (n-c)_q`, `|crossing| = M_in (t-c)_q M^q`, and the relative
   bound. A global noncrossing-volume estimate would not suffice here; the
   proved estimate is relative to the fixed input cylinder.
3. Index the complete cells by the freely chosen distinct cluster labels
   and head-face numerical labels. Prove their disjoint union is precisely
   the crossing cylinder, and transport their counted sizes to the
   `1 ± ε` bounds.
4. Exhibit one cell in the cylinder and use the existing global-size bound
   to discharge the density-error budget. This is where the parameter
   `c_T` enters.
5. Identify uniform sampling of these completions with the original product
   law conditioned on distinct cluster labels. Then apply
   `collision_acceptance_lower` to remove that conditioning.

The later embedding into the host can use
`UniformTuran.Regularity.regular_complex_host_embedding` once this global
cleanup is available: the selected vertices have pairwise distinct cluster
labels. The repeated-cluster machinery from `SingletonTransfer` is not
required by this particular route. The inspected
`Foundations/StrongRemovalProfileGeometry.lean` and
`Foundations/StrongRemovalProfileFacePalette.lean` preserve actual shared
face labels, but neither one proves the arbitrary-input-cylinder estimates.
No `SingletonTransfer` dependency was added for this module.

The independent finite colored selector and its product embedding theorem
remain separate prerequisites. These completion and cleanup lemmas do not
claim to prove `FaceLayered S F → density S {F} = 0` on their own.
