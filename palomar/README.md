# Zero Turán density under general uniformity conditions

Heng Li and Xizhi Liu, Theorem 1.1, 9 December 2026 manuscript.

Given a finite hypergraph `F` with at least one edge, each of size `r ≥ 2`, the theorem determines whether every positive density forces a copy of `F` in sufficiently large hosts. A family `S` of proper subsets of the `r` positions specifies the density tests. Each test selects distinct ordered tuples by restricting their coordinates on each member of `S`. The host must meet the lower density bound on every such selection, up to an additive error of `η nʳ`. Copies are injective and preserve edges, including when the target has isolated vertices.

The finite criterion chooses a vertex order and assigns labels to the actual proper faces, so two edges sharing a face read the same label. It orders the distinct edge patterns. In each pattern one coordinate permutation chooses the inputs. The other labels are pairwise distinct, avoid all current input labels, and have not appeared in any earlier pattern. This criterion characterizes exactly the forbidden hypergraphs of zero `S`-uniform Turán density, including asymmetric tests and tests of different sizes.

The comparison covers the two directions of Theorem 1.1. The paper also gives quantitative bounds, a complexity result and a finite-family corollary. Their scope is recorded in the [formalization metadata](formalization.yaml).

## Build and compare

The Lean repository root contains `GeneralUniformTuran/`, `lean-toolchain`, `LICENSE` and `palomar/`. To build with Lean 4.36.0 on macOS or Linux, run these commands from its `palomar/` subdirectory. The first command fetches the official Mathlib cache for the imports used by the proof.

```sh
xargs lake exe cache --repo=leanprover-community/mathlib4 get < ../scripts/mathlib-imports.txt
lake build ZeroSChallenge ZeroSSolution
```

On Linux with `bubblewrap` installed, run the sandboxed Comparator from the same directory.

```sh
lake comparator --config comparator.json
```

The selected Lake manifest fixes the external Git dependencies. The local path dependencies are the original proof in the parent directory and the compatible [UniformTuran library](vendor/uniformTuran/README.md).

The [Challenge](ZeroSChallenge.lean) imports only Mathlib and defines the density test, the forbidden-copy condition and the layering. Its single intentional `sorry` marks the theorem to be compared. The [Solution](ZeroSSolution.lean) proves the same declaration by specializing the existing `GeneralUniformTuran.characterization` and expanding the singleton forbidden-family density.

## Palomar paths

| Submission field | Repository-relative value |
| --- | --- |
| Project path | `palomar` |
| Comparator configuration | `palomar/comparator.json` |
| Formalization metadata | `palomar/formalization.yaml` |
| Compared theorem | `ZeroSUniformDensity.characterization` |

The repository contains the substantive proof, with the original Lean audit in `verification/`. The manual GitHub Actions workflow runs the pinned Palomar mechanical preflight for the selected commit. Registration uses the [Palomar submission service](https://submit.palomar-registry.org/).
