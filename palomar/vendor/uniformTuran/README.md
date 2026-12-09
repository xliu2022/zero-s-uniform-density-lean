# UniformTuran dependency

This directory contains the mathematical library `UniformTuran.lean` and `UniformTuran/` from Xizhi Liu's [UniformTuran project at commit `8d5cee3`](https://github.com/xliu2022/uniform-turan-zero-density-lean/tree/8d5cee317e7b805956f8c64131c1c38ebb0ad344), distributed under the accompanying Apache-2.0 licence. Its regularity, counting and finite probability theorems are used by the proof of Theorem 1.1.

Two tactic edits adapt this source to Lean 4.36.0. `UniformTuran/Probability/FiniteProducts.lean` omits a trailing `rfl` after `simp only` closes the goal. `UniformTuran/Regularity/AddressCounting.lean` uses `ind` for the strong-induction case. Both edits are incorporated into the sources and are the exact changes recorded in the [original verification patch](../../../patches/uniformTuran-lean4.36.patch). The local Lake file selects the mathematical library and the same Mathlib commit as the submission.
