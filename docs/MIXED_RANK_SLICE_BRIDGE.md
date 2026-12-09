# Mixed-rank slices to whole-host discrepancy

`MixedRankSliceBridge.lean` was compiled on 2026-12-08 under Lean 4.36.0,
with no local warnings. It adapts the exact sorted Fubini argument from the
uploaded survey's `Palettes/ConditionalSliceBridge.lean` to all positive
proper-face ranks at once.

## Exact interface

The theorem `completionDiscrepancy_of_centeredSums` assumes, for the actual
physical coloring `color : Finset (Fin n) → C`, the inequalities

```lean
∀ (k : ℕ) (A : Face (k + 1) (Fin r)) (hkr : k + 1 < r)
  (K : Finset (ProperCoordinate r)) (y : Outside A → Fin n)
  (R : OmissionTests k n),
  |centeredSum (RandomModel.colorLaw w hw) (activeFaces A y)
      (MixedRankSliceGeometry.sliceCompletion P w K A hkr y fallback R)
      color| ≤ ζ * (n : ℝ)^(k + 1)
```

Its conclusion is exactly `MixedRankCounting.CompletionDiscrepancy P S w
color ζ`, for every original test system `S`, every relation system, every
vertex-position permutation, every intermediate mask `K`, and every free
proper coordinate. In particular the conclusion uses actual physical-face
colors, rather than an independently supplied model or a density certificate.

The centered-sum inequalities are established by the separate actual-color
existence theorem in `MixedRankRandomSlices`. This module is the deterministic
conversion, so those inequalities remain visible premises here.

## Why rank one is included

In the original fixed-rank proof, ordering constraints were included in the
omission-test representation, which required rank at least two. Here the
increasing-order indicator is inside the bounded function concentrated at
each active coordinate. The omission tests represent only original test
relations. A free singleton coordinate is omitted by every such relation,
so the same representation applies with `k = 0`.

The proof first identifies the actual independent centered sum with the
sorted slice sum. Faces outside the active set contribute zero because the
merged tuple cannot be strictly increasing. Summing over the fixed outside
vertices then uses the existing exact sorted-slicing identity. The powers
combine as `n^(r-(k+1)) * n^(k+1) = n^r`, giving the desired error `ζ n^r`.

Every nonempty proper coordinate is explicitly represented with
`k = |A|-1`. Its positive cardinality and properness provide `k+1<r`; no
extra lower-rank assumption appears in the final theorem.

## Verification

The independent type and transitive-axiom output is in
`mixed-rank-slice-bridge-audit.txt`. Both the centered-sum identity and the
whole-host discrepancy theorem use only `propext`, `Classical.choice`, and
`Quot.sound`. This module introduces no `sorry`, `admit`, or mathematical axiom.

The local decidable-equality instance on `ProperCoordinate r` is explicitly
aligned with the imported conditional-averaging module. This is an elaboration
compatibility choice and does not alter any predicate, assumption, or conclusion.
