#!/usr/bin/env bash
set -euo pipefail

project_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "${project_dir}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

scripts/apply-dependency-patches.sh
scripts/lake.sh build \
  UniformTuran.StrongRegularity.RegularityConstruction \
  UniformTuran.Regularity.PartiteEmbedding \
  UniformTuran.Regularity.AddressCounting \
  UniformTuran.Probability.MomentBounds \
  DensityHalesJewett.Main
scripts/lake.sh env lean Checks/UpstreamDependencies.lean
