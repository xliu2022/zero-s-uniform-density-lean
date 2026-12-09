#!/usr/bin/env bash
set -euo pipefail

# Keep elaboration within modest-memory workspaces; callers can override this.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

project_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ -n "${GENERAL_UNIFORM_LEAN_BIN:-}" ]]; then
  export PATH="${GENERAL_UNIFORM_LEAN_BIN}:${PATH}"
elif [[ -x "${project_dir}/../lean_runtime/toolchain/bin/lake" ]]; then
  export PATH="${project_dir}/../lean_runtime/toolchain/bin:${PATH}"
fi

if ! command -v lake >/dev/null 2>&1; then
  printf '%s\n' 'Lake was not found. Install the pinned Lean toolchain, or set GENERAL_UNIFORM_LEAN_BIN.' >&2
  exit 127
fi

cd -- "${project_dir}"
if [[ "${1:-}" == "update" ]]; then
  lake "$@"
  "${project_dir}/scripts/apply-dependency-patches.sh"
else
  exec lake "$@"
fi
