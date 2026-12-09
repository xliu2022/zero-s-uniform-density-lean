#!/usr/bin/env bash
set -euo pipefail

project_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
dependency_dir="${project_dir}/.lake/packages/uniformTuran"
patch_file="${project_dir}/patches/uniformTuran-lean4.36.patch"
expected_rev="8d5cee317e7b805956f8c64131c1c38ebb0ad344"

if [[ ! -d "${dependency_dir}/.git" ]]; then
  printf '%s\n' 'uniformTuran is missing. Run scripts/lake.sh update first.' >&2
  exit 1
fi

actual_rev="$(git -C "${dependency_dir}" rev-parse HEAD)"
if [[ "${actual_rev}" != "${expected_rev}" ]]; then
  printf 'Refusing to patch uniformTuran revision %s; expected %s.\n' \
    "${actual_rev}" "${expected_rev}" >&2
  exit 1
fi

if git -C "${dependency_dir}" apply --reverse --check "${patch_file}" 2>/dev/null; then
  printf '%s\n' 'uniformTuran Lean 4.36 compatibility patch is already applied.'
elif git -C "${dependency_dir}" apply --check "${patch_file}"; then
  git -C "${dependency_dir}" apply "${patch_file}"
  printf '%s\n' 'Applied uniformTuran Lean 4.36 compatibility patch.'
else
  printf '%s\n' 'The compatibility patch cannot be applied cleanly; inspect local dependency changes.' >&2
  exit 1
fi
