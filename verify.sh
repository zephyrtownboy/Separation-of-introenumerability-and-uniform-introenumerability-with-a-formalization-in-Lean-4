#!/usr/bin/env bash
set -euo pipefail

# Verify from an existing pinned Mathlib checkout by setting MATHLIB_DIR.
# Otherwise use this Lake project's dependency environment (after setup).
package_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
project_dir=${MATHLIB_DIR:-$package_dir}
lean_bin=${LEAN_BIN:-$(command -v lean)}
lake_bin=${LAKE_BIN:-$(dirname -- "$lean_bin")/lake}
if [[ -n ${MATHLIB_DIR:-} ]]; then
  pinned_mathlib=$(sed -n 's/.*mathlib4\.git" @ "\([a-f0-9]*\)".*/\1/p' "$package_dir/lakefile.lean")
  actual_commit=$(git -C "$project_dir" rev-parse HEAD)
  if [[ -z "$pinned_mathlib" || "$actual_commit" != "$pinned_mathlib" ]]; then
    echo "The Mathlib checkout does not match lakefile.lean." >&2
    exit 1
  fi
fi

build_dir=$(mktemp -d "${TMPDIR:-/tmp}/enumeration-research-lean.XXXXXX")
trap 'rm -rf -- "$build_dir"' EXIT
mkdir -p "$build_dir/Research"

cd -- "$project_dir"
mathlib_path=$("$lake_bin" env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$mathlib_path"

printf 'Checking local proofs in a fresh output directory.\n'
modules=(
  EnumerationOperators
  ComputableLists
  Composition
  EnumerationPresentation
  CountableOperators
  Introenumerability
  SeparationBase
  SeparationTables
  SeparationBasics
  SeparationCopy
  SeparationGrowth
  SeparationRequirements
  SeparationSchedule
  SeparationLimit
  SeparationDiagonal
  Separation
  SeparationClosure
)
for module in "${modules[@]}"; do
  printf '\nChecking Research/%s.lean\n' "$module"
  "$lean_bin" --root="$package_dir" -DwarningAsError=true -o "$build_dir/Research/$module.olean" \
    "$package_dir/Research/$module.lean"
done
printf '\nChecking Research.lean aggregate imports with --trust=0\n'
"$lean_bin" --trust=0 --root="$package_dir" -DwarningAsError=true -o "$build_dir/Research.olean" \
  "$package_dir/Research.lean"
printf '\nPASS: all %s source modules checked from fresh local proof outputs.\n' "${#modules[@]}"

printf '\nChecking the standalone file with --trust=0 and no local build path\n'
LEAN_PATH="$mathlib_path" "$lean_bin" --trust=0 -DwarningAsError=true \
  "$package_dir/IntroenumerableDegree.lean"
printf '\nPASS: standalone proof checked using only Mathlib imports.\n'
