#!/bin/sh
# A contributor's quick first check, run as `scripts/check.sh --changed [BASE]`: it builds only what the change needs
# and runs scripts/check.sh's gates on that. Review still runs the full scripts/check.sh, which builds everything.
#
# BASE defaults to the merge base with origin/main (or HEAD). The change is every file that differs from BASE in the
# working tree, committed or not, plus new untracked files.
# 1. Each changed module under ErdosSwarm/ (other than ErdosSwarm/Results.lean) must be imported by ErdosSwarm.lean or
#    another ErdosSwarm module, and every `import ErdosSwarm.…` line in ErdosSwarm.lean must name an existing file.
# 2. `lake build` of just those modules, i.e. their import closure; Mathlib comes from `lake exe cache get`.
# 3. Each changed module elaborates with `-DwarningAsError=true` without output (what starter criteria ask).
# 4. If ErdosSwarm/Results.lean changed: the type_of% line test on the whole file, then the theorems the change adds
#    are elaborated against the changed modules and run through scripts/TypeOfCheck.lean.
# 5. scripts/AxiomCheck.lean's audit, with `import ErdosSwarm` replaced by the changed modules (so it covers every
#    constant under ErdosSwarm in their import closure) and the added Results theorems.
# Fixtures that import the root `ErdosSwarm` need the whole library, so they are listed, not run.
set -eu
cd "$(dirname "$0")/.."
base=${1:-}
if [ -z "$base" ]; then
  if git rev-parse -q --verify origin/main >/dev/null; then base=$(git merge-base HEAD origin/main); else base=HEAD; fi
fi
git rev-parse -q --verify "$base^{commit}" >/dev/null || { echo "check.sh --changed: unknown base '$base'" >&2; exit 2; }
tmp=.lake/check-changed
rm -rf "$tmp"
mkdir -p "$tmp"
{ git diff --name-only --diff-filter=d "$base" --; git ls-files --others --exclude-standard; } | sort -u >"$tmp/files"
mods=$(grep -E '^ErdosSwarm/.+\.lean$' "$tmp/files" | grep -vx 'ErdosSwarm/Results.lean' | sed 's,\.lean$,,; s,/,.,g' || true)
results_changed=$(grep -qx 'ErdosSwarm/Results.lean' "$tmp/files" && echo yes || echo no)
fixtures=$(grep -E '\.lean$' "$tmp/files" | grep -vE '^(ErdosSwarm/|ErdosSwarm\.lean$|scripts/)' || true)
echo "check.sh --changed: against $(git rev-parse --short "$base"); review runs the full scripts/check.sh."
echo "changed modules: $(echo ${mods:-none})"

# 1. Reachability from the root, and no dangling root imports.
fail=0
for m in $mods; do
  if ! grep -qx "import $m" ErdosSwarm.lean && ! grep -rqx --include='*.lean' "import $m" ErdosSwarm; then
    echo "$m is not imported by ErdosSwarm.lean or any ErdosSwarm module, so the full check would skip it" >&2
    fail=1
  fi
done
for m in $(sed -n 's/^import \(ErdosSwarm\..*\)$/\1/p' ErdosSwarm.lean); do
  f=$(echo "$m" | sed 's,\.,/,g').lean
  [ -f "$f" ] || { echo "ErdosSwarm.lean imports $m, but $f does not exist" >&2; fail=1; }
done
[ "$fail" = 0 ] || exit 1

# 4 (setup). The theorems the change adds to Results.lean (blank-line separated blocks not in BASE), and its new imports.
res_imports=
if [ "$results_changed" = yes ]; then
  bad=$(grep -nE '^[[:space:]]*(theorem|lemma)[[:space:]]' ErdosSwarm/Results.lean | grep -vE ': (¬ \()?type_of% @' || true)
  if [ -n "$bad" ]; then
    echo "These results don't take their statement from Formal Conjectures with type_of% @...:" >&2
    echo "$bad" >&2
    exit 1
  fi
  git show "$base:ErdosSwarm/Results.lean" >"$tmp/Results.base" 2>/dev/null || : >"$tmp/Results.base"
  awk 'BEGIN { RS = "" } { sub(/\nend ErdosSwarm\.Results[ \t]*$/, "") }
    NR == FNR { old[$0] = 1; next } /(^|\n)(theorem|lemma) / && !($0 in old) { print; print "" }' \
    "$tmp/Results.base" ErdosSwarm/Results.lean >"$tmp/added"
  sed -n 's/^import //p' "$tmp/Results.base" >"$tmp/Results.base.imports"
  res_imports=$(sed -n 's/^import //p' ErdosSwarm/Results.lean | grep -vxF -f "$tmp/Results.base.imports" || true)
fi
imports=$(printf '%s\n' $mods $res_imports | sort -u | sed '/^$/d')

# 2. Build the changed modules and everything they import, nothing else.
if [ -n "$imports" ]; then
  # shellcheck disable=SC2086
  lake build $imports
fi

# 3. Strict elaboration of each changed module: no warnings, no output.
for m in $mods; do
  f=$(echo "$m" | sed 's,\.,/,g').lean
  out=$(lake env lean -DwarningAsError=true "$f" 2>&1) || true
  if [ -n "$out" ]; then
    echo "lake env lean -DwarningAsError=true $f printed:" >&2
    echo "$out" >&2
    exit 1
  fi
done

# 4. type_of% resolution for the added Results theorems.
if [ "$results_changed" = yes ] && [ -s "$tmp/added" ]; then
  {
    for m in $imports; do echo "import $m"; done
    echo
    echo "namespace ErdosSwarm.Results"
    echo
    cat "$tmp/added"
    echo "end ErdosSwarm.Results"
  } >"$tmp/Results.lean"
  if ! lake env lean --run scripts/TypeOfCheck.lean "$tmp/Results.lean"; then
    echo "(The added Results theorems were elaborated with only this change's modules imported. If one uses a module" >&2
    echo " the change didn't touch, add that import to the change or run the full scripts/check.sh.)" >&2
    exit 1
  fi
fi

# 5. The axiom audit over the changed modules' closure and the added Results theorems.
if [ -n "$imports" ]; then
  grep -qx 'import ErdosSwarm' scripts/AxiomCheck.lean || { echo "scripts/AxiomCheck.lean lost its root import" >&2; exit 1; }
  {
    for m in $imports; do echo "import $m"; done
    sed -n '/^import /{/^import ErdosSwarm$/!p;}' scripts/AxiomCheck.lean
    sed -n '/^import /d; p; /^-\/$/q' scripts/AxiomCheck.lean
    if [ "$results_changed" = yes ] && [ -s "$tmp/added" ]; then
      printf '\nnamespace ErdosSwarm.Results\n\n'
      cat "$tmp/added"
      printf 'end ErdosSwarm.Results\n'
    fi
    sed '1,/^-\/$/d' scripts/AxiomCheck.lean
  } >"$tmp/AxiomCheck.lean"
  lake env lean "$tmp/AxiomCheck.lean"
fi

if [ -n "$fixtures" ]; then
  echo "Not run here (a fixture importing ErdosSwarm needs the full build): $(echo $fixtures)"
  echo "After a full build: lake env lean -DwarningAsError=true <fixture> should print nothing."
fi
echo "check.sh --changed passed. The reviewer still runs the full scripts/check.sh."
