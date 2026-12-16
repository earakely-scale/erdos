#!/bin/sh
# What a reviewer runs before accepting a change: the build, the house style, and the axioms.
set -eu
cd "$(dirname "$0")/.."
if [ "${1:-}" != "--changed" ]; then
  # The change is everything that differs from BASE: ERDOS_BASE, else the merge base with origin/main, the accepted head
  # in a swarm checkout, named in full so that no tag or branch of that name stands in for it. Without one the check
  # stops, since a change compared with itself touches nothing, and the kernel replay below would replay nothing.
  if [ -n "${ERDOS_BASE:-}" ]; then
    base=$(git rev-parse -q --verify "$ERDOS_BASE^{commit}") || { echo "ERDOS_BASE=$ERDOS_BASE names no commit" >&2; exit 1; }
  elif git rev-parse -q --verify refs/remotes/origin/main >/dev/null; then
    base=$(git merge-base HEAD refs/remotes/origin/main) || {
      echo "HEAD and origin/main have no common commit (unrelated or shallow history): set ERDOS_BASE to the accepted head" >&2
      exit 1
    }
  else
    echo "origin/main doesn't resolve, so the change has no base: fetch the accepted head" \
      "(git fetch origin main:refs/remotes/origin/main) or set ERDOS_BASE to it" >&2
    exit 1
  fi
  # Before anything runs what the change builds with: it may not touch the check or the build's setup, or it could loosen
  # the check it is checked by. A change to this file can delete this step, so a reviewer also runs the check as the
  # accepted head has it (README, What counts as done). ERDOS_ALLOW_CHECK_CHANGE=1 lets such a change through, for a
  # review that is of the check itself.
  setup='scripts lakefile.lean lakefile.toml lake-manifest.json lean-toolchain'
  # shellcheck disable=SC2086
  touched=$({ git diff --name-only "$base" -- $setup; git ls-files --others --exclude-standard -- $setup; } | sort -u)
  if [ -n "$touched" ]; then
    if [ "${ERDOS_ALLOW_CHECK_CHANGE:-}" != 1 ]; then
      echo "The change touches the check or the build's setup, which only a change reviewed as a change to the check may:" >&2
      echo "$touched" >&2
      echo "(a reviewer whose task is about the check sets ERDOS_ALLOW_CHECK_CHANGE=1 and reads these by hand)" >&2
      exit 1
    fi
    echo "ERDOS_ALLOW_CHECK_CHANGE=1: the change touches $(echo $touched), which the check doesn't cover"
  fi
fi
# A fresh checkout can reuse dependencies already built elsewhere on the machine instead of rebuilding them.
if [ ! -e .lake/packages ] && [ -n "${ERDOS_LAKE_PACKAGES:-}" ] && [ -d "$ERDOS_LAKE_PACKAGES" ]; then
  mkdir -p .lake && ln -s "$ERDOS_LAKE_PACKAGES" .lake/packages
fi
# A linked dependency directory already has build artifacts.
if [ ! -L .lake/packages ] || [ ! -d .lake/packages ]; then
  lake exe cache get >/dev/null 2>&1 || true
fi
# `scripts/check.sh --changed [BASE]`: a contributor's quick first check of only what the change touches
# (scripts/check-changed.sh). Review runs the full check below.
if [ "${1:-}" = "--changed" ]; then
  exec sh scripts/check-changed.sh "${2:-}"
fi
# Before building: no swarm source may turn the kernel or the sorry warning off, run code each time the library is
# imported (which TypeOfCheck below does), or run commands at build time. A tripwire, not a boundary: an `elab` (as the
# LRAT readers use) can do all of these without the words. OleanCheck is what refuses an initializer however it was
# attached, and the kernel replay after it is what catches an unchecked declaration.
runs=$(grep -rnE --include='*.lean' \
  '#eval|run_cmd|run_elab|run_meta|run_tac|skipKernelTC|addDeclWithoutChecking|warn\.sorry|implemented_by|@\[extern|\b(builtin_)?initialize\b' \
  ErdosSwarm.lean ErdosSwarm || true)
# `initialize` is short for the `init` attribute, which can also be written out (`@[init f] def …`, `attribute [init f]
# g`), so the word `init` is refused as well, but for a named argument `(init := …)`.
inits=$(grep -rnE --include='*.lean' '\b(builtin_)?init\b' ErdosSwarm.lean ErdosSwarm |
  sed -E 's/\((builtin_)?init[[:space:]]*:=//g' | grep -E '^[^:]*:[0-9]+:.*\b(builtin_)?init\b' || true)
runs=$(printf '%s\n%s\n' "$runs" "$inits" | sed '/^$/d')
if [ -n "$runs" ]; then
  echo "Swarm sources may not turn off the kernel or the sorry warning, or run code at import or build time:" >&2
  echo "$runs" >&2
  exit 1
fi
# Lean reports a `sorry` as a warning, so the build passes with one: fail on its warning (the axiom check below fails on
# it too, by module). Lake replays the warnings of modules it doesn't rebuild, so a second run sees them as well.
log=.lake/check-build.log
mkdir -p .lake
# `set -e` ends the group at a failed `lake build`, before any `echo $?`, so the status is taken with `||` and a status
# left by an earlier run is removed first: a missing status is a failed build.
rm -f "$log.status"
{ status=0; lake build 2>&1 || status=$?; echo "$status" >"$log.status"; } | tee "$log"
status=$(cat "$log.status" 2>/dev/null || echo 1)
[ "$status" = 0 ] || exit "$status"
sorried=$(grep -E "declaration uses .sorry." "$log" || true)
if [ -n "$sorried" ]; then
  echo "The build reports a sorry:" >&2
  echo "$sorried" >&2
  exit 1
fi
# Every claimed result's statement must be an upstream statement taken with type_of%, so it can't drift.
# A proof states `type_of% @X`; a disproof states its negation, `¬ (type_of% @X)`.
bad=$(grep -nE '^[[:space:]]*(theorem|lemma)[[:space:]]' ErdosSwarm/Results.lean | grep -vE ': (¬ \()?type_of% @' || true)
if [ -n "$bad" ]; then
  echo "These results don't take their statement from Formal Conjectures with type_of% @...:" >&2
  echo "$bad" >&2
  exit 1
fi
# What decides is OleanCheck and the kernel replay after it: they read the build's .olean files in processes where no
# swarm code runs (no initializer, no elaborator). OleanCheck checks the axioms of every swarm constant, and that each
# result's statement is exactly its upstream constant's, from the problem its name gives. Both run before TypeOfCheck,
# which does run swarm code, so the only swarm code that runs before them is the build's. That may still have rewritten
# the files they read, OleanCheck.lean included: only a build that can write nothing else closes that.
lake env lean --run scripts/OleanCheck.lean
# The kernel replays declarations from the build's .olean files with leanchecker, so a declaration that reached the
# environment without the kernel's check (`debug.skipKernelTC`, or meta code adding it directly) fails here even though
# OleanCheck, which trusts the environment, passes it. It replays the modules the change touches against BASE and every
# swarm module that imports one of them, since a changed elaborator can change how its importers elaborate. Every
# earlier change was replayed the same way when it was accepted. ERDOS_KERNEL_REPLAY=all replays every module instead
# (a one-off: hours). leanchecker replays all the modules it is given at once, each in a task that imports its own copy
# of the environment (one module peaked at 6.5 GB on this library, six at 26 GB), so it gets ERDOS_REPLAY_BATCH modules
# at a time: by default one for every 5 GB of memory beyond 2 GB, from one to four.
if [ "${ERDOS_KERNEL_REPLAY:-changed}" = all ]; then
  replay=$(find ErdosSwarm -name '*.lean' | sed 's,\.lean$,,; s,/,.,g' | sort)
else
  mkdir -p .lake/check-replay
  # "imported importer" for every swarm import, then the change's modules and their importers, transitively.
  find ErdosSwarm -name '*.lean' | sort | xargs awk 'FNR == 1 { m = FILENAME; sub(/\.lean$/, "", m); gsub("/", ".", m) }
    /^import ErdosSwarm\./ { print $2, m }' >.lake/check-replay/edges
  { git diff --name-only --diff-filter=d "$base" --; git ls-files --others --exclude-standard; } |
    grep -E '^ErdosSwarm/.+\.lean$' | sed 's,\.lean$,,; s,/,.,g' | sort -u >.lake/check-replay/changed || true
  replay=$(awk 'NR == FNR { users[$1] = users[$1] " " $2; next }
    !($0 in seen) { seen[$0] = 1; q[n++] = $0 }
    END { for (i = 0; i < n; i++) { k = split(users[q[i]], u, " "); for (j = 1; j <= k; j++) if (!(u[j] in seen)) { seen[u[j]] = 1; q[n++] = u[j] } }
          for (i = 0; i < n; i++) print q[i] }' .lake/check-replay/edges .lake/check-replay/changed | sort)
fi
if [ -z "$replay" ]; then
  echo "leanchecker: no swarm module differs from $(git rev-parse --short "$base"), so none is replayed"
else
  batch=${ERDOS_REPLAY_BATCH:-}
  if [ -n "$batch" ]; then
    case $batch in *[!0-9]*) batch=0 ;; esac
    [ "$batch" -ge 1 ] || { echo "ERDOS_REPLAY_BATCH=$ERDOS_REPLAY_BATCH is not a positive whole number" >&2; exit 1; }
    why="ERDOS_REPLAY_BATCH"
  else
    # GB available: MemAvailable on Linux, the machine's memory on macOS.
    mem=$(awk '/^MemAvailable:/ { print int($2 / 1048576) }' /proc/meminfo 2>/dev/null ||
      sysctl -n hw.memsize 2>/dev/null | awk '{ print int($1 / 1073741824) }' || true)
    batch=$(( (${mem:-0} - 2) / 5 ))
    [ "$batch" -ge 1 ] || batch=1
    [ "$batch" -le 4 ] || batch=4
    why="${mem:-no} GB of memory found; ERDOS_REPLAY_BATCH sets it"
  fi
  n=$(echo $replay | wc -w | tr -d ' ')
  echo "leanchecker: replaying $n module(s) against $(git rev-parse --short "$base"), $batch at a time ($why)"
  # shellcheck disable=SC2086
  printf '%s\n' $replay | xargs -n "$batch" lake env leanchecker
  echo "leanchecker: the kernel accepts every declaration in $n module(s) (ERDOS_KERNEL_REPLAY=${ERDOS_KERNEL_REPLAY:-changed})"
fi
# Last, TypeOfCheck elaborates Results.lean for exact messages: each X must elaborate to an upstream constant, not a swarm
# lemma that shadows it inside ErdosSwarm.Results, the problem number in the result's name must be X's, and Results.lean
# may declare nothing but such theorems inside `namespace ErdosSwarm.Results` (no `_root_`, `example`, `private`,
# `#eval`, `set_option`, ...). Swarm code runs inside it (initializers of the modules it imports, and elaborators), which
# could end it early with status 0, so it comes after every step that decides.
lake env lean --run scripts/TypeOfCheck.lean
