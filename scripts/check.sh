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
# The swarm's modules are the root ErdosSwarm.lean and every file under ErdosSwarm/. `lake build` builds the root and
# what it imports; the others (standalone modules, such as the */Plan.lean restatements that import the root) are
# built, audited and replayed by name as well. The edges are "imported importer" for every swarm import, the root's too.
# They are read from each file's header only, as Lean reads it: `module`, `prelude` and `[public] [meta] import [all] M`
# tokens, between blank space, `--` comments and nested `/- -/` comments. The first other token (a doc comment `/--` or
# `/-!` included) ends it, so an `import` line in a docstring or a later comment adds no edge.
mkdir -p .lake/check-replay
find ErdosSwarm.lean ErdosSwarm -name '*.lean' | sort >.lake/check-replay/files
sed 's,\.lean$,,; s,/,.,g' .lake/check-replay/files >.lake/check-replay/modules
xargs awk 'FNR == 1 { m = FILENAME; sub(/\.lean$/, "", m); gsub("/", ".", m); h = 1; d = 0; st = 0 }
  !h { next }
  { s = $0; t = ""; i = 1; n = length(s)
    while (i <= n) {
      two = substr(s, i, 2)
      if (d > 0) { if (two == "-/") { d--; i += 2 } else if (two == "/-") { d++; i += 2 } else i++; continue }
      if (two == "--") break
      if (two == "/-") { c = substr(s, i + 2, 1); if (c == "!" || c == "-") { t = t " /-!"; break }; d = 1; i += 2; continue }
      t = t substr(s, i, 1); i++
    }
    k = split(t, w, /[ \t\r]+/)
    for (j = 1; j <= k && h; j++) {
      x = w[j]
      if (x == "") continue
      if (st) { if (x == "all") continue; if (x ~ /^ErdosSwarm(\.|$)/) print x, m; st = 0; continue }
      if (x == "import") st = 1
      else if (x != "module" && x != "prelude" && x != "public" && x != "meta") h = 0
    } }' <.lake/check-replay/files >.lake/check-replay/edges
standalone=$(awk 'NR == FNR { deps[$2] = deps[$2] " " $1; next } { all[n++] = $0 }
  END { q[0] = "ErdosSwarm"; seen[q[0]] = 1; m = 1
        for (i = 0; i < m; i++) { k = split(deps[q[i]], d, " "); for (j = 1; j <= k; j++) if (!(d[j] in seen)) { seen[d[j]] = 1; q[m++] = d[j] } }
        for (i = 0; i < n; i++) if (!(all[i] in seen)) print all[i] }' .lake/check-replay/edges .lake/check-replay/modules)
[ -z "$standalone" ] || echo "Standalone modules (not imported by the root), built and checked by name: $(echo $standalone)"
# The kernel replay at the end uses leanchecker, which takes each name as a prefix: `leanchecker M` replays M and every
# module under M, so `leanchecker ErdosSwarm` would replay the whole library at once. The root is therefore never passed
# to it, and may hold only imports, blank lines and its module docstring (a `/-!` line through a line that is just
# `-/`), which declare nothing; its importers are still replayed along the edges.
rootbad=$(awk 'c { if ($0 == "-/") c = 0; else if (index($0, "-/")) print NR ": " $0; next }
  /^\/-!/ { if (index(substr($0, 4), "-/")) print NR ": " $0; else c = 1; next }
  /^import [A-Za-z0-9_.]+[[:space:]]*$/ || /^[[:space:]]*$/ { next }
  { print NR ": " $0 }
  END { if (c) print "a docstring without its closing -/ line" }' ErdosSwarm.lean)
if [ -n "$rootbad" ]; then
  echo "ErdosSwarm.lean may hold only imports and its module docstring (leanchecker can't replay it alone):" >&2
  echo "$rootbad" >&2
  exit 1
fi
# Lean reports a `sorry` as a warning, so the build passes with one: fail on its warning (the axiom check below fails on
# it too, by module). Lake replays the warnings of modules it doesn't rebuild, so a second run sees them as well.
log=.lake/check-build.log
mkdir -p .lake
# `set -e` ends the group at a failed `lake build`, before any `echo $?`, so the status is taken with `||` and a status
# left by an earlier run is removed first: a missing status is a failed build.
rm -f "$log.status"
# shellcheck disable=SC2086
{ status=0; lake build ErdosSwarm $standalone 2>&1 || status=$?; echo "$status" >"$log.status"; } | tee "$log"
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
# OleanCheck imports the root, so the standalone modules are added to the import list of a copy of it, which fails
# unless that list is found exactly once.
olean=scripts/OleanCheck.lean
if [ -n "$standalone" ]; then
  olean=.lake/check-replay/OleanCheck.lean
  # shellcheck disable=SC2086
  awk -v extra="$(printf ', { module := `%s }' $standalone)" 'BEGIN { p = "#[{ module := `ErdosSwarm }" }
    (i = index($0, p "]")) { $0 = substr($0, 1, i - 1 + length(p)) extra substr($0, i + length(p)); k++ }
    { print }
    END { exit k != 1 }' scripts/OleanCheck.lean >"$olean" || {
    echo "scripts/OleanCheck.lean doesn't import the build as importModules #[{ module := \`ErdosSwarm }] exactly once" >&2
    exit 1
  }
fi
lake env lean --run "$olean"
# The kernel replays declarations from the build's .olean files with leanchecker, so a declaration that reached the
# environment without the kernel's check (`debug.skipKernelTC`, or meta code adding it directly) fails here even though
# OleanCheck, which trusts the environment, passes it. It replays the modules the change touches against BASE and every
# swarm module that imports one of them, since a changed elaborator can change how its importers elaborate. Every
# earlier change was replayed the same way when it was accepted. ERDOS_KERNEL_REPLAY=all replays every module instead
# (a one-off: hours). leanchecker replays all the modules it is given at once, each in a task that imports its own copy
# of the environment (one module peaked at 6.5 GB on this library, six at 26 GB), so it gets ERDOS_REPLAY_BATCH modules
# at a time: by default one for every 5 GB of memory beyond 2 GB, from one to four.
if [ "${ERDOS_KERNEL_REPLAY:-changed}" = all ]; then
  replay=$(cat .lake/check-replay/modules)
else
  # The change's modules (the root too), then their importers, transitively, along the edges above.
  { git diff --name-only --diff-filter=d "$base" --; git ls-files --others --exclude-standard; } |
    grep -E '^ErdosSwarm(/.+)?\.lean$' | sed 's,\.lean$,,; s,/,.,g' | sort -u >.lake/check-replay/changed || true
  replay=$(awk 'NR == FNR { users[$1] = users[$1] " " $2; next }
    !($0 in seen) { seen[$0] = 1; q[n++] = $0 }
    END { for (i = 0; i < n; i++) { k = split(users[q[i]], u, " "); for (j = 1; j <= k; j++) if (!(u[j] in seen)) { seen[u[j]] = 1; q[n++] = u[j] } }
          for (i = 0; i < n; i++) print q[i] }' .lake/check-replay/edges .lake/check-replay/changed | sort)
fi
# The root is left out (see the guard above), and the list is kept for the reviewer.
# shellcheck disable=SC2086
replay=$(printf '%s\n' $replay | grep -vx ErdosSwarm || true)
# shellcheck disable=SC2086
printf '%s\n' $replay >.lake/check-replay/replay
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
  echo "leanchecker: replaying $n module(s) against $(git rev-parse --short "$base"), $batch at a time ($why); the list is in .lake/check-replay/replay"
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
