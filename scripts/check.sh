#!/bin/sh
# What a reviewer runs before accepting a change: the build, the house style, and the axioms.
set -eu
cd "$(dirname "$0")/.."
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
lake build
# Every claimed result's statement must be an upstream statement taken with type_of%, so it can't drift.
# A proof states `type_of% @X`; a disproof states its negation, `¬ (type_of% @X)`.
bad=$(grep -nE '^[[:space:]]*(theorem|lemma)[[:space:]]' ErdosSwarm/Results.lean | grep -vE ': (¬ \()?type_of% @' || true)
if [ -n "$bad" ]; then
  echo "These results don't take their statement from Formal Conjectures with type_of% @...:" >&2
  echo "$bad" >&2
  exit 1
fi
# ...and X must elaborate to an upstream constant, not a swarm lemma that shadows it inside ErdosSwarm.Results.
lake env lean --run scripts/TypeOfCheck.lean
lake env lean scripts/AxiomCheck.lean
