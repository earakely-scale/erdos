#!/bin/sh
# Check cubes' LRAT certificates in Lean with Mathlib's `lrat_proof`
# (Mathlib.Tactic.Sat.FromLRAT), which builds an ordinary proof term that the kernel
# checks: `#print axioms` shows only propext, Classical.choice and Quot.sound.
#
# Usage (from anywhere): sh lean/mathlib_lrat.sh [n m d0,d1,d2|all [outdir]]
#   default: n = 4, m = 11, cube 10,0,0 (C4 / K11), outdir = $TMPDIR/erdos556_lrat
#   `all` checks every cube of K_m (one Lean file and theorem per cube).
# Steps: cegar.py (--full --lex --maxdeg) regenerates each cube's final CNF and cadical's
# textual LRAT proof, a Lean file per cube loads both with include_str, and
# `lake env lean` checks it at the repository root (the build's Mathlib must be
# available there, as after scripts/check.sh). Wall time and peak memory per cube come
# from /usr/bin/time -v. Everything is written to outdir; nothing in the Lean build changes.
set -e
n=${1:-4}; m=${2:-11}; prof=${3:-10,0,0}
here=$(cd "$(dirname "$0")" && pwd)
feas=$(dirname "$here")
root=$(cd "$feas/../../.." && pwd)
out=${4:-${TMPDIR:-/tmp}/erdos556_lrat}
mkdir -p "$out"
out=$(cd "$out" && pwd)

if [ "$prof" = all ]; then
  rm -f "$out"/n${n}_m${m}_*.cnf "$out"/n${n}_m${m}_*.lrat
  echo "== cegar.py $n $m --full --lex --maxdeg --keep $out --proof"
  python3 -B "$feas/cegar.py" "$n" "$m" --full --lex --maxdeg --keep "$out" --proof
  tags=$(cd "$out" && ls n${n}_m${m}_*.lrat | sed 's/\.lrat$//')
else
  tag=n${n}_m${m}_$(echo "$prof" | tr , -)
  rm -f "$out/$tag.cnf" "$out/$tag.lrat"
  echo "== cegar.py $n $m --full --lex --maxdeg --only $prof --keep $out --proof"
  python3 -B "$feas/cegar.py" "$n" "$m" --full --lex --maxdeg --only "$prof" --keep "$out" --proof
  tags=$tag
fi

fail=0; count=0; total_steps=0
for tag in $tags; do
  [ -s "$out/$tag.lrat" ] || { echo "$tag: no LRAT proof written (cube not UNSAT?)"; fail=1; continue; }
  steps=$(grep -cv ' d ' "$out/$tag.lrat" || true)
  dels=$(grep -c ' d ' "$out/$tag.lrat" || true)
  thm=cube_$(echo "$tag" | tr - _)
  cat > "$out/$tag.lean" <<EOF
import Mathlib.Tactic.Sat.FromLRAT

-- $tag: the CNF of this cube of cegar.py (--full --lex --maxdeg) is unsatisfiable,
-- checked from cadical's LRAT proof by the Lean kernel.
lrat_proof $thm
  (include_str "$tag.cnf")
  (include_str "$tag.lrat")

#print axioms $thm
EOF
  echo "== $tag: CNF $(head -1 "$out/$tag.cnf" | cut -d' ' -f3-4 | tr ' ' /) (vars/clauses)," \
       "LRAT $steps additions, $dels deletions, $(wc -c < "$out/$tag.lrat") bytes"
  rc=0
  (cd "$root" && /usr/bin/time -v lake env lean "$out/$tag.lean" > "$out/$tag.lean.out" 2> "$out/$tag.time") || rc=$?
  cat "$out/$tag.lean.out"
  grep -E "Elapsed \(wall|Maximum resident" "$out/$tag.time"
  echo "lean rc=$rc"
  [ "$rc" = 0 ] && grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$out/$tag.lean.out" || fail=1
  count=$((count + 1)); total_steps=$((total_steps + steps))
done
echo "checked $count cube(s), $total_steps LRAT addition steps in total; failures: $fail"
exit $fail
