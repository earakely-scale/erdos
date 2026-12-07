#!/bin/sh
# Full encoding of one cube: sh full_cube.sh n m d0,d1,d2 timeout_s
# Base (lex + maxdeg) from cegar.py, every n-cycle clause from full_cycles.c, piped to cadical.
set -e
n=$1; m=$2; prof=$3; t=$4
dir=$(dirname "$0"); tmp=${TMPDIR:-/tmp}
gcc -O2 -o "$tmp/full_cycles" "$dir/full_cycles.c"
base="$tmp/base_${n}_${m}_$prof.cnf"
star=$(python3 -B "$dir/cegar.py" $n $m --maxdeg --lex --only $prof --dump-base "$base" | sed -n 2p |
       python3 -c 'import json,sys; print(json.loads(sys.stdin.read())["star"])')
start=$(date +%s)
"$tmp/full_cycles" $n $m "$base" $star | cadical -t $t - > "$tmp/cad_${n}_${m}_$prof.out" 2>&1 || true
end=$(date +%s)
grep -E "^s |c total process time|c maximum resident" "$tmp/cad_${n}_${m}_$prof.out" || true
echo "n=$n m=$m cube=$prof wall_s=$((end-start))"
