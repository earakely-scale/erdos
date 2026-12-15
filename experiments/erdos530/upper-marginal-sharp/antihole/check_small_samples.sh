#!/usr/bin/env bash
# Compare each fresh C5 enumeration with the accepted five-cycle rule table.
set -euo pipefail
cd "$(dirname "$0")"
workdir=$(mktemp -d)
trap 'rm -rf -- "$workdir"' EXIT

check_c5() {
    local label=$1
    shift
    python3 -B enum_fast.py C5 "$workdir/$label.json" --jobs "$workdir/jobs-$label" "$@" |
        tee "$workdir/$label.log"
    grep -q '^generic max-a rules 120 up to dihedral symmetry of C5 12 time ' "$workdir/$label.log"
    cmp "$workdir/$label.json" ../cmax/logs/rules5.json
}

check_c5 default
for count in 0 1 2; do
    check_c5 "samples-$count" --samples "$count"
done
check_c5 empty-prefix --samples 0 --split 0
