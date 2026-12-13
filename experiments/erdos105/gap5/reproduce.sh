#!/bin/sh
# Quick reproduction of the checks in README.md (about 2 minutes on one core; the long runs are listed there).
# Builds search.c into a temporary directory and compares each run's combined output with the committed log.
set -e
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
gcc -O2 -o "$tmp/search" "$here/search.c"
S="$tmp/search"
L="$here/logs"
same() { # name, command...
  name=$1; shift
  "$@" > "$tmp/out" 2>&1
  if cmp -s "$tmp/out" "$L/$name.log"; then echo "same as logs/$name.log"; else echo "DIFFERS from logs/$name.log"; exit 1; fi
}
echo "(a) positive control: a 10/6 on the height <= 2 pool"
same control_h2_10_6 "$S" 1 10 6 1 2
python3 -I "$here/verify.py" 6 "$L/control_h2_10_6.log" | tail -n 1
echo "(b) orbit sanity: height <= 1, 9/6, raw vs reduced"
same h1_9_6_nosym env NOSYM=1 "$S" 1 9 6 100000 1
same h1_9_6 "$S" 1 9 6 100000 1
python3 -I "$here/orbits.py" "$L/h1_9_6_nosym.log" "$L/h1_9_6.log"
echo "(c) exhaustive negative runs (gap 5)"
for p in "8 3" "9 4" "10 5" "11 6" "12 7" "13 8" "14 9"; do
  set -- $p
  same "h1_$1_$2" "$S" 1 "$1" "$2" 100000 1
done
for p in "8 3" "9 4" "10 5"; do
  set -- $p
  same "h2_$1_$2" "$S" 1 "$1" "$2" 100000 2
done
same h2_11_6_w0 env W=2 WID=0 "$S" 1 11 6 100000 2
same h2_11_6_w1 env W=2 WID=1 "$S" 1 11 6 100000 2
tail -qn 1 "$L/h2_11_6_w0.log" "$L/h2_11_6_w1.log"
echo "closure test"
for h in h1 h2; do
  if [ $h = h1 ]; then src=h1_10_6; else src=control_h2_10_6; fi
  python3 -I "$here/closure.py" "$(grep -m1 FOUND "$L/$src.log")" > "$tmp/cl"
  if cmp -s "$tmp/cl" "$L/closure_$h.log"; then echo "same as logs/closure_$h.log"; else echo "DIFFERS from logs/closure_$h.log"; exit 1; fi
done
echo "all quick checks reproduced"
