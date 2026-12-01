#!/bin/sh
# usage: sweep.sh OUT "K m L seeds" ...   (appends one JSON line per run)
out=$1; shift
for a in "$@"; do python3 opt2.py $a 2>/dev/null >> $out; done
