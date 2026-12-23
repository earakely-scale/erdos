#!/bin/sh
# REACHDENSE5 (P9v): full Bose scan at q=388961 through marks y_1, y_3; four slices in parallel; writes bosescan.log.
# Usage: sh run_bosescan.sh      (about 26 min wall on 4 idle cores)
# Slices are i-ranges [0,98304) [98304,196608) [196608,294912) [294912,388961) (chunk boundaries are multiples
# of 4096).  Any chunk line of bosescan.log is reproduced by: ./bosescan 388961 1 3 I0 I1 <the eight marks>.
set -e
Y="1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642"
gcc -O2 -std=c99 -Wall -o bosescan bosescan.c
./bosescan 388961 1 3 0 98304 $Y > bosescan.s0.tmp &
./bosescan 388961 1 3 98304 196608 $Y > bosescan.s1.tmp &
./bosescan 388961 1 3 196608 294912 $Y > bosescan.s2.tmp &
./bosescan 388961 1 3 294912 388961 $Y > bosescan.s3.tmp &
wait
head -2 bosescan.s0.tmp > bosescan.log
for k in 0 1 2 3; do grep -E '^(chunk|WITNESS|slice)' bosescan.s$k.tmp >> bosescan.log; rm bosescan.s$k.tmp; done
rm -f bosescan
