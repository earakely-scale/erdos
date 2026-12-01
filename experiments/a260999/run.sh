#!/bin/sh
# run.sh START STEP END : one line per n, canonical-pruning depth 6
n=$1; while [ $n -le $3 ]; do ./zn_sidon $n $n 6; n=$((n+$2)); done
