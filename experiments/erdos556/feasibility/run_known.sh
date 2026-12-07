#!/bin/sh
# Known values: R3(C4)=11, R3(C5)=17, R3(C6)=12, R3(C7)=25, R3(C8)=16.
# Usage: sh run_known.sh <n> <R> [extra cegar.py options]; logs in logs/.
n=$1; R=$2; shift 2
m=$((R-1))
mkdir -p logs cnf
python3 -B cegar.py $n $m --maxdeg --lex --stop-sat "$@" > logs/n${n}_m${m}.log 2>&1
python3 -B cegar.py $n $R --maxdeg --lex --keep cnf "$@" > logs/n${n}_m${R}.log 2>&1
