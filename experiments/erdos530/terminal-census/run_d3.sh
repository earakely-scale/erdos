#!/bin/sh
# Regenerate the D3 logs of t-f7dba97991 from this directory (CPython 3.12, standard library; about 6 min wall on 4 cores).
# M = 10000 runs one process per target; the parts concatenate in canonical order.
set -e
python3 -IB d3.py controls > d3_controls.log
for M in 1000 2000 4000; do python3 -IB d3.py canonical $M > d3_$M.jsonl; done
for t in singer bose greedy0 greedy1; do python3 -IB d3.py canonical 10000 --target $t > d3_10000_$t.part & done
wait
cat d3_10000_singer.part d3_10000_bose.part d3_10000_greedy0.part d3_10000_greedy1.part > d3_10000.jsonl
rm d3_10000_*.part
python3 -IB d3.py crosscheck d3_1000.jsonl census_1000.log d3_2000.jsonl census_2000.log \
    d3_4000.jsonl census_4000.log d3_10000.jsonl census_10000.log >> d3_controls.log
for M in 500 1000 2000; do python3 -IB d3.py reach reach_$M.jsonl; done > d3_reach.jsonl
python3 -IB d3.py adversarial adversarial_1000.jsonl adversarial_2000.jsonl adversarial_4000.jsonl \
    > d3_adversarial.jsonl 2>> d3_controls.log
python3 -IB d3.py table d3_1000.jsonl d3_2000.jsonl d3_4000.jsonl d3_10000.jsonl d3_reach.jsonl \
    d3_adversarial.jsonl > d3_table.md
