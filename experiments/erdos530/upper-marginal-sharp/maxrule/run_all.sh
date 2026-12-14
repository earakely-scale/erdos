#!/usr/bin/env bash
# Reruns every check of ../NOTES.md and writes logs/<name>.log. Needs python3 with numpy and scipy, and
# `cadical` on PATH for the SAT census (it ships with the Lean toolchain: ~/.elan/... or /opt/lean/*/bin).
# Total a few minutes on one core.
set -u
cd "$(dirname "$0")"; mkdir -p logs
run() { local name=$1; shift; local t0=$(date +%s); timeout 900 python3 "$@" > logs/$name.log 2>&1; echo "[$name] rc=$? $(( $(date +%s) - t0 ))s: python3 $*" | tee -a logs/$name.log; }
run greedy_check   greedy_check.py
run stab_lp        stab_lp.py
run lemmaC         lemmaC.py
run c5             c5.py
run ec_sat         ec_sat.py 5
run ec_c4free5     ec_c4free.py 5
run ec_c4free6     ec_c4free.py 6
run ec_cycles      ec_cycles.py
run blowup_check   blowup_check.py
run maxrule_lp     maxrule_lp.py 5 8 1
run climb_obstr    climb_obstr.py 1 12 300
run climb_rand6    climb_rand.py 6 25 3 150 1
run climb_rand7    climb_rand.py 7 8 3 150 2
run climb_special  climb_special.py 1 6 250 W5 prism C5C4 C7chord C7bar petersen
run induct_test    induct_test.py 1 30 6
run induct_any     induct_any.py 1 41 6
run l2greedy       l2greedy.py 1 40
run patch_test     patch_test.py 1 60 5 max 1
run patch_order    patch_order.py 1 30 5
run conf_repair    conf_repair.py 1 10 0 C4 C6 K23 C4+pend g5c g5d g5e C5
run conf_climb_a   conf_climb.py 3 4 400 C4 C5 K23 C4+pend g5c g5d g5e
run conf_climb_b   conf_climb.py 5 3 150 C6 K24 K33 C6chord prism
run conf_climb_K   conf_climb.py 6 4 300 K3 K4 K5 K6
run conf_climb_c   conf_climb.py 7 2 60 K34 C7 C5C4
