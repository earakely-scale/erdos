#!/bin/sh
# Reproduction of upper-local-slope (see NOTES.md). About two minutes on one core.
set -e
export OPENBLAS_NUM_THREADS=1
python3 -B avg_obstruction.py 1.25 80 > hole.log
python3 -B avg_obstruction.py 2 80 >> hole.log
python3 -B avg_obstruction.py 3.3333333333333335 60 >> hole.log
for R in 1.0 1.25 1.5 2.0 2.5 3.3333333333333335; do
  python3 -B opt_adversary.py $R 24 > opt_R${R}_D24.log
done
python3 -B opt_adversary.py 1.25 48 > opt_R1.25_D48.log
for f in adv_R1.0_D24.npz adv_R1.25_D24.npz adv_R1.25_D48.npz adv_R1.5_D24.npz adv_R2.0_D24.npz \
         adv_R2.5_D24.npz adv_R3.3333333333333335_D24.npz; do
  python3 -B exact_ceiling.py $f
done > exact_ceiling.log
python3 -B shipped_check.py adv_R*.npz 2>/dev/null > shipped_check.log
python3 -B ceiling_limit.py > ceiling_limit.log
python3 -B ceiling_limit_cap.py > ceiling_limit_cap.log
# witnesses on a finer mesh of radii r = k/12 and r = 4, 5 (every R, Proposition 3)
cd mesh
for R in 1.0833333333333333 1.1666666666666667 1.3333333333333333 1.4166666666666667 \
         1.6666666666666667 1.8333333333333333 2.1666666666666665 2.3333333333333335 \
         2.6666666666666665 3.0 4.0 5.0; do
  python3 -B ../opt_adversary.py $R 24 > opt_R${R}_D24.log
done
cd ..
W="adv_R1.0_D24.npz adv_R1.25_D48.npz adv_R1.5_D24.npz adv_R2.0_D24.npz adv_R2.5_D24.npz \
   adv_R3.3333333333333335_D24.npz $(ls mesh/adv_R*_D24.npz | sort -V)"
python3 -B allr_obstruction.py $W > allr_obstruction.log
python3 -B allr_limit.py $W > allr_limit.log
