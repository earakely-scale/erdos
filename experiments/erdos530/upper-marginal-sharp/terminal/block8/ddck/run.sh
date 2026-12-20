#!/bin/sh
# One bounded DD sub-block on red41.json (31/46, atom 41/56 after the five CHAIN_LEMMA_M3B steps).
# Usage: ddck/run.sh N   -- resumes ddck/red41.json.gz, processes N more positive rays (deterministic; may stop
# inside a row), saves the checkpoint. Appends "## P<N>" and the output to ddck/red41.log; GNU time -v to ddck/red41.time.
# A rerun of the same sequence of N's from scratch gives byte-identical checkpoints (sha256 in the log).
cd "$(dirname "$0")/.." || exit 1
echo "## run.sh $1" >> ddck/red41.log
echo "## run.sh $1" >> ddck/red41.time
/usr/bin/time -v -a -o ddck/red41.time timeout 900 python3 -B dd_ckpt.py red41.json 0 ddck/red41.json.gz "P$1" >> ddck/red41.log
