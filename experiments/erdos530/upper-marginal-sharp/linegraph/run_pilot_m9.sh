#!/bin/sh
# Replay of the H5:m9#1 = K5 - e pilot (t-d937dafe84); see ENUM.md, section "The nine-edge graph H5:m9#1: pilot".
# Usage: ./run_pilot_m9.sh STAGE [DIR]    (DIR: a scratch directory, default a new mktemp -d)
#   pilot     run the 300-orbit sample (resumable: rerun with the same DIR), report, export to DIR
#   resume    stop a 3-orbit run after one orbit, resume it, compare with an uninterrupted run
#   negative  lowered bound 19/10 on orbit 2693 (every class must fail, rc 1)
#   deletion  deletion check of the committed pilot witnesses against the accepted H5:m8#2 catalog,
#             then the corrupted-catalog negative control (rc 1)
# Each stage prints rc=... lines; compare with logs/m9_1_pilot*.log. The script exits 1 if any step's exit status
# differs from the expected one (0, or the stated expected status), else 0.
set -u
fail=0
# expect WANT GOT LABEL: print "LABEL rc=GOT" and record a mismatch
expect() {
    if [ "$2" = "$1" ]; then echo "$3 rc=$2"; else echo "$3 rc=$2 UNEXPECTED (expected $1)"; fail=1; fi
}
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
STAGE=${1:?stage: pilot, resume, negative or deletion}
DIR=${2:-$(mktemp -d)}
W=${WORKERS:-4}
case "$STAGE" in
pilot)
    python3 -B pilot_m9.py run "$DIR/pilot" --seed 530 --count 300 --workers "$W"; expect 0 $? run
    python3 -B pilot_m9.py report "$DIR/pilot"; expect 0 $? report
    python3 -B pilot_m9.py export "$DIR/pilot" "$DIR/m9_1_pilot_orbits.tsv" "$DIR/m9_1_pilot_witnesses.jsonl.gz"
    expect 0 $? export
    # Class counts, verdicts, cuts and table digests must agree with the committed table (CPU columns differ).
    python3 -I - "$DIR/m9_1_pilot_orbits.tsv" logs/m9_1_pilot_orbits.tsv <<'PY'
import sys
rows = []
for path in sys.argv[1:]:
    lines = [l.rstrip("\n").split("\t") for l in open(path) if not l.startswith("#")]
    head = lines[0]
    keep = [head.index(k) for k in ("orbit", "classes", "labelled", "certified", "failed", "max_depth", "cuts",
                                     "tables_sha256")]
    rows.append([[r[i] for i in keep] for r in lines[1:]])
assert rows[0] == rows[1], "per-orbit results differ from logs/m9_1_pilot_orbits.tsv"
print(f"replayed table equals logs/m9_1_pilot_orbits.tsv on {len(rows[0])} orbits (CPU and checker columns excluded)")
PY
    expect 0 $? compare
    ;;
resume)
    for d in A B; do rm -rf "${DIR:?}/$d"; done
    echo "\$ pilot_m9.py run A --ids 2693 2652 4969 --workers 1"
    python3 -B pilot_m9.py run "$DIR/A" --ids 2693 2652 4969 --workers 1; expect 0 $? "run A"
    echo "\$ pilot_m9.py run B --ids 2693 2652 4969 --workers 1 --stop-after 1"
    python3 -B pilot_m9.py run "$DIR/B" --ids 2693 2652 4969 --workers 1 --stop-after 1; expect 3 $? "run B (stopped)"
    echo "files in B after the stop: $(ls "$DIR/B" | tr '\n' ' ')"
    echo "\$ pilot_m9.py run B --ids 2693 2652 4969 --workers 1   # resume"
    python3 -B pilot_m9.py run "$DIR/B" --ids 2693 2652 4969 --workers 1; expect 0 $? "run B (resumed)"
    python3 -I - "$DIR/A" "$DIR/B" <<'PY'
import json, os, sys
a, b = sys.argv[1], sys.argv[2]
fa = sorted(f for f in os.listdir(a) if f.startswith("orbit_"))
fb = sorted(f for f in os.listdir(b) if f.startswith("orbit_"))
assert fa == fb, (fa, fb)
same = 0
for f in fa:
    x, y = (json.load(open(os.path.join(d, f))) for d in (a, b))
    for d in (x, y):
        d.pop("enum_cpu"), d.pop("cert_cpu")
    same += x == y
    print(f, "identical (CPU fields excluded)" if x == y else "DIFFERENT")
assert open(os.path.join(a, "sample.json")).read() == open(os.path.join(b, "sample.json")).read()
print("resume demo:", same, "/", len(fa), "orbit files identical; sample.json identical")
sys.exit(0 if same == len(fa) else 1)
PY
    expect 0 $? compare
    ;;
negative)
    rm -rf "${DIR:?}/neg"
    python3 -B pilot_m9.py run "$DIR/neg" --ids 2693 --bound 19/10 --workers 1; expect 1 $? "run (expected 1)"
    # A restart finds the saved orbit file and must still exit 1 (its failures count in the verdict).
    python3 -B pilot_m9.py run "$DIR/neg" --ids 2693 --bound 19/10 --workers 1; expect 1 $? "restart (expected 1)"
    python3 -I - "$DIR/neg/orbit_2693.json" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))
print(f"bound {r['bound']}: {r['failed']} of {r['classes']} classes fail; first witnesses:")
for f in r["failures"][:3]:
    print(" ", json.dumps(f))
sys.exit(0 if r["failed"] == r["classes"] > 0 else 1)
PY
    expect 0 $? "every class fails"
    ;;
deletion)
    rm -rf "${DIR:?}/unpacked" "${DIR:?}/del" "${DIR:?}/delneg"
    python3 -B deletion_m9.py maps; expect 0 $? maps
    python3 -B pilot_m9.py unpack logs/m9_1_pilot_witnesses.jsonl.gz "$DIR/unpacked"; expect 0 $? unpack
    python3 -B deletion_m9.py check "$DIR/unpacked" "$DIR/del" --workers "$W" > "$DIR/del.log"
    rc=$?
    grep -v '^orbit=' "$DIR/del.log"
    expect 0 $rc check
    python3 -B deletion_m9.py corrupt "$DIR/unpacked/orbit_2693.json" "$DIR/m8_2_corrupt.jsonl.gz"
    expect 0 $? corrupt
    python3 -B deletion_m9.py check "$DIR/unpacked" "$DIR/delneg" --ids 2693 --workers 1 \
        --m8-2 "$DIR/m8_2_corrupt.jsonl.gz"
    expect 1 $? "negative control (expected 1)"
    # Checkpoints are bound to the witness file and both catalogs: rerunning the good catalog in the same
    # directory must recheck orbit 2693 (not reuse the corrupted-catalog result) and pass.
    python3 -B deletion_m9.py check "$DIR/unpacked" "$DIR/delneg" --ids 2693 --workers 1
    expect 0 $? "same directory, accepted catalog (expected 0)"
    ;;
*)
    echo "unknown stage $STAGE" >&2
    exit 2
    ;;
esac
echo "stage $STAGE: $( [ $fail = 0 ] && echo 'all exit statuses as expected' || echo 'UNEXPECTED exit status' )"
exit $fail
