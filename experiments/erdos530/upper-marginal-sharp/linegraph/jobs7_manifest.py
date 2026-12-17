"""Per-job digests of enum_fast job files, so a partial rerun can be checked (ENUM7.md, Replay).

  python3 -B jobs7_manifest.py write JOBDIR > logs/jobs7_TAG.tsv
  python3 -B jobs7_manifest.py check JOBDIR logs/jobs7_TAG.tsv

A job file is {"job", "prefix", "leaves", "stats", "seconds"}; every leaf is [choice bits, integer witness].
Columns: job, number of leaves, sha256 (first 16 hex) of the sorted choice-bit lists, and of the whole file
without "seconds" (the only field that varies between runs). `check` compares every job file present in
JOBDIR (e.g. after a timeout stopped a fresh enum run) with its manifest row and exits 1 on any mismatch.
"""
import hashlib, json, pathlib, sys


def row(path):
    j = json.loads(path.read_text())
    codes = sorted(leaf[0] for leaf in j['leaves'])
    full = {k: j[k] for k in ('job', 'prefix', 'leaves', 'stats')}
    h = lambda x: hashlib.sha256(json.dumps(x, sort_keys=True, separators=(',', ':')).encode()).hexdigest()[:16]
    return str(j['job']), str(len(codes)), h(codes), h(full)


def main():
    mode, jobdir = sys.argv[1], pathlib.Path(sys.argv[2])
    files = sorted(jobdir.glob('job_*.json'))
    if mode == 'write':
        print('job\tleaves\tcodes_sha\tfile_sha')
        for f in files:
            print('\t'.join(row(f)))
        return 0
    assert mode == 'check'
    want = {}
    for line in pathlib.Path(sys.argv[3]).read_text().splitlines()[1:]:
        job, *rest = line.split('\t')
        want[job] = rest
    bad = 0
    for f in files:
        job, *got = row(f)
        ok = want.get(job) == got
        bad += not ok
        print(f'job {job} leaves {got[0]} {"MATCH" if ok else "MISMATCH " + str(want.get(job))}')
    print(f'{len(files) - bad}/{len(files)} job files match {sys.argv[3]}')
    return 1 if bad or not files else 0


if __name__ == '__main__':
    sys.exit(main())
