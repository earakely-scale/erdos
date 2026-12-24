"""REACHDENSE8 (P9ae): combine the (2,3) Bose-scan chunk lines of REACHDENSE7's bosescan_23.log and the new
slice logs bosescan_23_p8_*.log, check the row coverage and the per-chunk pair counts, and list every WITNESS line.

Usage (from upper-terminal-hperfect/):  python3 -I combine23.py bosescan_23.log bosescan_23_p8_49152.log ...
Checks: every chunk line has pairs = (q-1)*rows; chunk intervals are pairwise disjoint; prints their union as
maximal intervals and says whether it is [0,q).  WITNESS lines are deduplicated by (c,v) and printed with the
log they came from (REACHDENSE7's uncounted witness, from an unfinished chunk, is flagged as such)."""
import re
import sys

Q = 388961
chunk_re = re.compile(r'^chunk i in \[(\d+),(\d+)\): pairs (\d+), 3 marks (\d+), >=4 marks (\d+), max (\d+)')
wit_re = re.compile(r'^WITNESS marks=(\d+) s=(\d+) s\'=(\d+) u=(\d+) c=(\d+) v=(\d+) marks_in: ([\d ]+?)\s*(\[.*\])?$')

chunks = {}
witnesses = {}
for fn in sys.argv[1:]:
    for line in open(fn):
        line = line.rstrip('\n')
        m = chunk_re.match(line)
        if m:
            a, b, pairs, c3, c4, mx = map(int, m.groups())
            assert pairs == (Q - 1) * (b - a), (fn, line)
            if (a, b) in chunks:
                assert chunks[(a, b)] == (pairs, c3, c4, mx), ('inconsistent duplicate chunk', fn, line)
            chunks[(a, b)] = (pairs, c3, c4, mx)
            continue
        m = wit_re.match(line)
        if m:
            c, v = int(m.group(5)), int(m.group(6))
            key = (c, v)
            note = m.group(8) or ''
            if key not in witnesses:
                witnesses[key] = (int(m.group(1)), m.group(7).strip(), fn, note)

iv = sorted(chunks)
for (a1, b1), (a2, b2) in zip(iv, iv[1:]):
    assert b1 <= a2, ('overlap', (a1, b1), (a2, b2))
union = []
for a, b in iv:
    if union and union[-1][1] == a:
        union[-1][1] = b
    else:
        union.append([a, b])
rows = sum(b - a for a, b in iv)
tot = [sum(chunks[k][j] for k in iv) for j in range(3)]
mx = max(chunks[k][3] for k in iv)
print('chunks', len(iv), 'rows covered', rows, 'of q =', Q)
print('union', ' U '.join('[%d,%d)' % tuple(u) for u in union))
print('FULL [0,q) covered' if union == [[0, Q]] else 'NOT full: gaps remain')
print('pairs %d = (q-1)*rows: %s; 3 marks %d; >=4 marks %d; max %d' % (tot[0], tot[0] == (Q - 1) * rows, tot[1], tot[2], mx))
for (c, v), (k, marks, fn, note) in sorted(witnesses.items(), key=lambda kv: kv[1][2]):
    print('WITNESS marks=%d c=%d v=%d marks_in: %s  from %s %s' % (k, c, v, marks, fn, note))
print('distinct WITNESS (c,v):', len(witnesses))
