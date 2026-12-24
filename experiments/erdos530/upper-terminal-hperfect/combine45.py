"""REACHDENSE13 (P9am): combine the (4,5) bosescan_g chunk logs bosescan_45_*.log, check row coverage and
pair counts, and list every WITNESS line.

Usage (from upper-terminal-hperfect/):  python3 -I combine45.py bosescan_45_*.log
Checks: every log has the same header (q, |B| hash, pair (4,5), g=252, total same-residue pairs); each log holds
exactly one chunk line and its slice line, with equal counts; chunk intervals are pairwise disjoint; prints their
union and whether it is [0,q); if it is, the summed pair count must equal the header's total.  (Pairs are counted
per same-residue ordered pair (s,s'), each tried with all 252 lifts, so (q-1)*rows does not apply.)
WITNESS lines are deduplicated by (c,v)."""
import re
import sys

Q = 388961
chunk_re = re.compile(r'^chunk i in \[(\d+),(\d+)\): pairs (\d+), 3 marks (\d+), >=4 marks (\d+), max (\d+)$')
slice_re = re.compile(r'^slice i in \[(\d+),(\d+)\): pairs scanned (\d+), images with 3 marks (\d+), with >=4 marks (\d+), max marks (\d+)$')
wit_re = re.compile(r'^WITNESS marks=(\d+) s=(\d+) s\'=(\d+) u=(\d+) c=(\d+) v=(\d+) marks_in: ([\d ]+?)\s*$')
tot_re = re.compile(r'^same-residue ordered pairs \(s,s\'\) total (\d+), lifts per pair (\d+)$')

header = None
chunks = {}
witnesses = {}
for fn in sys.argv[1:]:
    lines = [l.rstrip('\n') for l in open(fn)]
    hdr = tuple(l for l in lines if not (chunk_re.match(l) or slice_re.match(l) or wit_re.match(l)))
    if header is None:
        header = hdr
    assert hdr == header, ('header differs', fn)
    cs = [tuple(map(int, m.groups())) for m in map(chunk_re.match, lines) if m]
    ss = [tuple(map(int, m.groups())) for m in map(slice_re.match, lines) if m]
    assert len(cs) == 1 and len(ss) == 1 and cs[0] == ss[0], ('chunk/slice mismatch', fn)
    a, b, pairs, c3, c4, mx = cs[0]
    assert (a, b) not in chunks, ('duplicate chunk', fn)
    chunks[(a, b)] = (pairs, c3, c4, mx)
    nw = 0
    for m in map(wit_re.match, lines):
        if m:
            nw += 1
            witnesses.setdefault((int(m.group(5)), int(m.group(6))), (int(m.group(1)), m.group(7).strip(), fn))
    assert nw == c4, ('WITNESS count != >=4 count', fn)

print('\n'.join(header))
total = int(next(m for m in map(tot_re.match, header) if m).group(1))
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
full = union == [[0, Q]]
print('chunks', len(iv), 'rows covered', rows, 'of q =', Q)
print('union', ' U '.join('[%d,%d)' % tuple(u) for u in union))
print('FULL [0,q) covered' if full else 'NOT full: gaps remain')
if full:
    assert tot[0] == total, ('pair total', tot[0], total)
print('pairs %d (header total %d, equal: %s); 3 marks %d; >=4 marks %d; max %d' % (tot[0], total, tot[0] == total, tot[1], tot[2], mx))
for (c, v), (k, marks, fn) in sorted(witnesses.items(), key=lambda kv: kv[1][2]):
    print('WITNESS marks=%d c=%d v=%d marks_in: %s  from %s' % (k, c, v, marks, fn))
print('distinct WITNESS (c,v):', len(witnesses))
