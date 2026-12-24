"""REACHDENSE10 (P9ah): combine the (0,4) non-unit Bose-scan slice logs bosescan_04_p10_*.log (bosescan_g, g=14),
check the row coverage, and check every chunk's pair count against an independent recount from B.

Usage (from upper-terminal-hperfect/):  python3 -I combine04.py Bfile bosescan_04_p10_*.log
Bfile is the set B dumped by `./bosescan 388961 1 3 0 0 <marks> Bfile`, sorted, one per line (row i = B[i]).
Checks: each chunk line's pairs equals #{(i,j): i in chunk, j != i, B[j] = B[i] mod g} (recounted here);
chunk intervals pairwise disjoint; union printed as maximal intervals, and whether it is [0,q); if full, the summed
pairs equal the header's 'same-residue ordered pairs total'.  WITNESS lines are deduplicated by (c,v)."""
import re
import sys
from collections import Counter

Q = 388961
G = 14
B = [int(x) for x in open(sys.argv[1]).read().split()]
assert len(B) == Q and B == sorted(B) and len(set(B)) == Q
res = Counter(b % G for b in B)
total_expect = sum(n * (n - 1) for n in res.values())
chunk_re = re.compile(r'^chunk i in \[(\d+),(\d+)\): pairs (\d+), 3 marks (\d+), >=4 marks (\d+), max (\d+)')
wit_re = re.compile(r'^WITNESS marks=(\d+) .*?c=(\d+) v=(\d+) marks_in: ([\d ]+?)\s*(\[.*\])?$')
tot_re = re.compile(r'^same-residue ordered pairs \(s,s\'\) total (\d+), lifts per pair (\d+)')
chunks, witnesses, header_tot = {}, {}, set()
for fn in sys.argv[2:]:
    for line in open(fn):
        line = line.rstrip('\n')
        m = tot_re.match(line)
        if m:
            header_tot.add((int(m.group(1)), int(m.group(2))))
            continue
        m = chunk_re.match(line)
        if m:
            a, b, pairs, c3, c4, mx = map(int, m.groups())
            exp = sum(res[B[i] % G] - 1 for i in range(a, b))
            assert pairs == exp, ('pair count', fn, line, exp)
            if (a, b) in chunks:
                assert chunks[(a, b)] == (pairs, c3, c4, mx), ('inconsistent duplicate chunk', fn, line)
            chunks[(a, b)] = (pairs, c3, c4, mx)
            continue
        m = wit_re.match(line)
        if m:
            key = (int(m.group(2)), int(m.group(3)))
            if key not in witnesses:
                witnesses[key] = (int(m.group(1)), m.group(4).strip(), fn, m.group(5) or '')
assert header_tot == {(total_expect, G)}, (header_tot, total_expect)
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
print('residue classes mod %d of B:' % G, ' '.join('%d:%d' % kv for kv in sorted(res.items())))
print('same-residue ordered pairs total %d (header agrees), lifts %d' % (total_expect, G))
print('chunks', len(iv), 'rows covered', rows, 'of q =', Q, '; every chunk pair count recounted OK')
print('union', ' U '.join('[%d,%d)' % tuple(u) for u in union))
full = union == [[0, Q]]
print('FULL [0,q) covered' if full else 'NOT full: gaps remain')
print('pairs %d%s; 3 marks %d; >=4 marks %d; max %d' % (tot[0], (' = total: %s' % (tot[0] == total_expect)) if full else '', tot[1], tot[2], mx))
for (c, v), (k, marks, fn, note) in sorted(witnesses.items(), key=lambda kv: kv[1][2]):
    print('WITNESS marks=%d c=%d v=%d marks_in: %s  from %s %s' % (k, c, v, marks, fn, note))
print('distinct WITNESS (c,v):', len(witnesses))
