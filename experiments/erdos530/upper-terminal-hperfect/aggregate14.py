"""REACHDENSE14 (P9ap): aggregate the seven Bose pair scans at q = 388961.

Usage (from upper-terminal-hperfect/):  python3 -I aggregate14.py > aggregate14.log   (a few seconds, no B needed)

(1) Cover: recompute gcd(y_b - y_a, N) for all 28 mark pairs; check that the unit pairs are exactly
    (1,3),(2,3),(6,7) and that the seven scanned pairs meet every 4-subset (hence every >=5-subset) of the marks.
(2) Per pair, read the raw scanner logs (bosescan.log for (1,3), bosescan_23*.log, bosescan_67*.log,
    bosescan_04_*.log, bosescan_05_*.log, bosescan_12_*.log, bosescan_45_*.log), check one common header,
    attach each WITNESS line to the next chunk line of its file (WITNESS lines after a file's last chunk line
    belong to an unfinished chunk and are not counted), check #WITNESS == the chunk's >=4 count, allow a chunk
    to appear twice only with an identical line (a rerun), check the chunk intervals are disjoint with union
    exactly [0,q), the pair total (q(q-1) for unit pairs, the header's same-residue total otherwise), and max <= 4.
(3) Distinct (c,v) per pair and overall; image classes via the Frobenius pairing (c,v) ~ (q c, v + N/2) mod N
    (REACHDENSE14 §3, paper proof), cross-checked against the residue-set hashes in images*.log; consistency:
    every 4-mark image is reported, with both of its (c,v), by every scanned pair it contains.
(4) Random-mark (Poisson) prediction of REACHDENSE5 §4, extended to all 8 marks.
"""
import glob
import itertools
import math
import re

Q = 388961
N = Q * Q - 1
Y = [1, 120, 17402255676, 17402255677, 34804511099, 52206766487, 87011277249, 104413532642]
UNIT = [(1, 3), (2, 3), (6, 7)]
NONUNIT = [(0, 4), (0, 5), (1, 2), (4, 5)]
PAIRS = [(1, 3), (2, 3), (6, 7), (0, 4), (0, 5), (1, 2), (4, 5)]
FILES = {(1, 3): ['bosescan.log'],
         (2, 3): sorted(glob.glob('bosescan_23*.log')),
         (6, 7): sorted(glob.glob('bosescan_67*.log')),
         (0, 4): sorted(glob.glob('bosescan_04_*.log')),
         (0, 5): sorted(glob.glob('bosescan_05_*.log')),
         (1, 2): sorted(glob.glob('bosescan_12_*.log')),
         (4, 5): sorted(glob.glob('bosescan_45_*.log'))}

chunk_re = re.compile(r'^chunk i in \[(\d+),(\d+)\): pairs (\d+), 3 marks (\d+), >=4 marks (\d+), max (\d+)$')
wit_re = re.compile(r'^WITNESS marks=(\d+) s=(\d+) s\'=(\d+) u=(\d+) c=(\d+) v=(\d+) marks_in: ([\d ]+?)\s*(\[.*\])?\s*$')
tot_re = re.compile(r'^same-residue ordered pairs \(s,s\'\) total (\d+), lifts per pair (\d+)$')
pair_re = re.compile(r'^pair \((\d+),(\d+)\) d=(\d+) g=(\d+)$')
ignore_re = re.compile(r'^(slice i in |summary: |SUMMARY )')

print('== (1) cover ==')
print('q=%d N=%d' % (Q, N))
gcds = {}
for a, b in itertools.combinations(range(8), 2):
    gcds[(a, b)] = math.gcd(Y[b] - Y[a], N)
units = [p for p in gcds if gcds[p] == 1]
assert units == UNIT, units
print('unit pairs:', units)
print('scanned non-unit pairs and g:', ' '.join('(%d,%d):%d' % (a, b, gcds[(a, b)]) for a, b in NONUNIT))
assert [gcds[p] for p in NONUNIT] == [14, 98, 84, 252]
subsets4 = list(itertools.combinations(range(8), 4))
bad = [S for S in subsets4 if not any(a in S and b in S for a, b in PAIRS)]
assert bad == [], bad
print('every one of the %d 4-subsets of the 8 marks contains a scanned pair: True' % len(subsets4))
# the scanned pairs form two triangles {0,4,5},{1,2,3} and the edge {6,7}: independence number 3
indep = max(len(S) for r in range(9) for S in itertools.combinations(range(8), r)
            if not any(a in S and b in S for a, b in PAIRS))
assert indep == 3
print('largest mark set containing no scanned pair: %d marks' % indep)
nonunit_only = [S for S in subsets4 if not any(a in S and b in S for a, b in UNIT)]
print('4-subsets with no unit pair: %d (each meets one of the 4 non-unit pairs)' % len(nonunit_only))

print()
print('== (2) per-pair scans ==')
header0 = None
found = {}            # pair -> {(c,v): marks tuple}
for p in PAIRS:
    files = FILES[p]
    assert files, p
    chunks = {}
    wits = {}
    unfinished = []
    total = None
    for fn in files:
        lines = [l.rstrip('\n') for l in open(fn)]
        assert lines[0].startswith('q=%d N=%d ' % (Q, N)), fn
        assert lines[1].startswith('|B|=%d ' % Q), fn
        if header0 is None:
            header0 = (lines[0], lines[1])
        assert (lines[0], lines[1]) == header0, ('B header differs', fn)
        pending = []
        for l in lines[2:]:
            m = chunk_re.match(l)
            w = wit_re.match(l)
            if m:
                a, b, pairs, c3, c4, mx = map(int, m.groups())
                assert len(pending) == c4, ('WITNESS count', fn, a)
                if (a, b) in chunks:
                    assert chunks[(a, b)] == (pairs, c3, c4, mx), ('rerun differs', fn, a)
                else:
                    chunks[(a, b)] = (pairs, c3, c4, mx)
                for k, c, v, marks in pending:
                    wits.setdefault((c % N, v % N), (k, marks))
                pending = []
            elif w:
                k = int(w.group(1))
                marks = tuple(map(int, w.group(7).split()))
                assert len(marks) == k and p[0] in marks and p[1] in marks, (fn, l)
                pending.append((k, int(w.group(5)), int(w.group(6)), marks))
            elif pair_re.match(l):
                a, b, d, g = map(int, pair_re.match(l).groups())
                assert (a, b) == p and d == Y[b] - Y[a] and g == gcds[p], (fn, l)
            elif tot_re.match(l):
                t, lifts = map(int, tot_re.match(l).groups())
                assert lifts == gcds[p], (fn, l)
                assert total is None or total == t, fn
                total = t
            else:
                assert ignore_re.match(l), ('unexpected line', fn, l)
        unfinished += pending
    if p in UNIT:
        assert total is None
        total = Q * (Q - 1)
    iv = sorted(chunks)
    assert iv[0][0] == 0 and iv[-1][1] == Q, p
    for (a1, b1), (a2, b2) in zip(iv, iv[1:]):
        assert b1 == a2, ('gap or overlap', p, (a1, b1), (a2, b2))
    s = [sum(chunks[k][j] for k in iv) for j in range(3)]
    mx = max(chunks[k][3] for k in iv)
    assert s[0] == total, (p, s[0], total)
    assert mx <= 4 and s[2] == len(wits), (p, mx, s[2], len(wits))
    for (c, v), (k, marks) in wits.items():
        assert k == 4 and math.gcd(c, N) == 1
    for k, c, v, marks in unfinished:
        assert (c % N, v % N) in wits, ('unfinished-chunk witness not re-found', p, c, v)
    found[p] = wits
    print('pair (%d,%d) g=%-3d files %3d chunks %2d rows [0,%d) exactly; pairs %d = %s; 3 marks %d; '
          '>=4 marks %d; max %d; unfinished-chunk WITNESS lines %d (all re-found)'
          % (p + (gcds[p], len(files), len(iv), Q, s[0], 'q(q-1)' if p in UNIT else 'header total', s[1], s[2], mx,
                  len(unfinished))))
print('all 7 pairs: rows [0,q) covered, pair totals match, max <= 4')

print()
print('== (3) distinct 4-mark (c,v) and images ==')
allcv = {}
for p in PAIRS:
    for cv, (k, marks) in found[p].items():
        assert allcv.setdefault(cv, marks) == marks
print('distinct (c,v) over all pairs: %d' % len(allcv))
H = N // 2


def partner(cv):
    c, v = cv
    return (Q * c % N, (v + H) % N)


assert all(partner(partner(cv)) == cv and partner(cv) != cv for cv in allcv)
classes = {}
for cv in allcv:
    classes.setdefault(min(cv, partner(cv)), []).append(cv)
assert all(len(v) == 2 for v in classes.values()), 'a (c,v) without its Frobenius partner'
print('Frobenius classes {(c,v),(qc,v+N/2)}: %d, each with both members found' % len(classes))
# cross-check with the residue-set hashes computed from B in images*.log
img_re = re.compile(r'^#\d+ c=(\d+) v=(\d+) marks_in ([\d ]+?) image ([0-9a-f]+) ')
hashes = {}
for fn in sorted(glob.glob('images*.log')):
    for l in open(fn):
        m = img_re.match(l)
        assert m, (fn, l)
        cv = (int(m.group(1)) % N, int(m.group(2)) % N)
        assert hashes.setdefault(cv, m.group(4)) == m.group(4)
assert set(hashes) == set(allcv), 'images*.log and the scans list different (c,v)'
by_hash = {}
for cv, h in hashes.items():
    by_hash.setdefault(h, set()).add(cv)
assert sorted(map(frozenset, by_hash.values()), key=min) == sorted(map(frozenset, classes.values()), key=min)
print('residue-set hashes in images*.log give the same %d images: True' % len(by_hash))
for rep in sorted(classes, key=lambda r: allcv[r]):
    marks = allcv[rep]
    inside = [p for p in PAIRS if p[0] in marks and p[1] in marks]
    for p in inside:
        assert set(classes[rep]) <= set(found[p]), ('image missed by pair', p, rep)
    print('image marks %s  hash %s  (c,v) %s  found by every scanned pair it contains: %s'
          % (' '.join(map(str, marks)), hashes[rep],
             ' '.join('(%d,%d)' % cv for cv in sorted(classes[rep])),
             ' '.join('(%d,%d)' % p for p in inside)))
for p in PAIRS:
    imgs = {min(cv, partner(cv)) for cv in found[p]}
    print('pair (%d,%d): %d (c,v), %d images' % (p + (len(found[p]), len(imgs))))

print()
print('== (4) random-mark prediction (REACHDENSE5 section 4) ==')
phi = N
for r in [2, 3, 5, 7, 11, 13, 17]:
    assert N % r == 0
    phi = phi // r * (r - 1)
n = N
for r in [2, 3, 5, 7, 11, 13, 17]:
    while n % r == 0:
        n //= r
assert n == 1
dens = phi / N
x = Q * Q / N
mu_pair = 15 * dens * x * x                      # (c,v) holding a given pair and 2 of the other 6 marks
mu4 = math.comb(8, 4) * dens * x * x             # (c,v) holding some 4 marks (overcounts >=5 negligibly)
mu5 = math.comb(8, 5) * dens * x * x * Q / N     # (c,v) holding some 5 marks
obs_cv = len(allcv)
obs_img = len(classes)
print('phi(N)/N = %.6f, q^2/N = %.9f' % (dens, x))
print('per pair: expected 4-mark (c,v) %.3f; observed %s'
      % (mu_pair, ' '.join('(%d,%d):%d' % (p + (len(found[p]),)) for p in PAIRS)))
print('all 8 marks: expected 4-mark (c,v) %.3f = %.3f images; observed %d (c,v) = %d images'
      % (mu4, mu4 / 2, obs_cv, obs_img))
pge = 1 - sum(math.exp(-mu4 / 2) * (mu4 / 2) ** j / math.factorial(j) for j in range(obs_img))
print('Poisson(%.3f) P(>= %d images) = %.3f' % (mu4 / 2, obs_img, pge))
per_subset = dens * x * x / 2
print('one fixed 4-subset: expected %.4f images; {2,3,4,5} holds 2, P(Poisson >= 2) = %.4f'
      % (per_subset, 1 - math.exp(-per_subset) * (1 + per_subset)))
print('expected 5-mark (c,v) at this q: %.3g; observed 0' % mu5)
