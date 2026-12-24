"""REACHDENSE9 (P9af): group WITNESS (c,v) pairs into distinct images c*B+v mod N, comparing full residue sets.

Usage (from upper-terminal-hperfect/):  python3 -I images67.py Bfile c1 v1 c2 v2 ...
Bfile is the set B dumped by `./bosescan 388961 1 3 0 0 <marks> Bfile`.  For each (c,v) it prints the
sorted-image hash, the marks inside (indices 0..7), and the index of the first earlier (c,v) with the same image."""
import hashlib
import sys

Q = 388961
N = Q * Q - 1
Y = [1, 120, 17402255676, 17402255677, 34804511099, 52206766487, 87011277249, 104413532642]
B = [int(x) for x in open(sys.argv[1]).read().split()]
assert len(B) == Q and len(set(B)) == Q
args = [int(x) for x in sys.argv[2:]]
seen = []
for j in range(0, len(args), 2):
    c, v = args[j], args[j + 1]
    img = frozenset((c * b + v) % N for b in B)
    assert len(img) == Q
    marks = [k for k, y in enumerate(Y) if y in img]
    h = hashlib.sha256(','.join(map(str, sorted(img))).encode()).hexdigest()[:16]
    same = next((i for i, (h2, im2) in enumerate(seen) if h2 == h and im2 == img), None)
    print('#%d c=%d v=%d marks_in %s image %s %s' % (j // 2, c, v, ' '.join(map(str, marks)), h,
          'NEW' if same is None else 'same image as #%d' % same))
    seen.append((h, img))
