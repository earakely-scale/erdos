# APs of squares x^2, y^2, z^2 with difference d <-> Pythagorean triples (u, v, y), u < v:
# x = v - u, z = v + u, d = 2uv. Group triples by u*v; look for four APs with the same d
# whose starts s = x^2 satisfy s1 + s4 = s2 + s3 (a dimension-4 cube a+{0,d}+{0,d}+{0,c}+{0,e}).
import sys, math
from collections import defaultdict
H = int(sys.argv[1])
g = defaultdict(set)
m = 2
while m*m + 1 <= H:
    for n in range(1, m):
        if (m - n) % 2 == 1 and math.gcd(m, n) == 1:
            a, b, c = m*m - n*n, 2*m*n, m*m + n*n
            if c > H: break
            u, v = min(a, b), max(a, b)
            k = 1
            while k*c <= H:
                g[k*k*u*v].add((k*(v-u))**2)
                k += 1
    m += 1
cnt = sum(1 for s in g.values() if len(s) >= 3)
print("classes with >=3 APs:", cnt, "max size", max(len(s) for s in g.values()))
found = 0
for key, S in g.items():
    if len(S) < 3: continue
    st = sorted(S)
    for i, s1 in enumerate(st):
        for j in range(i+1, len(st)):
            for k2 in range(j, len(st)):
                s4 = st[j] + st[k2] - s1
                if s4 in S and s4 != s1:
                    found += 1
                    if found <= 10:
                        print("cube4: a=%d b=%d c=%d e=%d" % (s1, 2*key, st[j]-s1, st[k2]-s1))
print("found", found)
