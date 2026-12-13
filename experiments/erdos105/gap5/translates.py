# Counts the FOUND sets of a grid-pool log: raw sets, sets with no direction point (the only ones prune 5 reduces),
# and classes up to x-translation (affine points shifted so that their minimum x is 0; directions unchanged).
import re, sys
for f in sys.argv[1:]:
    raw = nodir = 0; keys = set()
    for line in open(f):
        if not line.startswith("FOUND:"): continue
        raw += 1
        pts = [tuple(map(int, t.split(','))) for t in re.findall(r'\(([-\d,]+)\)', line)]
        if all(p[2] != 0 for p in pts): nodir += 1
        mx = min(p[0] for p in pts if p[2] == 1)
        keys.add(frozenset((x - mx, y, z) if z == 1 else (x, y, z) for (x, y, z) in pts))
    print(f, "raw", raw, "without_direction", nodir, "classes_up_to_x_translation", len(keys))
