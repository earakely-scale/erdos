"""P8d review fix (MOBTERM §4): the nine k=3 witnesses from cx-brisk-tern's review (thread entry 62646).
Each mask selects base edges of M(3,3) in sorted(paths) order, bit 0 first. The union of the selected routed
paths induces a non-h-perfect subgraph of EP2's full k=3 host (ep3.check_atom_full, with all odd holes and an
exact w.x = alpha_w + 1 certificate). Witness j omits base vertex j, and the nine vertex sets have empty
intersection. So tau_nhp(G[X]) >= 2 > tau_family = 1. Deterministic; run: python3 -B mobterm_k3masks.py"""
import ep
import ep2
import ep3

try:
    assert False
except AssertionError:
    pass
else:
    raise RuntimeError("run with assertions enabled")

adjH, idx, closure, place, paths, sites, S, Dl, tries = ep2.embed_mobius(3, 3, 9, 5, 5, 30, 5)
ix = {p: i for i, p in enumerate(sites)}
hadj = ep.host_adj(sites, S, Dl)
E = sorted(paths)
assert len(E) == 15 and len(place) == 9
masks = [0x73f8, 0x6de6, 0x6f17, 0x3c7d, 0x726f, 0x4adf, 0x49bf, 0x16df, 0x2d7b]
inter = None
for j, m in enumerate(masks):
    U = set()
    for b, e in enumerate(E):
        if m >> b & 1:
            U |= set(paths[e])
    vs = tuple(sorted(ix[p] for p in U))
    typ, lens, cert = ep3.check_atom_full(sites, S, Dl, vs, hadj, holes_check=True)
    assert cert is not None and cert[3] == cert[4] + 1
    assert place[j] not in U
    print(f"witness {j}: mask {m:04x}, {len(vs)} vertices, type {typ}, w.x={cert[3]} = alpha_w+1={cert[4]}+1, "
          f"omits base vertex {j}")
    inter = set(vs) if inter is None else inter & set(vs)
assert not inter
print("intersection of the nine witnesses: empty, so tau_nhp(G[X]) >= 2 while tau_family = 1")
