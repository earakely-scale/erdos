# Erdős #242 (Erdős–Straus) for every 2 < n ≤ 10⁶

Lean-checked: `ErdosSwarm.Erdos242Small.erdos_242_of_le` gives FC's body of `Erdos242.erdos_242`
for every `2 < n ≤ 1000000`. Outside Mordell's six classes mod 840 it uses
`ErdosSwarm.Erdos242Classes.erdos_242_of_mod_840`, the classical identities. Inside them,
`n = 840 q + r` with `q < 1191` and `r ∈ {1, 121, 169, 289, 361, 529}`, it reads a table of 7146
triples `(x, y, z)`. The kernel checks `1 ≤ x < y < z` and `4xyz = n(yz + xz + xy)` for every
triple in one `decide +kernel`. Nothing here is new mathematics: the conjecture has been checked by
computer far beyond this range. The file only puts the range into Lean.

Files:
- `gen.py Q out.json`: for each `n = 840 q + r`, `q < Q`, takes the smallest `x ≥ ⌊n/4⌋ + 1` for
  which `4/n − 1/x = a/b` splits into `1/y + 1/z` with `x < y < z`. It uses `(ay − b)(az − b) = b²`
  and keeps the divisor of `b²` that gives the smallest `z`. `n = 1` gets a placeholder `(0, 0, 0)`.
  The script asserts every identity in exact integers.
- `mk.py witnesses.json out.lean NMAX [chunk]` fills `template.lean.in`. `cert` is split into
  defs of 60 entries, because one 7146-entry list literal hits `maxRecDepth`.
- `CheckSmall.lean`: the fixture.

Reproduce the module (from the repository root; about 12 s, then a byte-identical file):

    python3 experiments/erdos242/small/gen.py 1191 /tmp/w.json
    python3 experiments/erdos242/small/mk.py /tmp/w.json /tmp/Erdos242Small.lean 1000000
    cmp /tmp/Erdos242Small.lean ErdosSwarm/Erdos242Small.lean

Building `ErdosSwarm.Erdos242Small` takes about 80 s here.
