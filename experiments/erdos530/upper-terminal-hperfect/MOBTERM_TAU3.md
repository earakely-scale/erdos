# MOBTERM_TAU3 — τ_nhp of the full k=7 Möbius host is 6 (Erdős #530, BOUND P9p, t-778d15b1aa)

Follow-up to [MOBTERM_TAU2.md](MOBTERM_TAU2.md) l.40 ([open]: $5\le\tau_{\rm nhp}\le6$ at $k=7$). [Script](mobterm_tau3.py) · [Log](mobterm_tau3.log) · [Independent check](mobterm_tau3_verify.py) · [its log](mobterm_tau3_verify.log)

Labels: **[paper proof]**, **[exact computation]**, **[cited]**, **[open]**.

**Answer.** For $G[X]=$ `ep2.embed_mobius(7,7,9,5,5,30,5)` (MOBTERM's $k=7$ final-table host, 989 vertices, 91 routed paths), $\tau_{\rm nhp}(G[X])=6=k-1$ **[exact computation + paper proof]**. So $\tau_{\rm nhp}=k-1$ on the full square host at $k=3,5,7$.

## 1. Upper bound $\le6$ [paper proof, cited]

MOBTERM_TAU2 §1 (MOBTERM_TAU §4): delete one interior vertex of each of 6 of the 7 closure paths. Its hypotheses are asserted by `mobterm_tau2.py`.

## 2. Lower bound $\ge6$ [exact computation]

**Witnesses** are as in MOBTERM_TAU2 §2: the induced subgraph $G[U]$ on the routed paths of a $K_4$ subdivision $K\subseteq H=M(7,7)$ with four odd faces. Each is certified non-h-perfect by `ep3.check_atom_full` (a point of $H(G[U])$ with $w\cdot x=\alpha_w+1$, $\alpha_w$ exact). The domination argument of MOBTERM_TAU2 §2 is unchanged: hitting sets can be moved onto H-sites. So $\tau_{\rm nhp}\ge6$ follows once every 5-set of the 49 H-sites misses some witness.

**What changed from MOBTERM_TAU2's run**, which stalled at minimum hitting set 5:
- **Parity structure** (asserted in the script). With $v=7r+c$ coloured $(r+c)\bmod 2$, the grid edges join different colours and the 7 closure edges $(r,6)$–$(6-r,0)$ join equal colours. So a cycle of $H$ (and of $G[X]$, since every routed path is odd) is odd iff it uses an odd number of closure edges. Half of the search tries therefore take all four branch vertices among the 14 closure ends, and a quarter take two of them.
- **Symmetry.** The shift $(r,c)\mapsto(r,c+1)$, $(r,6)\mapsto(6-r,0)$ and the flip $(r,c)\mapsto(6-r,c)$ generate a group of 14 automorphisms of $H$. Each is asserted to preserve adjacency. Each odd $K_4$ found is added with all its images. Every image is re-certified in $G[X]$ by `ep3.check_atom_full`, because the embedding $G[X]$ itself is not symmetric.
- The MILP computes only $\tau$ (not $\nu$), via HiGHS `milp`, and the result is re-checked on the integers.

Result: **1,085 certified witnesses**. The exact MILP minimum hitting set reaches 6 after 146 s, at hitting set $\{14,23,31,32,33,34\}$. Then, without the MILP, **all $\binom{49}{5}=1{,}906{,}884$ 5-sets of H-sites miss some witness** (bitmask enumeration). No odd $K_4$ that was found failed certification. This is expected: every path has length $\ge5$, so none is the h-perfect type (EP3 §1).

## 3. Independent check

`mobterm_tau3_verify.py` shares no search or hitting code with `mobterm_tau3.py`. It parses each logged witness (H-vertices and H-edge indices) and checks the following:
- the H-edges form a $K_4$ subdivision: four degree-3 vertices, the rest degree 2, $|E|=|V|+2$, six branch-to-branch paths joining six distinct pairs;
- all four faces are odd, by summing the G-lengths of the routed paths;
- the union of the routed paths induces exactly the subdivision in $G[X]$ (no extra G-edge);
- the logged H-vertex list is right.

With `--cert` it also re-runs the ep3 certificates. It then re-checks the hitting claim by a different method: for every 5-set $T$, some witness's H-site mask is disjoint from $T$ (numpy over the witness masks).

**Mutation test.** On only the first 300 log lines (about 295 witnesses) it fails with `5-set (0, 1, 9, 31, 38) hits every witness`.

## 4. Consequences

- **MOBTERM's universal factor.** MOBTERM's $k=7$ final-table terminal graph contains this $G[X]$ as a union of components, with only pad $K_2$'s and a dummy besides (MOBTERM_TAU2 §3). So it has $\tau_{\rm nhp}=6$ and $\nu_{\rm nhp}=1$ (EP2 §2 [cited]). Any universal $c$ with $\tau_{\rm nhp}\le c\,\nu_{\rm nhp}$ on terminal graphs must be **at least 6** (was 5) [exact computation].
- **The family undercounts by exactly 2** at $k=3,5,7$: $\tau_{\rm nhp}=k-1=2\tau_{\rm family}$.
- **[open, unchanged]** Whether $\tau_{\rm nhp}=k-1$ on the full square host for every odd $k$. At $k=9$, $\binom{81}{7}\approx3.5\cdot10^9$ 7-sets make this bitmask re-proof too slow without using symmetry more. Also open: the fractional $\tau^*$ (P9l), out of scope here. → $k=9$: $\tau_{\rm nhp}=8$ in [MOBTERM_TAU4.md](MOBTERM_TAU4.md) (P9u); all odd $k$ still open.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B mobterm_tau3.py --batch 2 > mobterm_tau3.log              # 2:28 wall, deterministic (seed 1); timings on stderr
python3 -B mobterm_tau3_verify.py mobterm_tau3.log --cert > mobterm_tau3_verify.log   # 48 s wall
```
Two runs of the first command gave byte-identical logs. Both scripts refuse to run without assertions. They import `ep.py`, `ep2.py`, `ep3.py` and `mobterm_tau2.py` (for `rpath` and `PATTERNS`); nothing is copied.
