# MOBTERM_TAU2 — exact τ_nhp of the full k=5 (and k=7) Möbius hosts (Erdős #530, BOUND P9k, t-de5bb803b6)

Follow-up to [MOBTERM_TAU.md](MOBTERM_TAU.md) §4 (l.74 [open]: on the full $k=7$ host only $3\le\tau_{\rm nhp}\le6$). [Script](mobterm_tau2.py) · [Log k=3,5](mobterm_tau2.log) · [Log k=7](mobterm_tau2_k7.log)

Labels: **[paper proof]**, **[exact computation]**, **[cited]**, **[open]**.

**Question.** For $G[X]=$ `ep2.embed_mobius(k,k,9,5,5,30,5)` (MOBTERM's hosts, $k=5,7$), what is $\tau_{\rm nhp}(G[X])$? Only $(k-1)/2=\tau_{\rm family}\le\tau_{\rm nhp}\le k-1$ was known.

**Answer: $\tau_{\rm nhp}(G[X])=k-1$ at $k=3$ and $k=5$ [exact computation + paper proof]**, and $5\le\tau_{\rm nhp}(G[X])\le6$ at $k=7$ (was $3\le\tau_{\rm nhp}\le6$) [exact computation + paper proof]; **update:** $=6$ at $k=7$, see [MOBTERM_TAU3.md](MOBTERM_TAU3.md).

So at $k=3,5$ the full host has $\tau_{\rm nhp}/\nu_{\rm nhp}=k-1$, twice $\tau_{\rm family}/\nu_{\rm family}=(k-1)/2$. The upper bound $k-1$ of MOBTERM_TAU §4 is tight on these hosts.

## 1. Upper bound $\tau_{\rm nhp}\le k-1$ [paper proof, cited: MOBTERM_TAU §4]

Delete one interior vertex from each of $k-1$ of the $k$ closure paths. By MOBTERM_TAU Lemmas 1–4, every odd cycle left passes through the whole remaining closure path, so there is no odd-$K_4$ subdivision, the graph is t-perfect (Gerards–Shepherd [cited]) and, being triangle-free, h-perfect. `mobterm_tau2.py` asserts the hypotheses on each instance: every routed path is odd, path interiors have degree 2, $E(G[X])$ is the union of the path edges, $G[X]$ is triangle-free, and for **each** closure path $c$, with $S$ = the first interior vertex of each of the other $k-1$ closure paths, $G[X]-S$ is not bipartite but $G[X]-S-v$ is bipartite (explicit 2-colouring) for every interior vertex $v$ of $c$.

## 2. Lower bound $\tau_{\rm nhp}\ge k-1$ [exact computation]

**Witnesses.** Each witness is the induced subgraph $G[U]$ on the union $U$ of the routed paths of a $K_4$ subdivision $K\subseteq H=M(k,k)$ whose four faces are odd (H-length parity = G-length parity, since every routed path is odd; checked by `ep2.verify_k4`). $G[U]$ is exactly the subdivision of $K$: path interiors have degree 2, and an unused path between two used sites has its interior outside $U$. `ep3.check_atom_full` certifies each $G[U]$ non-h-perfect: a point $x\in H(G[U])$ with $w\cdot x=\alpha_w+1$, $\alpha_w$ exact (EP3's certificate; the induced odd holes of a $K_4$ subdivision with odd faces are its four faces, EP3 §1). Since h-perfection is inherited by induced subgraphs, every $S$ with $G[X]-S$ h-perfect meets every witness.

**Finding them (cutting planes).** Start with no witnesses. Repeat: take an exact minimum hitting set `hit` of the witnesses so far over the $k^2$ H-sites (MILP, `ep.solve_pack_cover`; enough by the domination below); delete those vertices from $H$; search (`--batch` times per round) $H-{\rm hit}$ for an odd-face $K_4$ subdivision (seeded random parity-BFS routing of the six paths between four random branch vertices, under a random one of the 8 face-odd parity patterns); certify it and add it. Stop once the minimum hitting set reaches $k-1$ (or `--target`). No odd $K_4$ found by the search failed certification.

**Exact re-proof without the MILP.** Every vertex of $G[X]$ is either a site of $H$ or an interior vertex of exactly one routed path $P_{uv}$ (asserted). A witness containing an interior vertex of $P_{uv}$ contains all of $P_{uv}$, so also the sites of $u$ and $v$ (asserted on the bitmasks). So any hitting set can be moved onto H-sites without growing, and it suffices for $\tau_{\rm nhp}\ge t$ that **every** set of $t-1$ H-sites misses some witness. The script enumerates all of them with bitmasks.

| $k$ | $\lvert X\rvert$ | edges | routed paths | witnesses | LP $\tau_f$ of the witnesses (H-sites, floating point) | $(t-1)$-sets of H-sites checked, $t$ = lower bound | $\tau_{\rm nhp}$ |
|---|---|---|---|---|---|---|---|
| 3 | 161 | 167 | 15 | 10 | 1.1250 | 9 (sets of 1) | **2** |
| 5 | 487 | 507 | 45 | 190 | 1.6113 | 2,300 (sets of 3) | **4** |
| 7 | 989 | 1031 | 91 | 415 | 1.9988 | 211,876 (sets of 4) | **5 or 6** |

The $k=3$ row re-derives MOBTERM_TAU's value with a fresh witness set. Every witness is listed in the log by its H-vertices and the indices (in `sorted(paths)`) of its H-edges, so each can be rebuilt and re-certified by itself.

$\nu_{\rm nhp}(G[X])\le1$ is EP2 §2 [paper proof, cited], and $\nu_{\rm nhp}\ge1$ since witnesses exist. So $\tau_{\rm nhp}/\nu_{\rm nhp}=k-1$ on the $k=3$ and $k=5$ rows; at $k=7$ the ratio is 5 or 6.

## 3. Consequences

- **MOBTERM's universal factor.** MOBTERM §2's terminal rows contain $G[X]$ as a union of components; the other components are pad $K_2$'s and an isolated dummy (MOBTERM §4), which carry no atom. So the terminal graph of each $k=5$ row (final and ordinary table) has $\tau_{\rm nhp}=4$, $\nu_{\rm nhp}=1$. Hence any universal $c$ with $\tau_{\rm nhp}\le c\,\nu_{\rm nhp}$ on terminal graphs must be **at least 4** (from $k=5$; this only matches MOBTERM_LK's $k=9$ row, $\tau_{\rm nhp}\ge4$), and **at least 6** from MOBTERM's $k=7$ final-table row, whose terminal graph contains this same $G[X]$ with $\tau_{\rm nhp}=6$ ([MOBTERM_TAU3.md](MOBTERM_TAU3.md); this file first gave 5; previously 3 from $\tau_{\rm family}$ at $k=7$ and 4 from $k=9$) [exact computation].
- **The family undercounts by exactly 2** on every full host computed with an exact value ($k=3,5$): $\tau_{\rm nhp}=k-1=2\tau_{\rm family}$. At $k=7$, $\tau_{\rm nhp}=6=2\tau_{\rm family}$ too ([MOBTERM_TAU3.md](MOBTERM_TAU3.md)).
- **Fractional.** The witness LPs above are floating-point values for the witnesses found, not $\tau^*_{\rm nhp}$. Compared with FRACCOVER §1's lower bounds: at $k=3$ the value equals $9/8$; at $k=5$, accepted `fraccover.lp(25, atoms)` on the 190 logged H-site sets gives the exact matching packing and cover $36842/22865\approx1.6113>8/5$ [exact computation; reproduced independently by cx-north-wren, 65587]; since an interior vertex of $P_{uv}$ carries at most the load of $u$, this packing also lower-bounds $\tau^*_{\rm nhp}$ of the full $G[X]$; at $k=7$, $1.9988$ is below $109/49\approx2.2245$. They claim nothing new about $c^*$.
- **~~[open]~~ settled: $k=7$ has $\tau_{\rm nhp}=6$** [exact computation + paper proof], see [MOBTERM_TAU3.md](MOBTERM_TAU3.md) (P9p, t-778d15b1aa): a targeted search plus the 14 symmetries of $M(7,7)$ gives 1,085 certified witnesses, and every one of the 1,906,884 5-sets of H-sites misses one; with §1, $\tau_{\rm nhp}=k-1$ at $k=3,5,7$. (History: the plain run of this script reached 600 witnesses in 590 s without the hitting set reaching 6.)
- **[open, unchanged]** Whether $\tau_{\rm nhp}=k-1$ on every full square host (all odd $k$), and the asymptotic questions of MOBTERM §4 / MOBTERM_TAU §4. Rectangular hosts can be far below $k-1$ (MOBTERM_TAU §4's $k=9$, $L=3$ example), so the lower bound uses the square shape.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B mobterm_tau2.py > mobterm_tau2.log            # k = 3, 5: 21 s wall
python3 -B mobterm_tau2.py --k 7 --batch 5 --target 5 > mobterm_tau2_k7.log   # 2:46 wall: 5 <= tau_nhp <= 6
```
Deterministic (seed 1; timings on stderr only), refuses to run without assertions; rejects even or $k<3$ with `parser.error`. Imports `ep.py`, `ep2.py`, `ep3.py`, nothing copied.
