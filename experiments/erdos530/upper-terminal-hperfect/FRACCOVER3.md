# Exact fractional cover of the nine-row Möbius host, and a closed form in $k$

Erdős #530, BOUND P9q (t-3fd237258b). This note follows [FRACCOVER2](FRACCOVER2.md) and uses the same definitions. [Script](fraccover3.py) · [Run log](fraccover3.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (a) [paper proof + exact computation].** On EP2's nine-row host $G=$ `ep2.embed_mobius(9,9,9,5,5,30,5)` (1,667 sites),

$$
\tau^*_{\rm nhp}(G)=\frac{4889}{1620}\approx3.018 .
$$

**Answer (c), conjectured for every odd $k$ [open beyond $k=9$].** With $m=\lfloor k/2\rfloor$, the weights and masses below give

$$
\tau^*_{\rm nhp}=\frac k2-\frac{k^2}{2(k+1)}\Big(1-\frac2k\Big)^{m}
\quad\Big(\sim\tfrac{k}{2}(1-e^{-1})\Big).
$$

This matches $9/8$, $7/4$, $267/112$ and $4889/1620$ at $k=3,5,7,9$, which the script checks exactly.

| $k$ | Layer weights $w_0,\ldots,w_m$ | $D$ | Light odd cycles | Witnesses | $\tau^*_{\rm nhp}$ |
|---:|---|---:|---:|---:|---:|
| 3 | $1,1$ | 8 | 1 | 9 | $9/8$ |
| 5 | $3,5,5$ | 60 | 11 | 30 | $7/4$ |
| 7 | $25,35,49,49$ | 784 | 99 | 77 | $267/112$ |
| 9 | $343,441,567,729,729$ | 14,580 | 415 | 162 | $4889/1620$ |

## 1. The closed form

**[paper proof]** Use FRACCOVER2 §1's cover: grid vertex $(r,c)$ gets $w_d/D$ with $d=\min(r,k-1-r)$, and route interiors get zero. Take

$$
w_d=(k-2)^{m-1-d}k^{d}\ (d<m),\qquad w_m=w_{m-1},\qquad D=(2k+2)k^{m-1}.
$$

Use FRACCOVER2 §2's packing with column-family masses $\mu_a=(1-2/k)^a$ for $a<m-1$. The last column family and the central translates get the unique solution of the two remaining load equations. At $k=9$ these are $\mu=1,\ 7/9,\ 49/81,\ 343/1620$ and central mass $343/810$.

FRACCOVER2 §2 gives the layer counts. A column member at row $a$ uses $2k$ vertices of layer $a$, four of each layer strictly between, and two of the middle layer. The central member uses $k+2$ of layer $m-1$ and $k$ of layer $m$. The weights make each of these $m+1$ profiles cost exactly $D$. The masses put load exactly one on each layer. By LP duality on this square system, the two totals agree.

**[exact computation]** `algebra_check` verifies the following for every odd $3\le k\le25$ in exact rationals: the profile equations, the load equations, positivity, and the displayed total. It builds no graph. The closed form reproduces FRACCOVER2's weights and masses at $k=5,7$, and the script asserts this.

## 2. Validity at $k=9$

**[paper proof]** FRACCOVER2 §1's argument applies unchanged. Every non-h-perfect induced subgraph contains an odd-$K_4$ subdivision, and this subdivision is the lift of one in $H=M(9,9)$. If its cost is at most $D-1$, some odd face has cost at most

$$
L=\lfloor(2(D-1)+4\max w)/4\rfloor=8018.
$$

The face plus three parity-constrained arms then costs at least $D$. The script repeats the host assertions of `fraccover2.check`: the embedding, odd route lengths and triangle-freeness.

**[paper proof] Pruned enumeration.** FRACCOVER2's plain depth-first listing of odd cycles of cost at most $L$ does not finish quickly at $k=9$. The new `light_odd_cycles_pruned` returns the same cycles. Fix the least vertex $s$ of the cycle. Let $g(v)$ be the least arrival cost from $s$ to $v$ through vertices greater than $s$, by Dijkstra, and set $b(v)=g(v)-w(v)$. Any closing path from $v$ back to $s$ uses only vertices greater than $s$, so it adds at least $b(v)$. A partial path of cost $c$ ending at $v$ is therefore dropped only when every cycle through it costs more than $L$. Vertices with $g(v)>L$ are never on a light cycle.

**[exact computation]** At $k=3,5,7$ the script asserts that the pruned and plain enumerations give identical cycle lists. At $k=9$ it finds 415 light odd cycles and 26,856 cycle/centre pairs. It runs `fraccover2.parity_distances` and FRACCOVER2's three-arm comparison. The least bound is exactly $D=14580$, so the cover is valid.

**[exact computation] Packing.** `fraccover2.verify_packing` is imported unchanged. It certifies all 162 witnesses with `ep3.check_atom_full`: 4·36 column members and 18 central translates, each with an exact $q\cdot x=\alpha_q+1$ certificate. Every grid vertex has load one, no site has load above one, and the total is $4889/1620$.

## 3. Consequences and scope

- **Terminal instance [paper proof].** MOBTERM_LK §5's $k=9$ terminal graph has this same 1,667-site core. Its other components are single edges and one vertex, and $\nu_{\rm nhp}=1$. As in FRACCOVER2 §2, the cover extends by zero and the packing carries over. So any fractional terminal inequality $\tau^*_{\rm nhp}\le c^*\nu_{\rm nhp}$ needs $c^*\ge4889/1620>3$, up from $267/112$. [MOBTERM_LK §5](MOBTERM_LK.md)
- **Consistency.** At $k=9$ the value lies in FRACCOVER §1's interval: $k(k-1)/(2(2k-1))=36/17\le4889/1620\le9/2$. It is below the integral bound $\tau_{\rm nhp}\ge4$ [MOBTERM_LK].
- **[open]** For odd $k\ge11$ the closed form is only a conjecture. (Update, P9t: [FRACCOVER4](FRACCOVER4.md) confirms it exactly at $k=11$, $38881/10648$; open from $k=13$.) The packing side needs EP2's searched embedding at that $k$ and `check_atom_full` certificates. The cover side needs the light-cycle check, or a paper proof of FRACCOVER2 §1's inequality for these weights. The algebra alone, checked to $k=25$, proves neither. If the conjecture holds, then $\tau^*_{\rm nhp}\sim(1-1/e)k/2\approx0.316k$ on these hosts, still $\Theta(k)$ with $\nu_{\rm nhp}=1$.
- Not re-checked here: integral $\tau_{\rm nhp}$ at $k=9$, and EP4's explicit hosts.

## Reproduce

From this folder, with EP3's existing Python dependencies (scipy):

```sh
python3 -IB fraccover3.py > /tmp/fraccover3.log
cmp /tmp/fraccover3.log fraccover3.log
```

The recorded run took 38 s wall and 86,672 KiB peak RSS. Per-$k$ timings go to stderr: $k=9$ takes 27 s. A second run was byte-identical. The script refuses to run under `-O`. `python3 -IB fraccover3.py 9` checks only $k=9$, after the algebra check.
