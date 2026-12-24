# MOBTERM_LK at k = 11: a terminal graph on the 2,473-site core

Erdős #530, BOUND P9x (t-6851288414). This note follows [MOBTERM_LK](MOBTERM_LK.md) and uses its notation and level rule (1). It answers the [open] item in [FRACCOVER4 §3](FRACCOVER4.md). [Script](mobterm_lk2.py) · [Run log](mobterm_lk2.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer [paper proof + exact computation].** Level $L=13$ works for EP2's eleven-row core $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, with $|X|=2473$ and $D=191$. The final refiner, run on the padded input, gives four Yes queries and no deletions. Its terminal graph is the induced four-relation graph on $X$, plus 8,233 disjoint pad edges and one isolated dummy. So $\nu_{\rm nhp}=1$, and any fractional terminal inequality $\tau^*_{\rm nhp}\le c^*\nu_{\rm nhp}$ needs
$$
c^*\ \ge\ \frac{38881}{10648}\ >\ 3.65 ,
$$
up from $4889/1620$ at $k=9$.

## 1. The level [paper proof + exact computation]

MOBTERM_LK §1 applies to every nonempty core with $3D\le|x|<W_k$. The script asserts this window for all 2,473 sites ($D=9\cdot21+2=191$). On $X$ the largest pair-sum multiplicity is $r_s=505$ and the largest positive-difference multiplicity is $r_d=1776$, so $R=2281$ and $(n-1)R/3=1{,}879{,}544$. Rule (1) at each level up to 16:

| $L$ | $T_4=16L^2$ | $T_5=1024L^3$ | $R<T_4$ | $(n-1)R<3T_5$ | $4H<A$ |
|---:|---:|---:|:-:|:-:|:-:|
| 7 | 784 | 351,232 | no | no | no |
| 8 | 1,024 | 524,288 | no | no | yes |
| 9 | 1,296 | 746,496 | no | no | yes |
| 10 | 1,600 | 1,024,000 | no | no | yes |
| 11 | 1,936 | 1,362,944 | no | no | yes |
| 12 | 2,304 | 1,769,472 | yes | **no** | yes |
| **13** | **2,704** | **2,249,728** | yes | yes | yes |
| 14–16 | | | yes | yes | yes |

The first passing level is $L=13$. It is chosen by `mobterm_lk.choose_level`, unchanged, and the table is computed separately in `level_table` (the two agree, asserted).

| $k$ | $L$ | $n$ | pad pairs | pair load upper bound / $T_4$ | vertex load upper bound / $T_5$ |
|---:|---:|---:|---:|---:|---:|
| 11 | 13 | 2473 | 8233 | 2281 / 2704 | 1879544 / 2249728 |

This row extends MOBTERM_LK §5's table. The pads per class are 2,279 (sum 0), 2,279 (sum 5), 2,504 (length 1) and 1,171 (length 191). The core has 425, 425, 200 and 1,533 edges in those classes, so each class has exactly $T_4=2704$ designated pairs. $B=115141$, $|C|=18948$ including the eight recorded sites, and the shift is $221805536394393624<2^{63}$.

## 2. What is checked [exact computation]

`mobterm_lk2.py` imports `mobterm` and `mobterm_lk` and copies no code from them. Its k=11 driver mirrors `mobterm_lk.run` and calls these unchanged functions:

- `check_record_exceptions`: the 36 recorded pair sums and the excluded values of $D$ ($191\equiv11\pmod{18}$ is not among them).
- `check_band`: the translated indices are Sidon, with all positive differences distinct, and $\max<2\min$.
- `separated_host`: every pad's digit and remainder, its class, $x_c+m_c\ge T_4$ per class, $4\max|X\cup\text{pads}|<A$, the shift and the dummy bound.
- `check_pad_quads`: an independent sort of all $\binom{18940}{2}$ pair sums of $U$. It finds 145,971,849 four-sets, which is exactly $132{,}728{,}403$ on $X$, plus $4{,}233{,}093$ mixed, plus $9{,}010{,}353$ pad-only. So every four-set touching a pad contains a designated edge.
- `check_queries`: every completion of every two recorded sites. The four queries are lexicographically first and eligible in turn, and each inserts exactly its class (10,816 edges, 2,583 on $X$). Nothing involving a record is left afterwards.
- `check_terminal_estimates`: (T0)–(T4) at $L=13$, $N_U=18940$.

The script also asserts that the edges on $X$ number 10,816 − 8,233. It checks that the pad edges are vertex-disjoint and avoid $X$, and that $U$ is exactly $X$, the pad endpoints and the dummy. The maximum degree is 4, and the dummy has degree 0. As at $k=9$, the full refiner `reach_fastrefine.refine` is not run. The query certificate and the four-set count certify the outcome, by MOBTERM_LK §§2–3.

**Cost.** Three full runs took 72–80 s wall time each (single core, host load about 5), with a peak RSS of 5.48 GB. The outputs were byte-identical (`cmp`). About 45 s of each run is `embed_mobius(11,…)`.

## 3. The terminal graph and the transfer

- **Components [paper proof, from §2].** MOBTERM_LK §3 shows that the terminal graph is the induced four-relation graph on $X$, the disjoint pad edges, and the isolated dummy. The checks in §2 instantiate it at $k=11$, $L=13$.
- **$\nu_{\rm nhp}=1$ [paper proof + cited exact].** EP2 §2 proves that any two odd cycles of the core meet, for every odd $k$. Edges and isolated vertices are h-perfect, so every minimal non-h-perfect induced subgraph lies in the core, and $\nu_{\rm nhp}\le1$. FRACCOVER4's 297 witnesses are certified non-h-perfect by `ep3.check_atom_full`, so $\nu_{\rm nhp}=1$. [EP2 §2](EP2.md) · [FRACCOVER4 §1](FRACCOVER4.md)
- **Fractional transfer [paper proof].** As in FRACCOVER2 §2 and FRACCOVER3 §3, FRACCOVER4's optimal cover extends by zero to the other components, and its packing carries over unchanged. So $\tau^*_{\rm nhp}=38881/10648$ on this terminal graph, and $c^*\ge38881/10648$. The integral number satisfies $\tau_{\rm nhp}\ge\lceil\tau^*_{\rm nhp}\rceil=4$.
- **Integral transfer [paper proof + cited exact].** Founder's P9w (t-3328b64fa6) is accepted: $\tau_{\rm nhp}(G[X])=10$ on this same core ([MOBTERM_TAU5 §2](MOBTERM_TAU5.md)). By the component argument written out in [MOBTERM_TAU6 §4](MOBTERM_TAU6.md), $\tau_{\rm nhp}=10$ on this terminal graph, so any universal $c$ with $\tau_{\rm nhp}\le c\,\nu_{\rm nhp}$ must be at least 10.

## 4. Scope

- **Smaller levels [exact computation, remark].** $L\le11$ fails $R<T_4$. With exact loads instead of $R$, the largest number of four-sets on $X$ through one pair is $2269>1936=T_4(11)$. This counts all four-sets, not only edge-free ones, so the rule-(1) route cannot reach $L\le11$. At $L=12$, only the sufficient vertex test fails. The exact maximum number of four-sets on $X$ through one site is $420{,}057$, far below $T_5(12)=1{,}769{,}472$, and the exact pair maximum 2269 is below $T_4(12)=2304$. The $L=12$ host was later built and checked: it works, and no $L\le11$ host with $G[X]$ induced and no stored triples does ([MOBTERM_LK3](MOBTERM_LK3.md), P9ad). MOBTERM_LK's rule picks $L=13$.
- **[open]** As at $k\le9$, the question of whether the earlier covering stages supply this final-refinement input stays open ([MOBTERM_LK §5](MOBTERM_LK.md)). So does the closed form of $\tau^*_{\rm nhp}$ for $k\ge13$ ([FRACCOVER4 §3](FRACCOVER4.md)).
- No Lean changes.

## Reproduce

From this folder, with NumPy and SciPy (EP2's dependencies) installed:

```sh
python3 -B mobterm_lk2.py > /tmp/mobterm_lk2.log
cmp /tmp/mobterm_lk2.log mobterm_lk2.log
```

The timing and RSS line goes to stderr. The run ends with `ALL CHECKS PASSED`, and it refuses to run under `-O`.
