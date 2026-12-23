# The eleven-row Möbius host matches the closed form

Erdős #530, BOUND P9t (t-89ba0704b3). This note follows [FRACCOVER3](FRACCOVER3.md) and uses the same definitions. [Script](fraccover4.py) · [Run log](fraccover4.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (b) [paper proof + exact computation].** On EP2's eleven-row host $G=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` (2,473 sites),

$$
\tau^*_{\rm nhp}(G)=\frac{38881}{10648}\approx3.6515
=\frac{11}{2}-\frac{121}{24}\Big(\frac{9}{11}\Big)^{5},
$$

which is FRACCOVER3's conjectured closed form at $k=11$. The conjecture is confirmed at $k=11$ and not refuted. Options (a) and (c) are not given.

| $k$ | Layer weights $w_0,\ldots,w_5$ | $D$ | Cutoff $L$ | Light odd cycles | Cycle/centre pairs | Witnesses | $\tau^*_{\rm nhp}$ |
|---:|---|---:|---:|---:|---:|---:|---:|
| 11 | $6561, 8019, 9801, 11979, 14641, 14641$ | 351,384 | 190,332 | 1,739 | 175,274 | 297 | $38881/10648$ |

## 1. Method

`fraccover4.py` imports `fraccover3.py` unchanged and calls `fraccover3.check(11, closed_form(11))`. The proof structure is that of FRACCOVER3 §2, with $k=11$ in place of $k=9$.

- **Weights and masses [paper proof].** FRACCOVER3 §1's closed form at $k=11$, $m=5$: $w_d=9^{4-d}11^d$ for $d<5$, $w_5=w_4$, $D=24\cdot11^4$. The column-family masses are $1,\ 9/11,\ 81/121,\ 729/1331$, then $2187/10648$ for the last family and $2187/5324$ for the 11 central translates.
- **Cover validity [paper proof + exact computation].** FRACCOVER2 §1's argument: a cover violation gives an odd-$K_4$ subdivision of $H=M(11,11)$ of weight $\le D-1$, hence an odd face of cost at most $L=190{,}332$ plus three parity-constrained arms. `fraccover3.light_odd_cycles_pruned` lists all 1,739 light odd cycles (its pruning is proved in FRACCOVER3 §2 and was asserted equal to the plain listing at $k=3,5,7$). For all 175,274 cycle/centre pairs, every contact triple and both parities, the face plus three arms costs at least $D$, and the least bound equals $D=351{,}384$ exactly (integers).
- **Packing [exact computation].** `fraccover2.verify_packing`, unchanged, certifies all 297 witnesses ($5\cdot55$ column members and 22 central translates) with `ep3.check_atom_full`, each with an exact $q\cdot x=\alpha_q+1$ certificate. Every witness has cover weight exactly $D$, every grid vertex has load exactly one, no site has load above one, and the total is $38881/10648$ in `Fraction`s.
- The host checks of `fraccover2.check` are repeated: embedding, odd route lengths ($\ge3$ edges), triangle-freeness.

Cover total $=$ packing total, so by LP duality both are optimal.

The script also asserts, before $k=11$, that `closed_form(k)` equals the proved values $9/8,\ 7/4,\ 267/112,\ 4889/1620$ at $k=3,5,7,9$, and reruns `fraccover3.algebra_check(25)`.

## 2. Cost

**[exact computation]** One run: 240 s wall, 93,920 KiB peak RSS, single core. Almost all of it is the three-arm comparison over 175,274 cycle/centre pairs. Growth from $k=9$: light cycles $415\to1{,}739$, pairs $26{,}856\to175{,}274$, time $27\to240$ s. At this rate $k=13$ would take on the order of half an hour; it was not run.

## 3. Consequences and scope

- **Host only.** The value is for the host $G$ itself. FRACCOVER3 §3 transfers its $k=9$ value to MOBTERM_LK §5's $k=9$ terminal graph. No $k=11$ terminal graph is built or checked here. (Update, P9x: [MOBTERM_LK2](MOBTERM_LK2.md) builds one at level $L=13$ with this 2,473-site core, all other components single edges or one vertex, and $\nu_{\rm nhp}=1$, so the zero-extension argument gives $c^*\ge38881/10648>3.65$.)
- **[open]** For odd $k\ge13$ the closed form is still a conjecture. What is missing is a paper proof of FRACCOVER2 §1's cover inequality for these weights at every odd $k$ (no light odd face plus three parity arms below $D$), together with the packing for every $k$ via EP3's column-family placement. The rows $k=3,\ldots,11$ and the algebra to $k=25$ support it but prove neither side in general. **Update:** [FRACCOVER5](FRACCOVER5.md) proves the packing side on paper for every odd $k$, using EP4's host, which exists for all odd $k$. It also settles $k=13$ exactly; EP2's router has no $k=13$ host. Only the cover inequality for $k\ge15$ is still [open], and FRACCOVER5 §3 states it as a single lemma.
- Not re-checked: integral $\tau_{\rm nhp}$ at $k=11$, EP4's hosts.

## Reproduce

From this folder, with EP3's existing Python dependencies (scipy):

```sh
python3 -IB fraccover4.py > /tmp/fraccover4.log
cmp /tmp/fraccover4.log fraccover4.log
```

The timing line goes to stderr. A second run was byte-identical. The script refuses to run under `-O`. `python3 -IB fraccover4.py K` checks another odd `K` against the closed form; this needs `fraccover3.check` to succeed at that `K`.
