# SIGFOLD3 — terminal hosts with $\mu\ge2$: glued wheels (Erdős #530, BOUND P8j, t-0cc24cd6cd)

Follow-up to [SIGFOLD2](SIGFOLD2.md) §4 (the open item "$a\mu$ on terminal graphs"). [Script](sigfold3.py) · [Log](sigfold3.log)

**Question (P8j).** SIGFOLD2 proves $\tau(\mathcal F)\le\sum_\sigma w_\sigma\nu_\sigma\le w^*\min(N,1+a(\mu-1))\,\nu(\mathcal F)$. Every terminal host known so far has $\mu=1$. Is there a terminal host where atoms of distinct signatures share a vertex? Can such overlaps occur $\Theta(m^c)$ times?

**Answer: part (a) is reached.**
1. **Yes, with $\Theta(m^{3/4})$ shared vertices [paper proof + exact computation].** Let $G_2=W_5\vee W_5$ be two five-wheels glued at one rim vertex (11 vertices, 20 edges, $\Delta=6$). DENSITY's "any fixed connected graph" layout for $G_2$ is the output of the unchanged refiner and is terminal. It returns $t=kT=\Theta(m^{3/4})$ isolated copies of $G_2$. Each copy has exactly two atoms, its two wheels, which share the glue vertex. Their signatures are disjoint 10-element sets of translations. So $\mu=2$, $N=2k$, and there are $t$ shared vertices. The script checks this exactly for $k=1,2$ at $L=7,8$ (ordinary table) [exact computation, §3].
2. **For any fixed $h$, $\mu=h$ [paper proof, §2].** Glue $h$ wheels at one rim vertex. The same argument gives $\mu=h$ with $t=\Theta(m^{3/4})$ overlaps.
3. **These overlaps do not move $\sum_\sigma w_\sigma\nu_\sigma$ off $o(m)$ [paper proof, §2].** On these layouts $\nu=\tau=t$ (the glue vertex hits both wheels), $\sum_\sigma\nu_\sigma=ht$ and $w^*\le5h+1$. So $\sum_\sigma w_\sigma\nu_\sigma\le h(5h+1)t=O(m^{3/4})$. The run shows $w^*=10$, $\sum\nu_\sigma=2\nu$ and $\sum w_\sigma\nu_\sigma=15\nu$ for $h=2$.
4. **[open]** Two things remain open: $\mu\to\infty$ on a terminal host, and overlaps whose atoms also have large windows. §4 gives the numbers that block both in DENSITY-type layouts.

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

## 1. The host [paper proof]

[DENSITY](../upper-marginal-sharp/terminal/DENSITY.md) §"Packing S1 or any fixed connected graph" (accepted) applies to any fixed connected graph $G$ on $h_G\ge2$ vertices. Fix the sites $2^i-1$ ($0\le i<h_G$) and one record pair per edge of $G$. For either threshold table and all large $M$, the final refinement then returns $t=\Theta(m^{3/4})$ isolated copies of $G$. Every edge carries its own rule-4 Yes witness, a recorded pair of the same length. DENSITY verifies (T0)–(T2) and (T5) for this layout. The output is where the refinement stops, so it is terminal. The construction needs $\Delta_G<L$, which holds for large $m$ because $G$ is fixed.

Take $G=G_h$: wheels $W^{(1)},\dots,W^{(h)}$, each with a 5-cycle rim and a hub adjacent to all five rim vertices, glued at one common rim vertex $z$. Then $|V(G_h)|=5h+1$, $|E(G_h)|=10h$, $\deg z=3h$ and every other degree is 3 or 5. In the script's indexing ($h=2$), wheel A has rim $0,1,2,3,4$ and hub $5$. Wheel B has rim $0,6,7,8,9$ and hub $10$. The glue vertex is $z=0$.

*Atoms.* $z$ is a cut vertex of each copy, so $\{z\}$ is a clique cutset. Each wheel is 2-connected, and its only clique cutsets would separate the rim, which a hub adjacent to the whole rim prevents. Hence the clique-cutset atoms of a copy are exactly its $h$ wheels. Each is a $W_5$, minimally non-h-perfect (SIGFOLD §3). This is the decomposition `census.atoms` computes, and the script asserts it.

*Signatures.* With sites $2^i-1$, the internal lengths $2^j-2^i$ ($i<j$) are pairwise distinct. So distinct edges of $G_h$ have distinct lengths, and therefore distinct witnesses $T_{s_\ell d}$ within a pool. Different wheels have disjoint edge sets, so their signatures are disjoint, in particular distinct. Pools are separated as in DENSITY (ratio of scales at most $(b+1)/b$). So $N=hk$.

*Multiplicity.* The glue vertex of each copy lies in $h$ atoms of $h$ distinct signatures. Every other vertex lies in one atom. So $\mu=h$, attained at all $t$ glue vertices, and $a=6$.

## 2. Packing, covering and the sum [paper proof]

The atoms of one copy pairwise meet only at $z$. So $\nu=t$ (one atom per copy), $\tau=t$ (delete every $z$), and $\nu_\sigma=T$ for each of the $hk$ signatures. That gives $\sum_\sigma\nu_\sigma=ht$, which matches the local lemma's bound $1+a(\mu-1)=6h-5\ge h$ but is far from it.

*Windows.* Signatures here have no reflections, so $f_\sigma=x$ and $B_\sigma=\max D_\sigma$ (SIGFOLD §2), the longest edge of that wheel, at most the span $s_\ell(2^{5h}-1)$ of one scaled copy. The live set is the copies alone (the record pairs are deleted). Copies are placed at Sidon-indexed starts with radix $2b\max_\ell s_\ell+1$, which exceeds twice the span. So a window meets at most one copy, and $w_\sigma\le5h+1$. Therefore
$$\sum_\sigma w_\sigma\nu_\sigma\ \le\ (5h+1)\,h\,t\ =\ O_h(m^{3/4})\ =\ o(m).$$
The overlaps exist $\Theta(m^{3/4})$ times, but on bounded-size components they cost only the constant factor $h(5h+1)$.

*General remark.* SIGFOLD2's bound $\mu\le\sum_{j\le a}(e\Delta)^j$ is far from tight here: $\mu=h$ with $\Delta=3h$.

## 3. Exact computation [exact computation]

`sigfold3.py` imports `sigfold.py`, `sigfold2.py`, `density.py`, `reach_fastrefine.py` and `census.py` unchanged. For each row it builds `density.make_host(k, T, False, 11, G_2 edges)`, with $T$ the rule-4 cutoff of the ordinary table, and runs the unchanged `reach_fastrefine.refine`. It then asserts:

- the record equals all marked pairs, the steps are the $|{\rm marks}|$ rule-4 Yes steps plus one, and the live set equals the $kT$ copies, each a component;
- each output edge's origin is ("4yes", the recorded pair of its length);
- $(T0)$–$(T2)$ and the rule-5 vertex load exactly as `density.replay` asserts them, with $\max\deg=6<L$;
- each copy induces exactly the edges of $G_2$; `census.atoms` returns exactly the two wheels; both pass `is_w5`; they meet in exactly the glue vertex; their signatures have 10 elements each and are disjoint;
- through `sigfold2.analyse`: exact MILP $\nu,\tau,\nu_\sigma$; SIGFOLD's signature cover with all its assertions; the chain $\tau\le|{\rm cover}|\le\sum w_\sigma\nu_\sigma\le w^*\sum\nu_\sigma$ and $\nu\le\sum\nu_\sigma\le(1+a(\mu-1))\nu$;
- $N=2k$ and $\mu=2$.

| row | U | Δ | atoms | a | N | μ | ν | τ | Σν_σ | w* | Σw_σν_σ | w*(1+a(μ−1))ν | N w* ν |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| G=W5vW5 L=7 ordinary, 1 pool | 539 | 6 | 98 | 6 | 2 | 2 | 49 | 49 | 98 | 10 | 735 | 3430 | 980 |
| G=W5vW5 L=7 ordinary, 2 pools | 1078 | 6 | 196 | 6 | 4 | 2 | 98 | 98 | 196 | 10 | 1470 | 6860 | 3920 |
| G=W5vW5 L=8 ordinary, 1 pool | 704 | 6 | 128 | 6 | 2 | 2 | 64 | 64 | 128 | 10 | 960 | 4480 | 1280 |
| G=W5vW5 L=8 ordinary, 2 pools | 1408 | 6 | 256 | 6 | 4 | 2 | 128 | 128 | 256 | 10 | 1920 | 8960 | 5120 |

These are the first terminal rows with $\mu>1$ (compare sigfold2.log, where only the non-terminal EP $[1,28]$ host had $\mu=2$). The final table at $L=7$, $k=1$ also replays with the same assertions: $t=784$, $\mu=2$, $\sum w_\sigma\nu_\sigma=15\nu$. That run needed 4 min and 13 GB RSS, so it is not in the committed log. It is covered on paper by DENSITY's proof for both tables.

## 4. What is still [open]

- **$\mu\to\infty$.** With DENSITY's sites $2^i-1$, gluing $h$ wheels needs block span $\approx2^{5h}$. The host must fit in $[1,M]$ with $M=m^2=L^{16}$, so $h=O(\log L)=O(\log m)$ at best. Rule 5 also needs $(5h-3)(T-1)<$ the vertex cutoff ($L^3$ in the ordinary table with $T=L^2$, i.e. $h<L/5$), and (T1) needs $3h<L$. Whether $h=\Theta(\log m)$ can be made terminal by a direct argument is not checked here. A Sidon set of sites in place of $2^i-1$ would give span $O(h^2)$ and remove the exponential. Distinct lengths are all DENSITY uses, so $h$ up to about $L/5$ looks possible, but this is not proved here.
  **Update (P8k): [SIGFOLD4](SIGFOLD4.md) proves Sidon sites give $\mu=h_{\max}(L)=\Theta(L)\to\infty$ on terminal hosts [paper proof + exact computation].**
- **Overlap with a large window.** On every DENSITY-type layout $w^*\le$ component size. A non-$o(m)$ sum needs overlapping atoms of distinct signatures, each in an orbit window of size $\omega(1)$, so a component of unbounded size. ORBIT_WINDOW's large-window host has $N=\mu=1$, and its reachability is P8h. Combining the two is the remaining route. It is not attempted here (no overlap with P8h).
- **Part (b)**, a bound $\mu=O(1)$ under (T0)–(T5), is **false** for every fixed constant by §2. A bound $\mu=O(\log m)$ or $\mu=o(L)$ is [open].

## Reproduce

```sh
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB sigfold3.py > /tmp/erdos530-sigfold3.log
cmp sigfold3.log /tmp/erdos530-sigfold3.log
```

The full run took 9 s wall time and 359,692 KiB peak RSS (GNU time) on the shared machine.
