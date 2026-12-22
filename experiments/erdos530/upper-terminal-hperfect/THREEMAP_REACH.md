# Two-stage reachability of the three-map atoms

**Option (a) [exact computation].** Each of the three final-table inputs in THREEMAP §4 is itself the output set of a preceding ordinary refinement. Feeding that output to the final refinement gives the prescribed TTR or TTT atom as a connected component. All three examples use the original sites, pads and six-site Sidon target. [Published inputs and atom certificates](THREEMAP.md) · [Checker](threemap_chain.py) · [Transcript](threemap_chain.log)

## The preceding refinement [exact computation]

Set $M=5^{16}$ and $m=\sqrt M=390625$. The ordinary level is $\ell=\lceil m^{1/4}\rceil=25$ and the final level is $L=\lceil m^{1/8}\rceil=5$. In each row the checker runs the accepted ordinary refiner on the published set $C\subseteq[1,M]$ with target $I$. It passes the returned $F_1\cup U_1$ to a fresh final run with the same $I$. Only the sites pass between stages. This is the handoff used for the Möbius components in P9f. [Outer covering, §1](../upper-slope/NOTES.md) · [P9f](REACHMOB.md) · [Accepted refiner](../upper-marginal-sharp/terminal/reach_fastrefine.py)

| Host, $g=1$ | Sites in $C$ | Maximum initial pair load | Maximum initial vertex load | Ordinary queries | Final component vertices / edges | $\alpha$ | $x(V)$ |
|---|---:|---:|---:|---|---:|---:|---:|
| TTR | 2,397 | 800 | 2,254 | one rule-4 No | 6 / 9 | 2 | $7/3$ |
| TTT, $k=4$ | 2,397 | 402 | 1,482 | none | 6 / 8 | 2 | $7/3$ |
| TTT, $k=6$ | 2,395 | 403 | 1,483 | none | 8 / 10 | 3 | $10/3$ |

Initially every additive four-set is active. A site's or pair's load counts the four-sets containing it. Rules 1–3 have empty initial graphs and triple families. The ordinary thresholds for rules 4 and 5 are $625$ and $15625$, respectively. The checker enumerates the loads. Both TTT inputs stop immediately. In TTR the only eligible query is the pair $P=\{-1,1\}$ in the host's centred coordinates. Its endpoints lie outside the target, so rule 4 inserts $P$ as an edge. This kills four-sets, the maximum degree is now one, and the ordinary stage stops. All three runs therefore give $F_1=\varnothing$ and $U_1=C$.

**Why the TTR pair reaches 800 [paper proof using the checked counts].** Each zero-sum pair disjoint from $P$ completes it to an additive four-set, as does each disjoint pair at distance two. The zero-sum completions include 399 pads, one mark and the core pair $\{-3,3\}$. The distance-two completions include 397 pads, one mark and the core pair $\{0,2\}$. A disjoint pair cannot have both sum zero and distance two, since these equations determine $P$. The two lists thus give $401+399=800$ distinct four-sets, attaining the enumerated maximum.

## The final component [exact computation]

On $F_1\cup U_1$ the final run reaches its rule-4 threshold of $16L^2=400$ at each of the three marked pairs. It records all six marks in three Yes queries. On TTR the reflection mark $R_0$ comes first and supplies the edge $P$ that had a No origin in the preceding graph. In each row the checker compares **every** final edge and its recorded-pair origin with the host construction. All core edges stay inside $X$, and the graph on $X$ is connected. Every other edge joins the endpoints of a pad.

The checker applies the THREEMAP §2 certificate to the adjacency read from the final run. It checks all clique and induced odd-hole inequalities for $x$, computes $\alpha$ over all stable sets, and obtains the strict gaps in the table. On deleting any vertex, one more vertex deletion makes the graph bipartite. By THREEMAP §2.3 this certifies minimality. [Atom proof and certificates](THREEMAP.md)

**[Open]** A full-chain example must also obtain an ordinary-stage input from the first difference-graph reduction on $[1,M]$, with a target of the required size. On the $4/5$ density row that would require $\lceil4m/5\rceil=312500$ target sites. Even the largest input here has only 2,397 sites. The computation establishes the last two stages for the three displayed parameter choices.

## Reproduction

Run in this directory with the Python standard library and assertions enabled.

~~~sh
python3 -B threemap_chain.py > /tmp/threemap_chain.log
cmp /tmp/threemap_chain.log threemap_chain.log
~~~

The broader bounds for Erdős #530 concern the size of a guaranteed Sidon subset. Phal–Gemini give an upper coefficient strictly below one. Bailleul–Riblet give the lower coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ in the supplied references is the sidon-palomar report of 3 October 2026. Park also proves this coefficient. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [sidon-palomar](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
