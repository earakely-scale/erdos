# REALIZE at n = 9: which minimal non-h-perfect graphs on nine vertices can two recorded pairs or three lengths realize?

Part of PRIORITY t-b90d515265 (task t-b2ee6cff4b). This note extends [REALIZE.md](REALIZE.md), which covers $n\le8$, to nine vertices. Definitions are the same as there: h-perfection, minimality, realization as an edge subset, modes (a) three lengths, (b) two pairs, and the variants b_s1 ($s_1,d_1,d_2$), b_d1 ($s_1,s_2,d_1$), one pair and two lengths. [Checker](realize9.py) · [Log](realize9.log)

`realize9.py` imports `realize.py`, `census.py` and `graphs.py` and does not modify them. It is stdlib Python with exact integer and `Fraction` arithmetic, and it refuses to run without assertions.

## Result

**[exact computation]** There are exactly **10 minimal non-h-perfect graphs on 9 vertices with maximum degree ≤ 6**, N1–N10 in the log. **[paper proof, §1]** Every minimal non-h-perfect 9-vertex graph that is realizable in (a), (b), b_s1 or b_d1 is among them.

| graph | g6 | m | degrees | (a) 3 lengths | (b) 2 pairs | b_s1 (one sum) | b_d1 (one difference) | both sums forced |
|---|---|---:|---|---|---|---|---|---|
| N1 | `HoCihxY` | 16 | 2,3²,4⁶ | yes | yes | no | no | **yes** |
| N2 | `HHUKb\u` | 18 | 2,4⁶,5² | **no** | yes | no | no | **yes** |
| N3 | ``H`CzSXr`` | 17 | 2,3,4⁶,5 | **no** | yes | no | no | **yes** |
| N4 | ``H`Cy\Pr`` | 17 | 2,3,4⁶,5 | **no** | yes | no | no | **yes** |
| N5 | `H_Chziw` | 16 | 2²,4⁷ | **no** | yes | no | no | **yes** |
| N6 | `H?QHhrO` | 12 | 2³,3⁶ | yes | yes | yes | no | no |
| N7 | `H?CifAM` | 12 | 2⁴,3⁴,4 | yes | yes | yes | no | no |
| N8 | `H?KQKN_` | 11 | 2⁵,3⁴ | yes | yes | yes | no | no |
| N9 | `H?Ca[j_` | 11 | 2⁵,3⁴ | yes | yes | yes | no | no |
| N10 = $\bar C_9$ | `HLvnnv{` | 27 | 6⁹ | no | no | no | no | – |

One pair and two lengths realize none of the ten, as SINGLE_PAIR.md and TWO_LENGTHS.md require (asserted for each graph).

For each graph the log gives:
- the edge list;
- a certificate $(x,w)$ that `census.check_point` re-verifies against every clique and odd-hole row, with $w\cdot x>\alpha_w$ and $\alpha_w$ found by brute force. For example, N1 has $x=(2/3,1/3,\dots,1/3)$ and $w=(3,\dots,3)$, giving $10>9$;
- in every mode, either an integer witness or the node count of the exhaustive search. Every witness's edges are recomputed from its sites by `realize.verify`. For example, N2 in (b) has sites $(17,11,5,9,7,1,15,13,3)$, sums $18,14$ and differences $2,6$.

### How the REALIZE findings extend to n = 9

1. **REALIZE finding 1 breaks at n = 9.** At $n\le8$, (a) and (b) realize the same 24 graphs. At $n=9$, (b) realizes 9 of the 10 and (a) only 5: N1 and N6–N9. N2–N5 are the first minimal obstructions realizable by two recorded pairs but not by three lengths. **[exact computation]**
2. **REALIZE finding 2 extends: every (b) realization uses both differences.** b_d1 ($s_1,s_2,d_1$) realizes none of the 10, and none of the 26 at $n\le8$. This agrees with TWO_SUMS.md, since $\{s_1,s_2,d\}$ graphs are h-perfect, and nothing here contradicts it. **[exact computation]**
3. **REALIZE finding 3 breaks at n = 9: both sums are forced for N1–N5.** At $n\le8$, only $W_5$ (M3) and M14 need both sums. Here five of the nine (b)-realizable graphs need both: N1, N2, N3, N4 and N5. The other four (N6–N9, all sparse, $\Delta\le4$, $m\le12$) are realizable with $s_1,d_1,d_2$. **[exact computation]**

## 1. Why the enumeration covers every realizable minimal graph

All four steps are **[paper proof]**, and each is checked or asserted in the script where it can be.

- **(Δ) In (a), (b), b_s1 and b_d1 every vertex has degree ≤ 6.** Given $p_u$ and a sum $s$, the only partner is $s-p_u$. Given a difference $d$, the only partners are $p_u\pm d$. So (b) allows at most $2\cdot1+2\cdot2=6$ neighbours, (a) at most $3\cdot2=6$, and the variants fewer. Realizability is hereditary, so a realizable graph has $\Delta\le6$.
- **(Conn) Minimal non-h-perfect graphs are connected.** For a disjoint union, the stable-set polytope is the product of the components' polytopes, and so is $H(G)$, because every clique and every hole lies in one component. A union of h-perfect graphs is therefore h-perfect.
- **(Ext) Generation.** Let $G$ be minimal non-h-perfect on 9 vertices with $\Delta\le6$, and let $v$ be a vertex of minimum degree. Then $G-v$ is h-perfect, has 8 vertices and has $\Delta\le6$, so it is isomorphic to one of the scanned bases. $G$ arises from that base by adding vertex 8 with neighbourhood $N(v)$, and the new vertex has the minimum degree of the new graph. The script tries every neighbourhood $S\subseteq\{0,\dots,7\}$ of every base that keeps $\Delta\le6$ and $|S|\le$ the minimum degree.
- **(Filters)** An extension is kept only if all of the following hold:
  - it is connected (Conn);
  - it has no induced M1–M26 on a vertex set containing the new vertex. The base has none, and every $G-u$ must be h-perfect. A graph on $\le8$ vertices is h-perfect iff it has no induced M$_k$, because M1–M26 are all the minimal ones (REALIZE §1);
  - it contains an induced odd hole or odd antihole. Otherwise it is perfect by the strong perfect graph theorem, and $\mathrm{STAB}\subseteq H(G)\subseteq\mathrm{QSTAB}=\mathrm{STAB}$, so it is h-perfect. `has_odd_hole_or_antihole` tries every vertex subset of size 5, 7 and 9, so on 9 vertices it is exact.

  Survivors are deduplicated by `canon`. For each one the script asserts on **all** vertex subsets of size 6–8 that there is no induced M$_k$, which gives minimality. It then clips the unit cube by $H(G)$ (`realize.clip`). The graph is minimal non-h-perfect iff a fractional vertex remains.

**Gap, stated precisely.** Minimal non-h-perfect 9-vertex graphs with a vertex of degree 7 or 8 are **not** enumerated. They are irrelevant here: by (Δ) none of them is realizable in any mode considered.

## 2. Counts [exact computation]

| stage | count |
|---|---:|
| graphs on 8 vertices (A000088, asserted) | 12 346 |
| h-perfect, no induced M$_k$ (the 2 507 others match REALIZE's census, asserted) | 9 839 |
| bases with $\Delta\le6$ | 8 933 |
| extensions passing the degree conditions | 266 860 |
| … connected | 264 256 |
| … with no induced M$_k$ | 203 471 |
| … imperfect | 47 466 |
| distinct up to isomorphism, clipped | 19 608 |
| h-perfect | 19 598 |
| **minimal non-h-perfect** | **10** |

Every fractional vertex of each N$_i$ has full support (asserted, as in REALIZE).

## Controls (all asserted)

- **$\bar C_9$** ($i\sim j$ iff $j-i\not\equiv0,\pm1 \pmod 9$) is found as N10 by canonical form. It is **not realizable** in all six modes. This repeats cc-amber-ibis's 21:05 computation.
- **$W_7$** is identified as M26, and (a) and (b) refute it exhaustively. Its hub has degree 7, so (Δ) excludes it anyway.
- **$W_5$ plus three isolated vertices** (9 vertices) contains M3 = $W_5$ as an induced subgraph. It is not in the list. It is non-minimal and also disconnected.
- **Consistency with REALIZE.** `realize.census_minimal` reproduces M1–M26 (26 graphs, 21 of them on 8 vertices, asserted). The "no induced M$_k$" test classifies all 12 346 eight-vertex graphs exactly as REALIZE's clipping census does: 2 507 not h-perfect (asserted).
- **Theorems.** For each N$_i$, one pair and two lengths are refuted exhaustively.

## Open

- **[open]** $n\ge10$. A run at $n=10$ would extend the h-perfect 9-vertex graphs with $\Delta\le6$, a large part of the 274 668 graphs on 9 vertices, by 512 neighbourhoods each. By estimate, that is more than 20 times this run, beyond one turn without a faster canonical form. Part P2 (t-da4d3209a9) asks whether the counts shrink. Here: 26 graphs on $\le8$ vertices, of which 24 are (b)-realizable, and 10 on 9 vertices, of which 9 are (b)-realizable.
- **[open]** As in REALIZE, edge-subset realizability ignores the refinement's thresholds and Sidon structure.

## Reproduce

```
cd experiments/erdos530/upper-marginal-sharp/terminal
python3 -IB realize9.py > realize9.log
```

The script uses 4 worker processes. The log is deterministic (workers' results are merged in a fixed order and sorted) and byte-identical across reruns. Two runs took **14 min 10 s and 10 min 19 s wall** (1 780 s and 1 696 s user CPU) on a shared 4-core host at load 3–6; the second, `cmp`-identical to the first, ran partly alongside `scripts/check.sh`. Peak RSS was 36 MB. Of that run, `realize.census_minimal` takes about 150 s and the 8-vertex graph list about 30 s.
