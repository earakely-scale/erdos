# Full-chain reachability of ORBIT_WINDOW's host: a load reduction (Erdős #530, P8h)

This follows up the **[open]** lines of [ORBIT_REACH](ORBIT_REACH.md) (summary and §3). They ask whether a full chain can output the host of [ORBIT_WINDOW](ORBIT_WINDOW.md). A full chain here means the first difference-graph reduction from $[1,M]$, then the ordinary stage with a Sidon target of size $\ge cm$, then the final refinement. The host is one $W_5$ plus $P$ middle unit pairs, $P\ge m/32$ asymptotically.

**Outcome: option (c).** No construction (a) and no obstruction (b) is claimed.

- **[paper proof]** Any full-chain realization forces at least $P-1$ middle sites outside the target to survive **both** refinement runs. Each such site $x$ then satisfies REACHDENSE's survival bound (L) at the ordinary stage. Combined with the (T0) record bound, this gives $\psi_I(x)=O(m^{7/8})$ (Proposition 1).
- **[paper proof]** So reachability reduces to the smaller question (Q) of §2. Can a Sidon target of size $\ge cm$ in $[1,M]$ have $\Theta(m)$ disjoint unit pairs whose outside sites all have $I$-quad load $O(m^{7/8})$, instead of the mean load $\ge c^3m/6$? If (Q) fails for every target, the host is unreachable (b). If (Q) holds, the remaining steps are the same **[open]** first-reduction step as in [REACHMOB](REACHMOB.md) and [THREEMAP_REACH](THREEMAP_REACH.md).
- **[exact computation]** At ORBIT_WINDOW's row $L=6$, the 332 middle sites were tested against the dense Erdős–Turán target $I_{ET}$ ($|I_{ET}|/m=0.7071$) at five translates of the host. Every site has $\psi\ge0.0608m$, which is above the ordinary $T_5=\ell^3$. So at the ordinary stage each site needs at least 3,689 recorded points among its $I$-quad partners. At this row, both the record-bound allowance and (R4) are vacuous (§3).
- **[open]** Question (Q), and the full chain.

[Script](orbit_reach2.py) · [Log](orbit_reach2.log)

## 1. What a realization forces [paper proof]

**Setting.** This is the chain of [upper-slope §1](../upper-slope/NOTES.md), with the handoff used in REACHMOB, REACHIND and ORBIT_REACH §1:

- The ordinary five-rule table runs at $\ell=\lceil m^{1/4}\rceil$ on a container $C_1$ with $|C_1|\le6m^{9/8}$. Its target is a Sidon $I\subseteq C_1$ with $|I|\ge\lceil cm\rceil$, where $c=4/5$ on the finite row.
- The final table runs at $L=\lceil m^{1/8}\rceil$ on $C_2=F_1\cup U_1$, with the same $I$.
- Records satisfy $F_1,F_2\subseteq I$.
- "The host is realized" means that its wheel and the $P$ middle edges form an induced subgraph of the final graph on live sites $U_2$, after an arbitrary translation of the host. Dilations are excluded because the middle pairs have length one.

**Proposition 1.** In any such realization:

1. At most one middle pair lies inside $I$. So at least $P-1$ middle sites $x$ satisfy $x\notin I$.
2. Every such $x$ lies in $U_1$ and in $U_2$. It survives both runs.
3. Every such $x$ satisfies
   $$\psi_I(x)\ \le\ \ell^3+15\,r^{(1)}_x+3\ell-4\ \le\ \ell^3+1080\,m^{7/8}+3\ell-4, \tag{1}$$
   where $r^{(1)}_x=|F_1\cap N_I(x)|$ as in REACHDENSE (L), and $\psi_I(x)$ counts the $I$-quads of $x$. The final run gives the same bound with $(1024L^3,L,F_2)$ in place of $(\ell^3,\ell,F_1)$.
4. All but at most $k_0+72m^{7/8}=O(m^{7/8})$ middle pairs are edges of the ordinary-stage graph ((R4) of ORBIT_REACH).

*Proof.*

1. Two middle pairs inside $I$ would give two disjoint pairs of $I$ with difference one, which contradicts Sidonicity.
2. A middle site is live in the final output, so $x\in C_2=F_1\cup U_1$. Since $F_1\subseteq I$ and $x\notin I$, we get $x\in U_1$. It also survives the final run, so $x\in U_2$.
3. REACHDENSE §1's local form (L) holds for every run of either table whose input contains $I$ and every surviving $x\notin I$. Apply it to the ordinary run, which has $T_1=\ell$ and $T_5=\ell^3$. Then $r^{(1)}_x\le|F_1|\le12|C_1|/\ell\le72m^{7/8}$ by (T0). The final run's input $C_2$ also contains $I$, because by REACHDENSE §1 (iv) points of $I$ leave $U_1$ only by being recorded. For the final table, `reach_fastrefine.thresholds` gives $T_1=L$ and $T_5=1024L^3$.
4. This is ORBIT_REACH (R4) verbatim. $\square$

Since $\ell^3=O(m^{3/4})$, (1) says $\psi_I(x)=O(m^{7/8})=o(m)$ for at least $P-1\ge m/32-1$ sites. The middle sites come in disjoint unit pairs. In ORBIT_WINDOW's construction they also lie in one band of width at most $6p^2+1\approx6M/1024$ at offset $H\approx M/4$. Item 4 is compatible with item 3: one unit record Yes supplies the matching (ORBIT_REACH §4 control). So item 4 gives no contradiction by itself.

**Mean load [paper proof].** For a Sidon $I$,
$$\sum_{x\notin I}\psi_I(x)=|I|\binom{|I|-1}{2}.$$
To see this, map each pair $(a,\{b,c\})$ with $a\in I\setminus\{b,c\}$ to $x=b+c-a$.

- $x\notin I$: otherwise $x+a=b+c$ inside $I$ with $\{x,a\}\ne\{b,c\}$, which Sidonicity forbids.
- The map counts each $I$-quad of $x$ once: for fixed $x$ and $a$, the pair $\{b,c\}$ is fixed by its sum.

All such $x$ lie in an interval of length $<3M$. So the mean of $\psi_I$ over that interval exceeds $|I|(|I|-1)(|I|-2)/(6M)\approx c^3m/6$. Condition (1) therefore asks for $\Theta(m)$ sites of load $o(m)$. That is a vanishing fraction $\Theta(1/m)$ of $[1,M]$, so averaging alone cannot exclude it. This is the same limitation as ORBIT_REACH §1's counting route.

## 2. The reduced question [open]

**(Q)** For large $m$, is there a Sidon $I\subseteq[1,M]$ with $|I|\ge\lceil cm\rceil$ and $P\ge m/32$ disjoint unit pairs $\{a,a+1\}$, inside an interval of width $o(M)$, such that each pair has a site $x\notin I$ with $\psi_I(x)\le\ell^3+1080m^{7/8}+3\ell$?

- **If (Q) fails for every such $I$:** Proposition 1 shows that no full chain realizes ORBIT_WINDOW's host. That gives (b), and the same holds for any host with $\Theta(m)$ live middle unit pairs.
- **If (Q) holds:** a realization still needs the following, as in the [open] items of REACHMOB and THREEMAP_REACH:
  - a first-reduction container $C_1\supseteq I\cup H$ with $|C_1|\le6m^{9/8}$;
  - an ordinary run whose records meet each $N_I(x)$ often enough, with $\Omega(\psi_I(x)/15)$ records per site;
  - a final run that rebuilds the wheel.

The Bose–Chowla, Singer and Ruzsa images of [REACHDENSE3](REACHDENSE3.md)–[REACHDENSE8](REACHDENSE8.md) are the natural candidates for $I$. The only loads measured so far are against the Erdős–Turán set $I_{ET}$ (REACHDENSE §2 for the Möbius core, §3 here for the middle band). They are $\Theta(m)$ at every tested site.

- **Follow-up (P8o):** [ORBIT_REACH3](ORBIT_REACH3.md) measures the loads against Bose–Chowla and Singer targets at $L=6$. They are $\Theta(m)$ at every middle site and above both stages' $T_5$. It also proves the mod-$N$ Bose load exactly. The integer-lift lower bound and the general-$I$ case of (Q) stay [open].

## 3. Loads at the $L=6$ row [exact computation]

[orbit_reach2.py](orbit_reach2.py) imports `orbit_reach.orbit_host` (the host of ORBIT_REACH §4 Part B), `reachdense.ErdosTuran`/`brute_check` and `reach_fastrefine.thresholds`, all unchanged. The $\psi$ formula is first re-asserted against brute force for $p=5,7,13$. The script takes $I_{ET}=\{2pk+(k^2\bmod p)+1\}$ with $p=1{,}187{,}657$, the largest prime with $2p^2\le M$. As in REACHDENSE, $I_{ET}$ does not hold the host's marks. It only illustrates the load sizes a dense target imposes. The row has $m=6^8=1{,}679{,}616$, $\ell=36$, $P=166$, and $\lceil4m/5\rceil=1{,}343{,}693>|I_{ET}|$.

Each translate shifts the host by $t$. The five translates are $t=0$ and $t=k\cdot(M-\max H)/4$ for $k=1,\ldots,4$.

| $t$ | middle sites in $I_{ET}$ | $\min\psi$ | $\max\psi$ | mean $\psi$ | $\min\psi/m$ |
|---|---:|---:|---:|---:|---:|
| 0 | 0 | 102,087 | 308,154 | 204,919.0 | 0.0608 |
| 176,315,206,660 | 0 | 105,956 | 319,088 | 213,827.1 | 0.0631 |
| 352,630,413,320 | 0 | 108,792 | 327,427 | 219,084.3 | 0.0648 |
| 528,945,619,980 | 0 | 110,780 | 332,498 | 221,202.0 | 0.0660 |
| 705,260,826,640 | 0 | 111,539 | 334,330 | 221,373.6 | 0.0664 |

What the table shows:

- All 332 sites at every translate exceed the ordinary $T_5=46{,}656$.
- By (L), each would need $r^{(1)}_x\ge\lceil(102{,}087-46{,}656-108+4)/15\rceil=3{,}689$ recorded partners at the ordinary stage to survive.
- The final $T_5=1024\cdot6^3=221{,}184$ is larger than many of these loads. So at this row the final stage alone forces no records.

**Vacuous bounds at this row.** With the full (T0) bound $|F_1|\le12\cdot6m^{9/8}/\ell$, the allowance (1) is $302{,}377{,}640$ at the ordinary stage and $201{,}775{,}118$ at the final stage. No site exceeds it. (R4)'s exception bound is $20{,}573{,}003>P$. So at $L=6$ only the local form with actual record counts has force. Proposition 1 bites only asymptotically, where $1080m^{7/8}=o(m)$.

**Reproduce.** From this directory:

```sh
python3 -B orbit_reach2.py > /tmp/orbit_reach2.log
cmp /tmp/orbit_reach2.log orbit_reach2.log
```

Run time was 112 s wall, with 357 MB peak RSS (GNU time). Assertions must be enabled. The script refuses `-O`.
