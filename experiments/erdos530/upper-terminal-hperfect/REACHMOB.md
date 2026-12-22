# The preceding refinement preserves the Möbius host

**Option (a) [exact computation].** At the chain's actual levels, each of the published final-table hosts for $k=3,5$ passes intact through the preceding ordinary refinement. Its output feeds the final refiner directly. Both final graphs contain the entire routed Möbius subdivision as a connected component on its prescribed sites. A second pair of examples has four rule-4 Yes answers in **each** stage. [Published hosts](MOBTERM.md) · [Two-stage checker](reachmob.py) · [Transcript](reachmob.log)

## The two stages [exact computation]

Write $m=\sqrt M$, $\ell=\lceil m^{1/4}\rceil$ and $L=\lceil m^{1/8}\rceil$. Run the ordinary five-rule table at $\ell$, pass its output set $F_1\cup U_1$ to a fresh run of the final table at $L$, and use the same eight-site Sidon target $I$ in both calls. Both runs use the same integer coordinates in $[1,M]$. The graph and stored constraints belong to the individual run. This is the handoff in the second reduction of [upper-slope §1](../upper-slope/NOTES.md) and the two-refinement question of [CHAIN2](CHAIN2.md).

| Input | $k$ | $M$ | $(\ell,L)$ | Input sites | Ordinary queries | Final queries | Vertices / edges of the Möbius component |
|---|---:|---:|---:|---:|---:|---:|---:|
| Published | 3 | $7^{16}$ | $(49,7)$ | 6,108 | 0 | 4 | 161 / 167 |
| Published | 5 | $7^{16}$ | $(49,7)$ | 5,754 | 0 | 4 | 487 / 507 |
| Both stages active | 3 | $26^8$ | $(26,6)$ | 5,244 | 4 | 4 | 161 / 167 |
| Both stages active | 5 | $26^8$ | $(26,6)$ | 4,890 | 4 | 4 | 487 / 507 |

On the published inputs the preceding stage stops on its first eligibility test, with $F_1=\varnothing$ and $U_1=C$. This uses the original pads and the original records at scale $\lfloor 7^{16}/12\rfloor$. On the other inputs the preceding stage records all eight marks, so $F_1=I$ and $U_1=C\setminus I$. Passing only $U_1$ would lose every mark required by the second run. The checker passes the union returned by the first run and verifies the query order, edge set and recorded-pair origin of each edge. In each final graph the edges on $X$ are exactly the consecutive pairs of EP2's odd paths. A traversal from the least site of $X$ recovers precisely $X$. All remaining edges join the two endpoints of a single pad.

For the active rows take the original $X$, relations and four marked pairs of MOBTERM §1 with $A=\lfloor M/12\rfloor$. The two rule-4 thresholds are $26^2=676$ and $16\cdot6^2=576$. If $x_c$ routed edges have relation $c$, give that class $676-x_c$ pad pairs. In MOBTERM class order let $e_j$ be its Erdős–Turán indices and $h=\max_j e_j$. Put the pad centres at $t_j=149(h+e_j)$. Use $(-t_j+s,t_j)$ for a sum $s$ and $(t_j,t_j+d)$ for a length $d$. The translation and dilation preserve Sidonicity of the centres. The spacing 149 gives an explicit finite placement for these rows. The script checks its separation from the marks and runs the refiner on **all** additive four-sets, including those spanning different classes. Finally it translates the minimum to 1 and places the dummy at $M$. Each active run produces exactly 2,704 edges, each tagged with its own mark.

## Terminal properties [exact computation and counting]

The checker verifies the following on all eight outputs. The two stages' ordinary and final budgets come from [upper-slope §1](../upper-slope/NOTES.md) and [terminal properties §1](../upper-marginal-sharp/terminal/NOTES.md).

- **(T0), (T1).** The input to the ordinary stage has at most $\lfloor6m^{9/8}\rfloor$ sites. The output in either stage has $|U|\le24m$, $|F|\cdot\mathrm{level}\le12|C|$, and degree below both its own threshold and $L$.
- **(T2), (T2′).** All additive four-sets of the input together fit the budget $Q=24mL^3$. Every ordered progression is determined by its two endpoints, and $|U|^2\le1040w^{25}$ for $w=m^{1/16}$. At the ordinary stage the checker also tests its own $Q_1=n_0\ell^3$ and progression bound $\sqrt{39n_0^3\ell}$ with $n_0=\lfloor6m^{9/8}\rfloor$.
- **(T3).** For each output the script sorts the sums and the positive differences of all unordered nonedge pairs. If the peak multiplicities are $r_s,r_d$, every independent set has ordered sum multiplicity at most $2r_s+1$ and nonzero difference multiplicity at most $r_d$. Its excess is at most $\binom{|U|}{2}\le4Q$. The multiplicity budgets are $3\ell^2$ at the ordinary stage and $12m^{1/4}$ at the final stage. On the active rows **both** outputs also meet the final budget of 312. The original idle outputs use the ordinary budget. For instance, each of their sum classes 0 and 5 in centred coordinates already has 784 core and pad pairs before any edges are added.
- **(T4).** There are at most $|U|^2$ incidences to discard. This fits the term $96\cdot24^3 M/w^4$ of the explicit final allowance on every row, and $100Q_1$ of the ordinary allowance on the preceding outputs. After discarding these incidences the required distance conditions hold.
- **(T5).** The accepted refiner checks every edge origin. The independent comparison to the intended graph also verifies the exact marked pair for each core and pad edge. The idle graphs have no edges.

## A sufficient size condition [paper proof]

Let $M=L^{16}$ with integer $L\ge2$. **Every input of size $n\le L^3$ is an idle input to the preceding ordinary refinement at $\ell=L^2$.** Indeed, for any three distinct sites $a,b,c$ the fourth site of an additive four-set is one of $a+b-c,a+c-b,b+c-a$. For a fixed pair this gives at most $3(n-2)/2$ four-sets, counting each through its two other sites. For a fixed vertex it gives at most $\binom{n-1}{2}$ four-sets, counting each three times by choosing two of the other sites. Inputs with fewer than four sites have zero loads. The two bounds are strictly below $L^4=\ell^2$ and $L^6=\ell^3$. The initial graph and triple family are empty, so all five rules are ineligible for every choice of Sidon target in the input.

For a fixed routed core of size $n_X$, MOBTERM adds at most $4\cdot16L^2$ pairs, eight marks and a dummy. Thus $n_X+128L^2+9\le L^3$ suffices to prepend the idle stage to **any successful final run** on such a host. In particular the separated-pad construction works for every sufficiently large $L$ for each fixed core satisfying its hypotheses. The size test is sufficient only. The published rows in the table exceed $7^3$ and are certified by the direct replays. [Separated-pad theorem, §§1–4](MOBTERM_LK.md)

**[Open]** For reachability from the full interval, the first difference-graph reduction must supply a suitable input to this ordinary stage with a target of the required density. The sufficient size regime above has $n/m\le L^{-5}$. On all four finite rows even the whole displayed input is smaller than $\lceil4m/5\rceil$. A full-chain witness on that finite-density row would need a larger input and a Sidon target of that size whose two subsequent runs preserve the component. The width and density estimates for preceding outputs are given in [BOUND §4](BOUND.md) and [ORBIT_REACH §§1–3](ORBIT_REACH.md). [REACHDENSE](REACHDENSE.md) proves that a surviving core site loses at most $15|F|+3T_1-4$ of its four-sets with three target points, finds every $k=3$ core site above the ordinary $T_5$ against a density-$1/\sqrt2$ Erdős–Turán set at both rows, and states the remaining step as [open].

## Reproduction

From this directory, with Python, NumPy and SciPy installed, run

```sh
python3 -B reachmob.py > /tmp/reachmob.log
cmp /tmp/reachmob.log reachmob.log
```

The replay took 5 min 5 s and peaked at 4,599,736 KiB RSS. Its stdout matched the committed log byte for byte.

The reference bounds for Erdős #530 concern the largest guaranteed Sidon subset. Phal–Gemini proved an upper coefficient below one. Bailleul–Riblet proved the lower coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ identified in the supplied references is the sidon-palomar report of 3 October 2026. Park also proved that lower coefficient. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
