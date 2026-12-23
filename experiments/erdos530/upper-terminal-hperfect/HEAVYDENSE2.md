# Dense packings with general bases can have no four-sets at all (Erdős #530, P1i)

This note addresses [HEAVYDENSE](HEAVYDENSE.md) §4 item 2, the dense-packing branch, and reaches **(b)** at parameter-scaled size. With general bases (not multiples of $Q$), a Sidon-including-doubles $D'$, and a packing (P) with $t\ge n^2/400$ and $t\ge m/200$, the wheel set $X$ can be a **Sidon set including doubles in $\mathbb Z$**. Then $X$ has no additive four-set at all, so every wheel site has stray load $0<T_5$. The script asserts all of this exactly for $p\in\{17,19,23,29,31,37\}$. The asymptotic statement $t=\Theta(m)=\Theta(n^2)$ for all large $p$ rested on one counting step, stated in §3. That step is now proved in [HEAVYDENSE3_K](HEAVYDENSE3_K.md) (P1k): $K\le30(p+1)$. The helper/booster branch of item 2 is not touched. Script: [heavydense2.py](heavydense2.py), log: [heavydense2.log](heavydense2.log).

Notation is that of HEAVYDENSE §1, with $u_b:=\beta_b$ (no $Q$): sites $\beta_b+d_i$ ($i\in S_b$, $|S_b|=6$), with (U) distinct bases, (P) index sets pairwise sharing $\le1$ index, $M=\max X$, $m=\sqrt M$, $L=\lceil m^{1/8}\rceil$. The offsets $D'$ form a Sidon set including doubles, but **not** the CHAIN2 ruler. Whether the ruler itself admits such a layout is not addressed.

## 1. Idea [paper proof]

Put $q=p^2$, $F=\mathbb F_{q^2}=\mathbb F_{p^4}$, $N=q^2-1$, $\theta\in F\setminus\mathbb F_q$ and $\ell_0=\theta+\mathbb F_q$. Bose (1942): $\{\log\,z: z\in\ell_0\}$ is a Sidon set including doubles mod $N$. Every $\mathbb F_q$-affine line $\ell\subset F$ not through $0$ equals $c_\ell\,\ell_0$ for a unique $c_\ell\in F^*$: the direction fixes $c_\ell$ up to $\mathbb F_q^*$, and $c_\ell\theta\in\ell$ fixes the scalar. So $P\in\ell$ iff $P/c_\ell\in\ell_0$, and
$$\operatorname{site}(P,\ell):=\log P+\bigl((-\log c_\ell)\bmod N\bigr)+N e_\ell\ \equiv\ \log(P/c_\ell)\pmod N$$
is a base $\beta_P=\log P$ plus an offset $d_\ell$. If the residues $\log(P/c_\ell)$ of the used incidences are pairwise distinct, then $X$ is Sidon including doubles mod $N$, hence in $\mathbb Z$ (an integer relation $x+y=z+w$ reduces mod $N$). So $X$ has no four-set, stray or not.

## 2. Construction [paper proof, except the selection count]

- **Wheels:** points $P=a+b\theta$ of $\pi=\mathbb F_p+\mathbb F_p\theta$. Since $1,\theta$ are $\mathbb F_q$-independent, three points of $\pi$ are $\mathbb F_q$-collinear iff they are $\mathbb F_p$-collinear, so $\pi$ carries the incidences of $AG(2,p)$.
- **Columns:** fix 6 centres $Z_0,\dots,Z_5\in\pi$, no three collinear and no two collinear with $0$. The columns are the $\mathbb F_q$-lines through a centre $Z_k$ with a $\pi$-direction ($1+s\theta$, $s\in\mathbb F_p$, or $\theta$), dropping the one line through $0$. So $n\le6(p+1)$. A point $P\in\pi\setminus\{0\}$ that is off the 15 joins $Z_iZ_j$ and off the 6 lines $0Z_k$ lies on exactly one column of each pencil, 6 distinct columns: $V\ge p^2-21p-1$ such points. (P) holds because two points share at most one line.
- **Carries:** $e_\ell=E_k$ for the pencil $k$ of $\ell$, with $E=3\cdot\{0,1,3,7,12,20\}$. Mod $N$, $D'$ is far from Sidon: for two pencils, $c_{k,w}$ and $c_{k',w}$ differ by an $\mathbb F_p^*$ factor, so $c_{k_1,w}c_{k_2,w'}=c_{k_3,w}c_{k_4,w'}$ has many solutions (it is a curve in $(s,s')$ for each choice of pencils). In these relations the directions on the two sides agree. The carries kill them: an integer relation forces $E_{k_1}+E_{k_2}-E_{k_3}-E_{k_4}\in\{-1,0,1\}$, hence $=0$. Since $E/3$ is Sidon including doubles, $\{k_1,k_2\}=\{k_3,k_4\}$. The swapped case $c_{k_1,w}/c_{k_2,w}=c_{k_1,w'}/c_{k_2,w'}$ is a Möbius function of the slope ($c_{k,1+s\theta}\propto(z_2-sz_1)$ up to a factor depending only on $s$), so it forces $w=w'$ when $Z_{k_1},Z_{k_2}$ are not collinear with $0$. The script asserts that the integer $D'$ is Sidon including doubles on every row, so this case analysis is checked exactly there.
- **Selection:** $|\ell_0|=q=p^2$, so at most $p^2/6$ wheels fit injectively. Two wheels *conflict* if they share a residue. The script takes a min-degree greedy independent set of the conflict graph, which has size $\ge V^2/(V+\sum\deg)$ (Caro–Wei/Turán; asserted).

**Lemma (collisions per line pair).** [paper proof] For distinct columns $\ell\ne\ell'$, at most one pair $(P,P')\in(\pi\cap\ell)\times(\pi\cap\ell')$ has $P/c_\ell=P'/c_{\ell'}$, unless $\rho(\pi\cap\ell)=\pi\cap\ell'$ with $\rho=c_{\ell'}/c_\ell$ (a *coincident pair*, at most $p$ collisions). *Proof.* Multiplication by $\rho$ is $\mathbb F_p$-linear and maps $\ell$ onto $\ell'$. So $\rho(\pi\cap\ell)$ and $\pi\cap\ell'$ are two $\mathbb F_p$-affine lines in the 2-dimensional $\mathbb F_p$-affine plane $\ell'$. They meet in $0$, $1$ or $p$ points. ∎

Hence $\sum_{\text{residues}}h(h-1)\le n_0(n_0-1)+(p-1)K$, where $n_0$ is the number of columns used by the $V$ preselection wheels (before the greedy selection; the final $n\le n_0$ counts the columns of the selected wheels) and $K$ is the number of ordered coincident pairs among those $n_0$ columns, computed **geometrically**: $\ell,\ell'$ coincide iff the full $p$-point sets $\{P/c_\ell:P\in\pi\cap\ell\}$ and $\{P/c_{\ell'}:P\in\pi\cap\ell'\}$ are equal (independently of how many of those points are wheels). The average conflict degree is at most this divided by $V$. The script asserts the Lemma (every pair with $>1$ retained collision is geometrically coincident, and no pair has $>p$), and this inequality. It also prints $K_{\rm ret}$, the coincident pairs with $>1$ retained collision ($K_{\rm ret}\le K$; they differ at $p=17,19$).

## 3. Scaling [paper proof via HEAVYDENSE3_K]

$M\le(2+\max E)N+1\le 62p^4$, so $m<7.9p^2$, $n\le n_0\le6(p+1)$ and $V\ge p^2-21p-1$. **If $K=O(p)$**, the average conflict degree is $O(1)$ and the selected $t\ge V/(1+O(1))=\Theta(p^2)$, giving $t=\Theta(m)=\Theta(n^2)$ with $X$ Sidon, for all large $p$. **Proved in [HEAVYDENSE3_K](HEAVYDENSE3_K.md) (P1k) [paper proof]:** coincident columns are exactly the parallel ones, so $K=\sum_wc_w(c_w-1)\le30(p+1)$. Hence $t\ge(1-o(1))m/528$ and $t\ge(1-o(1))n^2/2412$ for all large $p$. The constants $1/200$ and $1/400$ are asserted only on the rows below. Observed (geometric $K$ over the $n_0$ preselection columns): $K=246,310,410,582,646,826$, i.e. $K/p=14.5,\,16.3,\,17.8,\,20.1,\,20.8,\,22.3$ at $p=17,19,23,29,31,37$, still growing slowly. The ratio $\sum\deg/V$ is $10.3,\,13.0,\,19.0,\,25.5,\,27.4,\,31.4$, below the $n^2/V\to36$ one gets if coincidences are negligible.

## 4. Exact computation [exact computation]

`python3 -IB heavydense2.py 17 19 23 29 31 37 > heavydense2.log` (≈35 s, <200 MB, stdout deterministic). For each $p$ the script:

- builds $\mathbb F_{p^4}$ from a deterministic primitive quartic, together with the centres, columns and $c_\ell$, and asserts $P/c_\ell\in\ell_0$ and the site residue identity for every incidence;
- asserts the per-pair Lemma and $\sum h(h-1)\le n_0(n_0-1)+(p-1)K$ (geometric $K$), then the greedy selection and its Caro–Wei bound;
- asserts (U), 6 distinct columns per wheel, (P), integer $D'$ Sidon including doubles, $|X|=6t$ distinct sites, and $X$ Sidon including doubles in $\mathbb Z$;
- asserts $M\le62p^4$, $400t\ge n^2$ and $(200t)^2\ge M$ (exact integers, i.e. $t\ge m/200$);
- computes $L=\lceil m^{1/8}\rceil=\lceil M^{1/16}\rceil$ exactly ($(L-1)^{16}<M\le L^{16}$; $L=3,3,3,4,4,4$) and counts every stray four-set exactly, asserting $0$ strays and max stray load $0<L^3\le T_5$ for the construction ("bose");
- for comparison, does the same exact count with the same packing and $D'$ and three other base choices: arithmetic $1..t$, random distinct in $[1,M]$ (seeded), and greedy Sidon (Mian–Chowla). These comparison strays/loads are asserted against the table below, and each load is printed against $L^3$ (arithmetic bases reach $\ge L^3$ at $p=19$ (27) and $p=37$ (110); every other comparison load is $<L^3$).

| p | V | t | n (final; n₀) | M | t/m | t/n² | K (geometric) | strays: bose / arith / rand / sidon | max load: bose / arith / rand / sidon |
|---|---|---|---|---|---|---|---|---|---|
| 17 | 62 | 13 | 48; 72 | 5155386 | 0.0057 | 0.0056 | 246 | 0 / 62 / 0 / 1 | 0 / 9 / 0 / 1 |
| 23 | 177 | 24 | 82; 108 | 17325077 | 0.0058 | 0.0036 | 410 | 0 / 197 / 0 / 3 | 0 / 19 / 0 / 2 |
| 31 | 442 | 51 | 138; 156 | 56862402 | 0.0068 | 0.0027 | 646 | 0 / 929 / 7 / 38 | 0 / 38 / 2 / 3 |
| 37 | 725 | 77 | 172; 192 | 116083529 | 0.0071 | 0.0026 | 826 | 0 / 2927 / 14 / 95 | 0 / 110 / 2 / 5 |

Here $t/m$ rises while $t/n^2$ falls. That is the $-21p$ loss in $V$ and the growth of $K/p$ at small $p$. The asymptotic constants are given in HEAVYDENSE3_K §2.

## 5. Consequences for HEAVYDENSE §4 item 2

1. **Dense branch, core-only (finite result):** at the six computed sizes, the core hypotheses (wheel sites, Sidon $D'$, (U), (P), $t\ge n^2/400$, $t\ge m/200$) hold while the whole of $X$ is Sidon, so they do not force stray load $\ge T_5$ there. These six finite witnesses refute any core-only argument that claims stray load $\ge T_5$ already at these sizes and constants [exact computation]. Asymptotic consequence, now **unconditional** because $K=O(p)$ is proved in [HEAVYDENSE3_K](HEAVYDENSE3_K.md): the layouts exist for all large $p$ with $t=\Theta(m)$, and then no core-only counting argument can give an $o(m)$ wheel bound for general bases; such a bound would have to use CHAIN2's helper/booster constraints, the specific ruler $D'$, or the dynamics (§4 items 2–3).
2. **Helper/booster branch:** untouched, **[open]** as before.

Claim labels: §1, the §2 structure and Lemma [paper proof]; the §2 selection size and the §3 asymptotics [paper proof] via HEAVYDENSE3_K; §4 [exact computation].
