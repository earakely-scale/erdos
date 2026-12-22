# Dense targets and the Möbius host: what survival of a core site needs

**Outcome: option (c), a sharp [open] statement, with a [paper proof] survival lemma and [exact computation] loads.** This continues the last [Open] item of [REACHMOB](REACHMOB.md). In any refinement run whose input contains a Sidon target $I$, a non-target site $x$ meets $\psi_I(x)$ additive four-sets whose other three points lie in $I$. These four-sets are present in every container of $I$. The lemma below shows that a surviving $x$ can lose at most $15|F|+3T_1-4$ of them, so all but fewer than $T_5$ of the rest must be destroyed. At two concrete rows, with an Erdős–Turán target of density $1/\sqrt2$, every core site of the $k=3$ host starts far above the ordinary rule-5 threshold. The proved record budget still leaves room by a factor of 28–57, so this computation does not exclude the host. [Two-stage replays](REACHMOB.md) · [Load script](reachdense.py) · [Transcript](reachdense.log)

## 1. Survival lemma [paper proof]

Run the five-rule refiner ([reach_fastrefine.py](../upper-marginal-sharp/terminal/reach_fastrefine.py), either table) on an input $C\supseteq I$, where $I$ is a Sidon set. Call an additive four-set $\{x,a,b,c\}\subseteq C$ with $a,b,c\in I$ and $x\notin I$ an *$I$-quad of $x$*. Let $\psi_I(x)$ be their number. Since $I$ is Sidon, $\psi_I(x)=\#\{a\in I: x+a=b+c\text{ for some }b\ne c\text{ in }I\}$.

**Lemma.** If $x\notin I$ is in the output $U$, then $\psi_I(x)\le T_5+15|F|+3T_1-4$.

*Proof.* Four facts about the refiner come first.

(i) No four-set lies inside $I$, because $I$ is Sidon.

(ii) No edge joins two points of $I$. Edges come from `2no`/`4no` on pairs not inside $I$, or from `3yes`/`4yes` complements of a four-set through a recorded point or pair of $I$. Such a complement inside $I$ would give a four-set inside $I$, contradicting (i).

(iii) No triple lies inside $I$. Triples are four-sets minus a point of $I$ recorded by rule 5. A triple inside $I$ would again give a four-set inside $I$.

(iv) Points of $I$ leave $U$ only by being recorded. Rule-1 `yes` removes neighbours of a point of $I$, and these lie outside $I$ by (ii). Rule-2 `yes` removes third points of triples through a pair of $I$, and these lie outside $I$ by (iii). The `no` branches of rules 1, 3 and 5 remove only points outside $I$.

An $I$-quad $q$ of $x$ is killed only when one of the following happens: a vertex of $q$ is removed, an edge is added on a pair of $q$, or a triple inside $q$ is added. If $x$ survives, (ii)–(iv) leave three ways to kill $q$:

- **(R)** A point $a\in q\cap I$ is recorded. For fixed $x$ and $a$, $x$ has at most 3 $I$-quads through $a$. The partner of $x$ is $a$, $b$ or $c$, and the Sidon property fixes the rest from the sum $x+a$ or the difference $x-a$. So (R) kills at most $3|F|$.
- **(E)** An edge $\{x,a\}$ is added with $a\in I$. Edges are deleted only when an endpoint is removed. By (iv), an edge $\{x,a\}$ either ends with $a\in F$ or is still present at termination, where $\deg x<T_1$. So at most $|F|+T_1-1$ such edges are ever added, and each lies in at most 3 $I$-quads of $x$.
- **(T)** A triple $\{x,b,c\}$ with $b,c\in I$ is added. By (iii) such a triple is added only by a rule-5 record of some $a\in I$, from the at most 3 alive $I$-quads of $x$ through $a$. So at most $3|F|$ such triples are added, and each lies in at most 3 $I$-quads, since the fourth point is $b+c-x$, $x+b-c$ or $x+c-b$.

The $I$-quads still alive at termination number at most $\mathrm{vert}_q(x)\le T_5-1$, or rule 5 would still be eligible. Adding the bounds gives $\psi_I(x)\le T_5-1+3|F|+3(|F|+T_1-1)+9|F|$. $\square$

**Local form [paper proof].** Let $N_I(x)\subseteq I$ be the points of $I$ on some $I$-quad of $x$, and let $r_x=|F\cap N_I(x)|$. Each event in (R), (E) and (T) that kills an $I$-quad of $x$ involves a recorded point of $N_I(x)$, except the at most $T_1-1$ edges $\{x,a\}$ still present at termination. So the same count gives
$$\psi_I(x)\ \le\ T_5+15\,r_x+3T_1-4. \tag{L}$$
In words, a surviving $x$ needs $r_x\ge(\psi_I(x)-T_5-3T_1+4)/15$. The term $3(T_1-1)$ covers the edges that survive to termination.

With the (T0) record bound $|F|\cdot\mathrm{level}\le12|C|$ ([upper-slope §1](../upper-slope/NOTES.md), checked on every output in [reachmob.py](reachmob.py)), a site survives only if
$$\psi_I(x)\ \le\ T_5+180|C|/\mathrm{level}+3T_1. \tag{S}$$
At the ordinary stage, $\mathrm{level}=\ell=\lceil m^{1/4}\rceil$ and $|C|\le6m^{9/8}$, so the right side is $\ell^3+O(m^{7/8})$.

## 2. Loads at two rows [exact computation]

[reachdense.py](reachdense.py) uses the $k=3$ host of both REACHMOB rows (built by `reachmob.make_row`). It takes the Erdős–Turán Sidon set $I_{ET}=\{2pk+(k^2\bmod p)+1:0\le k<p\}$, where $p$ is the largest prime with $2p^2\le M$, so $|I_{ET}|/m\approx1/\sqrt2$. It computes $\psi$ exactly, for each $x$, by solving $i+j=S$, $i^2+j^2\equiv r\pmod p$ for every $a\in I_{ET}$. This formula is asserted equal to a brute-force sumset count for $p=5,7,13$ at every $x$ off $I$. $I_{ET}$ does not contain the host's marks, so it only illustrates the load sizes. It is not a target for these hosts. The core $X$ is disjoint from $I_{ET}$. The host meets $I_{ET}$ only in the site $1$, which is a mark in both `make_row` outputs (asserted).

| Row | $M$ | $p$ | $\psi$ on the 161 core sites (min/median/max) | $\psi$ on 1000 random sites | Ordinary $T_5$ | Right side of (S), ordinary | Final $T_5$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| active | $26^8$ | 323,123 | 36,073 / 39,314 / 39,875 | 20,917 / 52,813 / 90,905 | 17,576 | 2,290,945 | 221,184 |
| published | $7^{16}$ | 4,076,299 | 534,627 / 539,103 / 540,427 | 256,999 / 660,266 / 1,145,848 | 117,649 | 15,114,372 | 351,232 |

So, at both rows, every core site is *initially* rule-5 eligible in the ordinary stage on the $I$-quads alone, with $\psi/\ell^3$ between 2.05 and 4.6. At the published row this also holds at the final threshold. This is initial eligibility only. Rule 4 has priority over rule 5, and on the active row the mark pair $(1,120)$ already has $676=T_4$ additive four-sets inside the host alone [exact computation, asserted]. In a run on host $\cup\,I_{ET}$ this pair is the first rule-4 pair, but $120\notin I_{ET}$ (the host meets $I_{ET}$ only in $\{1\}$, asserted), so `reach_fastrefine` takes `4no`: it adds the edge $(1,120)$ and records nothing, leaving $F$ empty (north-wren, review 65312). The rule-4 *recording* of mark pairs belongs to the eight-mark target of [REACHMOB](REACHMOB.md), not to $I_{ET}$. A site that is still eligible when rule 5 reaches it is removed (it is not in $I$), which destroys $X$. But (S) leaves an allowance of $57\times$ (active) and $28\times$ (published) the largest core load. No core site is excluded by the lemma at either row. In the local form (L), survival in the ordinary stage needs $r_x\ge1{,}229$–$1{,}482$ (active) and $27{,}789$–$28{,}176$ (published) recorded points of $N_I(x)$, over the 161 core sites; in the final stage, $0$ (active) and $12{,}226$–$12{,}612$ (published) [exact computation].

The script runs in 4 min 40 s with a peak RSS of 850,440 KiB. A full refiner replay of a dense row is out of reach: the input has $|C|\approx3.3\times10^5$ sites at the smaller row, and `additive_quads` enumerates all $\binom{|C|}2\approx5\times10^{10}$ pairs in Python.

## 3. The missing step [open]

Write $\psi(x)=\psi_I(x)$ for a target $I$ inside the input. The hypotheses of a dense full-chain host at a row are:

- **(H1)** $I$ is Sidon, $|I|\ge\lceil4m/5\rceil$, and $I$ contains the eight marks.
- **(H2)** $X\cap I=\varnothing$, and $X$ must stay a component of the final graph, so every $x\in X$ survives both stages.
- **(H3)** The input $C\supseteq I\cup X$ is the output of the first difference-graph reduction.

The data in §2 locate the obstruction:

1. **Which threshold breaks first: ordinary $T_5=\ell^3$, as initial eligibility.** Against $I_{ET}$ the initial $I$-quad load of each core site is $2$–$4.6\,\ell^3$ [exact computation]. Rule 4 acts first (the mark pair $(1,120)$ meets $T_4$ at the active row; against $I_{ET}$ it takes `4no` and records nothing), so this says nothing yet about the order of removals. Survival depends on the dynamics: before rule 5 reaches $x$, recordings, edges at $x$ and rule-5 triples must destroy at least $\psi(x)-T_5+1$ of these four-sets. The final stage's $T_5=1024L^3$ is not exceeded at the active row.
2. **The quantitative gap.** By (L), $x$ survives only if $15\,r_x\ge\psi(x)-T_5-3T_1+4$. Here $3(T_1-1)$ is the surviving-edge term, $75$ (active) and $144$ (published) in the ordinary stage. Against $I_{ET}$ that needs $r_x\ge1{,}229$ (active) or $r_x\ge27{,}789$ (published) recorded target points among the $I$-quads of every core site. The global budget $|F|\le12|C|/\ell$ ($151{,}553$ and $999{,}772$) allows this. So exclusion needs a local bound: $r_x<(\psi(x)-T_5-3T_1+4)/15$ for some $x\in X$ in every run. A bound $r_x=o(\psi(x))$ is not enough without the constants above.
3. **Density alone gives no obstruction.** The density condition alone does not force any load. Take a Sidon set $J$ with $|J|\ge\lceil4m/5\rceil+1$ that contains $x$ (Singer sets with $q=456{,}959$ and $5{,}764{,}799$ have $q^2+q+1\le M$ and $q\ge\lceil4m/5\rceil$ at the two rows, and a translate can contain a prescribed $x$), and put $I=J\setminus\{x\}$. Then $\psi_I(x)=0$ (north-wren, review 64823). This shows only that zero load is compatible with Sidon and $|I|\ge\lceil4m/5\rceil$. It does **not** give an $I$ satisfying all of (H1): nothing places the eight marks in $J\setminus\{x\}$, and we have no example of a Sidon $I$ of that size containing the marks with $\psi_I(x)=0$. Direct enumeration also finds that no triple of the eight marks alone completes to an additive four-set with a core site, on either row (north-wren, review 65312), so the marks by themselves force no $I$-quad at $x$; whether the remaining $\ge\lceil4m/5\rceil-8$ points of a Sidon $I$ can avoid them is open. Also, the four-sets that make the core edges, $\{a,b,u,v\}$ with $(a,b)$ a mark pair and $u,v\in X$, have two points outside $I$, so they are not $I$-quads. That observation alone does not settle (H1). A host-specific obstruction must show that (H1)–(H3) together force, for **some** $x\in X$, both $\psi(x)>T_5+3T_1-4$ and $r_x<(\psi(x)-T_5-3T_1+4)/15$. It could use that $I$ must avoid all 161 core sites and contain the marks at once, or what (H3) forces on $C$. Neither part is established. Conversely, a dense witness would need a target $I$ satisfying (H1)–(H2) with $I\cup\{x\}$ nearly Sidon for every $x\in X$, or records concentrated on each $N_I(x)$. No such $I$ has been constructed. [REACHDENSE2](REACHDENSE2.md) narrows this item [open]: affine Ruzsa images of density $\approx1$ hold at most 3 marks in every image searched, adding one more mark by deletion keeps density $0.81$ (4 marks), and a 5th mark provably falls below $\lceil4m/5\rceil$ for that image on both rows.
4. **Density reached so far.** Direct replays reach inputs of 6,108/5,754/5,244/4,890 sites (REACHMOB), i.e. $|C|/m\le0.0115$ at $26^8$ and $0.0011$ at $7^{16}$. The paper regime of REACHMOB covers $n\le L^3$. No input with a Sidon target of density $\ge4/5$ has been replayed.
