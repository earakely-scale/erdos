# Dense Sidon targets that hold the eight marks

**Outcome: option (c), a sharp [open] statement. Two [paper proof] lemmas and [exact computation] searches on both rows back it.** This follows up [REACHDENSE](REACHDENSE.md) §3 item 3. Hypothesis (H1) asks for a Sidon $I\subseteq[1,M]$ with $|I|\ge\lceil4m/5\rceil$ that contains the eight marks of the $k=3$ host, and (H2) asks for $X\cap I=\varnothing$. Part (a) is not settled. The best target we found holds **4 of the 8 marks** at density $|I|/m\approx0.811$ on both rows. For the image we used, every deletion-only repair that adds a 5th mark falls below $\lceil4m/5\rceil$. Part (b) depends on (a), so we computed no ψ values. Part (c) has no paper lower bound, as §3 explains. [Driver](reachdense2.py) · [Family and marks](ruzsa_marks.py) · [Repair](ruzsa_repair.py) · [Small brute-force test](ruzsa_small_test.py) · [Transcript](reachdense2.log)

## 1. The family [paper proof]

Let $p$ be prime and $n=p(p-1)$, and identify $\mathbb Z_n=\mathbb Z_{p-1}\times\mathbb Z_p$ by CRT. Fix a primitive root $h$ mod $p$, $\lambda\in\mathbb F_p^*$ and $d\in\mathbb F_p$. Put
$$A=A(h,\lambda,d)=\{x\in\mathbb Z_n:\ x\bmod p=\lambda h^{\,x\bmod(p-1)}+d\}.$$
So $A$ has exactly one element for each exponent $e\in\mathbb Z_{p-1}$, and $|A|=p-1$. These sets are the affine images $uR+v$ of Ruzsa's set $R=\{x: x\equiv i\ (p-1),\ x\equiv g^i\ (p)\}$.

**Lemma 1.** $A$ is a Sidon set mod $n$: every nonzero $\delta\in\mathbb Z_n$ is $x-w$ for at most one ordered pair $(x,w)\in A^2$.

*Proof.* Write $x\leftrightarrow e+\delta_1$ and $w\leftrightarrow e$, with $\delta_1=\delta\bmod(p-1)$ and $\delta_2=\delta\bmod p$. Then $\lambda h^e(h^{\delta_1}-1)=\delta_2$. If $\delta_1=0$ then $\delta_2=0$, so $\delta=0$. Otherwise $h^{\delta_1}\ne1$, because $h$ is primitive, and $h^e$, hence $e$, is determined. $\square$

**Lemma 2.** If $S$ is Sidon mod $n$ and $\tilde S\subset\mathbb Z$ takes one integer from each residue class of $S$, then $\tilde S$ is Sidon in $\mathbb Z$.

*Proof.* If $a+b=c+d$ in $\tilde S$, then the same holds mod $n$, so $\{a,b\}\equiv\{c,d\}$ as residues. Each residue has one lift, so $\{a,b\}=\{c,d\}$. $\square$

**Lemma 3.** An integer $y$ lies in $A$ mod $n$ if and only if the point $(h^{y},\,y\bmod p)$ of $\mathbb F_p^2$ lies on the line $Y=\lambda X+d$.

So the largest number of marks in a single image, for a given $h$, is the largest number of collinear points among $(h^{y_i},y_i)$. Any two marks fix $(\lambda,d)$. Each further mark then lands on the line with probability about $1/p$ per $h$. Over the $\varphi(p-1)<p$ primitive roots, we therefore expect about $\binom83\varphi(p-1)/p$ images with 3 marks and $O(1/p)$ images with 4 or more [heuristic, matching the counts below].

The images are lifted by $r\mapsto r$, with $0\mapsto n$. The marks in the image are their own residues, since every mark is $<n$. This lift lies in $[1,n]\subseteq[1,M]$ and is Sidon by Lemmas 1 and 2. Each remaining mark $y$ is added, and then the conflicts are deleted. The conflicts are the integer equations $a+b=c+d$ that involve $y$. Their types are $y+s=s'+s''$, $2y=s+s'$, $y+z=s+s'$, $y-z=s'-s$, $y+z-w=s$, $y+z=2s$ and $2y=z+s$. The first type is solved for each $s'\in A$ in $O(1)$: Lemma 1 gives the unique pair $(s'',s)$ with $s''-s\equiv y-s'$, using a discrete-log table, and the script then checks the integer equality. The other types are membership lookups. [ruzsa_small_test.py](ruzsa_small_test.py) checks this enumeration by brute force. On 390 small rows ($\ell=3,4,5$; random Sidon marks; 2 primes; 3 roots; 0–5 extra marks) every repaired set is Sidon in $\mathbb Z$ and avoids $X$ [exact computation].

## 2. Both rows [exact computation]

**Stage 1 (marks in one image).** The search covers every primitive $h$ for the largest primes $p\le m$. On the active row it covers 60 primes, $456{,}151\le p\le456{,}959$. On the published row it covers 3 primes, $5{,}764{,}783\le p\le5{,}764{,}799$. No image holds 4 marks. Each of the three largest primes on each row has 15–36 roots whose image holds 3 marks (transcript). In all of these images $p-1\ge\lceil4m/5\rceil$, and $n\le M$.

**Stage 2 (repair).** The image is $p=456{,}959$, $h=g^{371}$ (active), resp. $p=5{,}764{,}799$, $h=g^{231071}$ (published). It holds marks $\{34804511099, 87011277249, 104413532642\}$ (active), resp. $\{2769410881096, 5538821761937, 16616465285156\}$ (published). Marks $1$ and then $120$ are added. No element of $A$ is a core site.

| Row | extra marks | integer conflicts | deleted (greedy) | $\lvert I\rvert$ | $\lvert I\rvert/m$ | $\ge\lceil4m/5\rceil$? | disjoint conflicts (lower bound) | slack $\lvert A\rvert+\text{extra}-\lceil4m/5\rceil$ |
|---|---:|---:|---:|---:|---:|:-:|---:|---:|
| active | 1 | 114,028 | 86,020 | 370,939 | 0.8117 | yes (4 marks) | 83,221 | 91,378 |
| active | 2 | 228,206 | 130,761 | 326,199 | 0.7138 | no | **92,799** | 91,379 |
| published | 1 | 1,440,773 | 1,087,260 | 4,677,539 | 0.8114 | yes (4 marks) | 1,052,097 | 1,152,958 |
| published | 2 | 2,881,318 | 1,650,084 | 4,114,716 | 0.7138 | no | **1,171,345** | 1,152,959 |

With two extra marks (5 marks in total), the disjoint conflicts already exceed the slack. So **no deletion-only repair of these lifted images holds 5 marks at density $\ge4/5$**. The lifts are almost forced: only 35 (active) and 6 (published) elements have a second lift $r+n\le M$. Each extra mark meets about $p/2$ integer conflicts of the form $y+s=s'+s''$ (228,056 and 2,881,545 for $y=1$). Lemma 1 gives one solution mod $n$ per $s'$, and $y+s-s'-s''\in\{-n,0\}$ for most triples, so the integer equality holds about half the time. The whole run takes 2 min 23 s, with a peak RSS of about 2.9 GB (the published row).

## 3. What stays open [open]

(a) remains open on both rows: is there a Sidon $I\subseteq[1,M]$ with $|I|\ge\lceil4m/5\rceil$, $\{\text{marks}\}\subseteq I$ and $I\cap X=\varnothing$? The data above narrow the question as follows.

1. **The algebraic route fails.** An affine Ruzsa image holds at most 3 marks in every image searched. 4 would need a collinearity with probability about $1/p$ per root (Lemma 3). Singer and Bose images have a parameter count of the same order (affine maps, $\approx n^2$, against 8 conditions of probability $\approx1/q$ each), so the same counting applies [heuristic]. *Corrected in [REACHDENSE3](REACHDENSE3.md): Singer and Bose images number $\approx N^2$, not $\approx n^{3/2}$, so about 18 (resp. 9) 4-mark images are expected per admissible $q$ [heuristic]; none has been found yet.*
2. **Repair costs a constant fraction per mark.** In a near-perfect image ($|A|\approx m$, $n\approx M$), each extra mark forces about $|A|/2$ conflicting triples and about $0.19m$ deletions (measured). The slack above $\lceil4m/5\rceil$ is at most $0.2m$, so a 5th mark already fails (lower bound in the table).
3. **There is no general obstruction.** The Erdős–Turán–Lindström upper bound $|I|\le\sqrt M+M^{1/4}+1$ leaves room, and adding a point to a Sidon set of density $0.8$ is not excluded by counting differences: $(k+8)(k+7)/2\le M$ holds up to $k\approx1.41m$. A witness would need a dense Sidon set with about 8 more free parameters than the algebraic families, or a repair that also re-lifts (only possible when $n\le M/2$, that is $p\lesssim0.71m<0.8m$).

Because (a) is open, (b) and the ψ comparison with $T_5$ and (S) are not reached. For (c), §3 item 3 of REACHDENSE already shows that density alone forces no load: $\psi_I(x)=0$ for a Singer translate minus $x$. A lower bound on ψ therefore has to use the marks, which is exactly the part that has no construction.
