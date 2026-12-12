# A squared-marginal bound for Erdős #530

Let \(\ell(N)\) be the minimum, over sets of \(N\) real numbers, of the size of their largest Sidon subset. Then
\[
 \boxed{\displaystyle\limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}
             \ \le\ \sqrt{\frac23}<0.81649659.}
\]
More precisely, for each fixed retention \(0<q<1\) the coefficient is at most \(\sqrt{(2+q^3)/3}\), using integer hosts in \([1,\lfloor N/q\rfloor]\). Two explicit rows are

| Retention | Every integer \(N\) from | Host | Largest Sidon subset |
|---:|---:|---|---:|
| \(1/2\) | \(2^{1023}\) | \(N\) points in \([1,2N]\) | \(<0.84163\sqrt N\) |
| \(1/64\) | \(2^{1018}\) | \(N\) points in \([1,64N]\) | \(<0.81650\sqrt N\) |

These are paper proofs with exact rational checks. The improvement uses the accepted distance packing for **every independent set** of a terminal graph. It controls the individual probabilities that vertices belong to a maximum independent set after retention. [Distance packing, §3](../upper-deletion-sharper/NOTES.md) · [Exact checker](check.py)

## What binds at 0.92765

Write \(m=\sqrt M,\ x=\alpha(G)/m,\ t=|U|/m-x\) for a terminal graph \(G\) on \(U\subseteq[M]\). Reuse \(x,t\) for their subsequential limits. The accepted counting and slope inequalities give the region
\[
 0\le x\le1,\quad t\ge0,\quad x^2+2xt\le 2+C(1-x)^2,\quad
 t\le s(1-x)\ \text{if }x\ge1-1/s,
 \qquad C=3+2\sqrt2,\quad s=\frac{2880000}{391819}.                 \tag{1}
\]
For \(x>0\) write \(H(x)=[2+C(1-x)^2-x^2]/(2x)\). Let \(r\) solve \(H(r)=s(1-r)\) on \([1-1/s,1]\). The derivative of \(H(x)-s(1-x)\) is positive there. Rational comparisons give \(0.908347480800<r<0.908347480801\) and \(0.6736765069<H(r)<0.6736765071\). [Counting theorem and previous bound](../upper-cap/NOTES.md) · [Four-fifths slope, §2.1](../upper-slope-floor/NOTES.md)

At the published retention \(q_0=103/150\) and target \(k_0=0.7687\), the bound on the mean is \(q_0[x+(1-q_0)t]m\). On \([k_0,r]\), convexity of \(H\) makes the endpoints sufficient. Above \(r\) the slope bound makes the expression decrease. The gaps below \(k_0\), after dividing by \(m\), are

| Candidate \((x,t)\) | Gap |
|---|---:|
| \((k_0,H(k_0))\) | between 0.0000206 and 0.0000207 |
| \((r,H(r))\) | between 0.0000228 and 0.0000229 |
| \((1,0)\) | greater than 0.082 |

Optimizing this mean over **all** retentions gives a coefficient in \((0.92762378,0.92762379)\). At \(q_0=0.6866825553\) the two binding cases to this precision are the target on the full counting curve (\(x\simeq0.76869,\ t\simeq1.1194\)) and its intersection with the slope (\(x\simeq0.90835,\ t\simeq0.67368\)). The allowance \(C(1-x)^2\) enters at both points. Rounding and retention tuning account for about \(0.000025\) of the published coefficient. The benchmark \(0.918997\) came from a numerical one-stage program using hypothetical improvements to local slope certificates. [One-stage criterion](../upper-new-lever/NOTES.md) · [All-radius exploration, §5](../upper-local-slope/NOTES.md) · [Global retention certificate](check.py)

Rerunning the earlier grid on (1) gives \(0.92762191997028\) at \(1-q_0=0.3133\). Its table rounds the allowable slope mass down to a grid point, and its maximum starts at the next sampled \(x\) above the cutoff. The interval certificate accounts for the resulting small underestimate. [Grid implementation](../upper-local-slope/ceiling_limit_cap.py)

Even within (1) one can improve the graph estimate. First retain with probability \(q/a\), then with \(a\in[q,1]\). The intermediate graph has independence number at most \(xm\). Applying the graph mean conditionally in the second stage gives the bound
\[
 B_a(q,x,t)m=\big[a^2x+q(1-a)(x+t)\big]m.                         \tag{2}
\]
The final law is Bernoulli \(q\) for every choice of \(a\). At \(t>x\) and \(q(x+t)\le2x\), the optimum \(a=q(x+t)/(2x)\) subtracts \(q^2(t-x)^2/(4x)\) from the old mean. Optimizing (2) over the full region gives a coefficient in \((0.92077029,0.92077030)\). At \(q=0.64040805176\) the binding cases move to \((0.80938,0.96167)\) and \((r,H(r))\). The next estimate applies the conditional argument to vertex weights. [Graph mean, Lemma 3](../upper-deletion-constant/NOTES.md) · [Earlier use of two thinnings, Lemma 2](../upper-deletion-sharper/NOTES.md)

## A graph inequality for inclusion probabilities

For nonnegative weights \(w\) on a finite simple graph \(G\), let \(\alpha_w(G)\) and \(\tau_w(G)\) be the maximum independent-set weight and minimum vertex-cover weight. In a Bernoulli \(q\) induced subgraph \(G_q\), select any independent set \(I\), and write \(p_v=\Pr(v\in I)\).

**Lemma 1.** For every fixed nonnegative \(w\),
\[
 \sum_v w_v p_v^2 \ \le\ d(q)\,\alpha_w(G),
 \qquad d(q)=\frac{q(2+q^3)}{3}.                                   \tag{3}
\]

*Weighted graph mean.* First take integer weights. Replace a vertex of weight \(w_v\) by \(w_v\) independent copies and each edge by the complete bipartite graph between its two classes. The ordinary cover number of this expanded graph equals the weighted cover number, by taking complements of maximum independent sets. In the expansion of any induced graph \(J\), the vertex-cover witness lemma gives a set \(W\) of at most \(2\tau_w(J)\) copies spanning the same cover number. Removing the entire class of \(v\) lowers the cover number by at most the number of its copies in \(W\), since adding those copies back covers the lost witness edges. Hence
\[
 \sum_{v\in J} [\tau_w(J)-\tau_w(J-v)]\le2\tau_w(J).
\]
Write \(F(b)=\mathbb E\tau_w(G_b)\), sampling the original vertices. Differentiating the finite product expectation gives \(bF'(b)\) equal to the expected sum on the left. Thus \(F(b)/b^2\) decreases, and \(F(b)\ge b^2\tau_w(G)\) for \(0<b\le1\). Taking complements gives
\[
 \mathbb E\alpha_w(G_b)\le b^2\alpha_w(G)+b(1-b)\sum_vw_v .
\]
Scaling proves the result for rational weights, and continuity on the finite graph extends it to real weights. [Vertex-cover witness, §3](../upper-canonical-deletion/NOTES.md) · [Unweighted differentiation proof](../upper-deletion-constant/NOTES.md)

*Proof of (3).* For \(q\le a\le1\), apply the weighted graph mean conditionally after a first retention \(q/a\). The intermediate independent-set weight is at most \(\alpha_w(G)\), and its expected total vertex weight is \((q/a)\sum w_v\). Since \(w(I)\le\alpha_w(G_q)\), this proves
\[
 \sum_v w_v p_v\le a^2\alpha_w(G)+q(1-a)\sum_vw_v .
\]
Put \(h=q(1-q)\). Given \(0\le u\le h\), take \(a=1-u/q\) and use weights \(w_v\mathbf1_{\{p_v>u\}}\). Their maximum independent-set weight is at most \(\alpha_w(G)\). This gives a bound at every threshold,
\[
 \sum_v w_v(p_v-u)_+ \le (1-u/q)^2\,\alpha_w(G).                  \tag{4}
\]
For \(0\le p\le q\),
\[
 2\int_0^h(p-u)_+\,du+(q-h)(p-h)_+
   =p^2+(p-h)_+(q-p)\ \ge p^2 .
\]
Twice the integral of (4) plus \(q-h\) times (4) at \(h\) therefore bounds \(\sum w_vp_v^2\). Its coefficient on \(\alpha_w(G)\) is
\[
 2\int_0^h(1-u/q)^2\,du+(q-h)(1-h/q)^2
   =\frac{2q(1-q^3)}3+q^4=d(q).
\]
This proves the lemma. The weights may depend on the vector of marginal probabilities, which is deterministic once \(G,q\) and the selection rule are fixed. [Rational checks and finite graph tests](marginals.py)

## From distance packing to the new coefficient

Fix a terminal graph on \(U\subseteq[M]\). Let \(V\) bound the positive-difference excess of every independent seed \(S\). For every such \(S\), suppose that after discarding at most \(D\) incidences in \(S\times(U\setminus S)\) their distances avoid the positive seed differences and have multiplicity at most two. Upper-slope §1 supplies these bounds uniformly. For \(|U|\le Am\) at fixed \(A\) and level \(L=\lceil m^{1/8}\rceil\), \(V+D=o(M)\). [Independent-seed and packing estimates (1)](../upper-slope/NOTES.md)

**Lemma 2.** For any independent set selected from \(G_q\) as above, and any real window width \(b>0\),
\[
 \frac{(\sum_v p_v)^2}{d(q)(M+b)}
       \le 1+\frac{|U|+2V+D}{b}.                                  \tag{5}
\]

*Proof.* For a set \(A_0\) of positive distances, give each vertex \(v\) weight \(w_v=\#\{z\in U:|z-v|\in A_0\}\). For an independent seed \(S\), its total weight counts both endpoints of an internal pair and one endpoint of a cross pair. At a seed distance keep just one internal pair and discard all the cross incidences specified by packing. At other distances at most two cross incidences remain. Consequently
\[
             \alpha_w(G)\le2|A_0|+2V+D.                             \tag{6}
\]
This uses a uniform bound for each seed separately. The discarded incidences can vary with \(S\).

Put \(s_v=p_v/\sqrt{d(q)}\) and \(R(d)=\sum_{u>v,\ u-v=d}s_us_v\). Choose \(A_0=\{d:R(d)>1\}\). By \(2s_us_v\le s_u^2+s_v^2\), (3) for the endpoint weights, and (6),
\[
 2\sum_{d\in A_0}R(d)
 \le \sum_v w_vs_v^2
 \le \alpha_w(G)
 \le 2|A_0|+2V+D .
\]
Thus \(2\sum_{d>0}(R(d)-1)_+\le2V+D\). By (3) with unit weights, \(\sum_v s_v^2\le\alpha(G)\le|U|\). Also \(0\le s_v\le1\) since \(p_v\le q\) and \(d(q)-q^2=q(1-q)^2(q+2)/3\). Applying the weighted sliding-window inequality to the \(s_v\) proves (5). [Weighted sliding window (5)](../upper-deletion-sharper/NOTES.md)

Take \(I\) to be a maximum independent set of \(G_q\), breaking ties by vertex order. Then \(\sum p_v=\mathbb E\alpha(G_q)\). With \(b=\epsilon M\), (5) gives \(\limsup\mathbb E\alpha(G_q)/m\le\sqrt{d(q)}\) by first sending \(m\) to infinity and then \(\epsilon\) to zero. The error is uniform in the terminal graphs with the fixed outer size bound.

Fix \(0<q<1\) and \(\sqrt{d(q)}<k<1\). The fixed-density outer cover at \(k\) and one final five-rule refinement give \(\exp(o(m))\) pairs, each with an \(o(m)\) record and a terminal graph on \(O_k(m)\) sites. Every Sidon target of size \(\lceil km\rceil\) lies in a pair and is independent on its graph. A surviving target forces \(\alpha(G_q)\) to exceed its mean by \(\Omega(m)\) even after allowing the record. Changing one site bit changes \(\alpha(G_q)\) by at most one, so bounded differences cost \(\exp(-\Omega(m))\) per pair. The union bound still has that order. [Fixed-density cover and refinement](../upper-slope/NOTES.md) · [Concentration, Proposition C1](../upper-new-lever/NOTES.md)

Set \(M=\lfloor N/q\rfloor\). Since \(N<(M+1)q<N+1\), \(N\) is a binomial mode of probability at least \(1/(M+1)\). Some host has exactly \(N\) points and largest Sidon subset at most \(\lceil km\rceil-1<km\le(k/\sqrt q)\sqrt N\). Let \(k\downarrow\sqrt{d(q)}\). This gives the coefficient \(\sqrt{(2+q^3)/3}\) for each fixed \(q\). Taking the infimum over these constants proves the stated \(\sqrt{2/3}\) bound. Each covering and concentration argument uses a fixed positive density. [Exact host-size argument](../upper-deletion-constant/NOTES.md)

## Explicit finite rows

Take \(m_0=2^{512}\), \(w=m^{1/16}\) and \(\epsilon=10^{-8}\). Use the first two reductions of upper-slope §1 at seed density \(0.10\). The first container has at most \(6m^{9/8}\) vertices. At level \(\lceil m^{1/4}\rceil\) the record fraction is at most \(72/w^2\le0.005\). A target of either size in the table below supplies a Sidon seed \(S_0\) with \(|S_0|\ge0.095m\) and \(|F_1|+|S_0|=\lceil0.10m\rceil\le m\).

If there are at least \(22m\) outsiders, choose \(\lceil22m\rceil\le23m\). Apply the accepted outer packing formula with \(J=2,\ H=m^{5/8}\). It gives \(22(0.095)>2+D_{\rm outer}/M\), contradicting \(|S_0|\lceil22m\rceil\le2M+D_{\rm outer}\). Hence the outer container has at most \(Am\) vertices, for \(A=24\). The queries follow the whole target. The checker includes the modified constants for this density. [Outer cover and packing (1)–(3)](../upper-slope/NOTES.md) · [Finite checker](finite.py)

At the final level \(L=\lceil m^{1/8}\rceil\), the edge-free additive four-set count is at most \(Q_4=8Aw^{22}\), the ordered progression count at most \(1040w^{25}\), and every independent seed has multiplicities bounded by \(J=12w^4\) and excess \(V\le4Q_4\). Take \(H=m^{3/4}\) in packing (1). Substituting \(|S|,|U\setminus S|\le Am\) gives
\[
 D/M\le96A^3w^{-4}+2A(w^{-14}+3600w^{-10}+8w^{-2})
                      +48(1040)w^{-7}+800Aw^{-10}.
\]
The checker verifies \((|U|+2V+D)/M<\epsilon^2\). Therefore (5) at \(b=\epsilon M\) gives \(\mathbb E\alpha(G_q)/m\le(1+\epsilon)\sqrt{d(q)}\). [Terminal estimates](../upper-slope/NOTES.md) · [Exact error budget](finite.py)

| \(q\) | Target \(k\) | Finite coefficient \(c\) |
|---:|---:|---:|
| \(1/2\) | 0.595122 | 0.84163 |
| \(1/64\) | 0.10206249 | 0.81650 |

In both rows the final record fraction is at most \(f=12A/w^2\). The checker verifies \(k-f-(1+\epsilon)\sqrt{d(q)}>g=1/4000000\) by squaring positive rationals. Bounded differences on at most \(Am\) sites give tail rate \(2g^2/A>5.2\cdot10^{-15}\) per \(m\).

The normalized logarithm of the number of pairs **including the factor \(M+1\)** is at most
\[
 m^{-1/8}\left[74+12A+\left(\frac{81}4+\frac{3A}2\right)\log m\right]
 +(4/m+4m^{-3/4}\log M)\log M < 1.2\cdot10^{-15}.
\]
This is the transcript count of upper-slope §5 with the last record fraction \(12A/w^2\). Its three \(m^{-1/8}\) contributions come from the initial seed, the first refinement and the final refinement. Each normalized packing error is a sum of decreasing inverse powers of \(w\). The logarithmic terms decrease as well, since \(m^{-a}(\log m)^j\) decreases for \(\log m>j/a\) at each exponent used here. Thus the checks at \(m_0\), using \(\log 2<0.7\), hold for all larger \(m\). [Transcript count (12)](../upper-slope/NOTES.md)

The union bound is smaller than the probability of exactly \(N\) survivors. In each row \(q\,2^{1024}\) is the displayed integer cutoff, \(M=N/q\), and \(k^2<c^2q\). This proves both finite claims.

## Checking the optimization and reproducing the result

For (1), a feasible point gives the one-stage lower bound \(\min(x,B_q)/\sqrt q\) on the infimum coefficient at retention \(q\). For two stages replace \(B_q\) by \(\min_{q\le a\le1} B_a\). A smaller target would retain the point and fail its mean test. For \(0<q\le1/4\) use \(x=0.93\sqrt q,\ t=2x/q-x\). Feasibility reduces to \((1+C)x^2-2Cx+2+C\ge4(0.93)^2\), checked at the right endpoint \(x=0.465\) by monotonicity. Both programs then require coefficient at least 0.93. For \(q\ge0.864\) use the corner.

Between these ranges the checker gives a feasible rational point for each retention interval, using a lower bound on \(C\). The one-stage functions entering the minimum are \(x/\sqrt q\) and \(\sqrt q(x+t-qt)\), each attaining its minimum on an interval at an endpoint. In two stages \(t\le x\) gives the same expression. For \(t>x\), writing \(n=x+t\), the function is \(\sqrt q\,n(1-qn/(4x))\) until \(q=2x/n\), then \(x/\sqrt q\). It increases up to \(4x/(3n)\) and decreases thereafter. Endpoint tests therefore cover all retentions. These lower endpoints concern the numerical programs in (1).

For the upper certificates, \(H\) is rounded upward. One interval of \(x\) suffices below the slope intersection for the old target. At \(q=0.64040805176,\ k=0.7368510251\), 33 intervals cover \(0.70\le x\le0.908347480800\). Each uses a fixed rational \(a\), making (2) a linear function plus a nonnegative multiple of \(1/x\), hence convex. Above the split the slope bound with \(a=q\) decreases. These are strict, uniform comparisons on all \(x\ge k\). [Exact witnesses and subdivisions](check.py)

Run from this directory with standard-library Python 3 and assertions enabled.

~~~sh
python3 -B check.py
~~~

The checker verifies both retention programs, the scalar integral identities, both finite rows and their entropy and concentration budgets. It also enumerates every graph on five fixed integer sites and every retained subset at \(q=1/2,1/3\), checking weighted means, squared marginals and distance excess. The general graph and packing arguments above are paper proofs. [Graph tests](marginals.py) · [Expected output](check.log)

Phal and Gemini developed the interval fingerprint and random-host argument for this upper-bound problem. For the lower bound, Bailleul and Riblet proved the coefficient \(1/(3\sqrt3)\). The earliest proof of \(2/(3\sqrt3)\) in the available sources is the October 2026 sidon-palomar report, followed by Park's independent proof. Literature coverage is limited to the supplied offline copies. [Phal and Gemini, proof outline and sliding-window lemma](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338)
