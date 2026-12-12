# A counting cap below 0.80 for Erdős #530

Write \(m=\sqrt M\). In a five-rule terminal graph \(G\) on \(U\subseteq[1,M]\), let \(S\) be a maximum independent set. Write \(x\) and \(t\) for subsequential limits of \(|S|/m\) and \(|U\setminus S|/m\), respectively. We use the fixed-\(A\) terminal regime \(|C|\le Am\) for the initial container, at either of the levels \(L\asymp m^{1/8}\) and \(L\asymp m^{1/16}\). [Terminal graph and packing estimates, §§1, 2 and 4](../upper-slope/NOTES.md)

**Theorem 1 (paper proof).** Put \(C_*=3+2\sqrt2\). Every such limit satisfies
\[
              x^2+2xt\ \le\ 2+C_*(1-x)^2.                         \tag{1}
\]
In particular \(t\ge1\) implies
\[
 x\le k_*=\frac{C_*+2}{C_*+1+\sqrt{C_*+3}},
 \qquad 0.79884403<k_*<0.79884404.
\]
Keeping only this cap in Proposition A3 gives the floor \(\sqrt{k_*}=0.89378075\ldots\) for the deletion coefficient in that relaxation. Keeping the full inequality (1) and the accepted terminal slope gives an upper bound for the original problem,
\[
      \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}
      \ \le\ \frac{7687}{10000}\sqrt{\frac{150}{103}}
      \ <\ 0.92765.                                                 \tag{2}
\]
Here \(\ell(N)\) is the minimum, over sets of \(N\) real numbers, of the largest size of a Sidon subset. Both bounds have paper proofs. The accompanying certificate verifies the numerical comparisons with rational arithmetic. [Propositions A1 and A3](../upper-new-lever/NOTES.md) · [Four-fifths slope, §2.1](../upper-slope-floor/NOTES.md) · [Exact checker](check.py)

## What the largest group misses

The distance packing assigns some outsiders \(u\in U\setminus S\) an integer isometry \(g_u\) with \(g_u(u)\in S\). Write \(B_g=\{u:g_u=g\}\) and \(h_g=|B_g|/m\). An outsider without a map can contribute only singleton distances after the packing deletions. A surviving double at \((u,a)\in B_g\times S\) has partner \((v,c)\), where \(v=g(a)\), \(c=g(u)\) and \(v\in B_{g^{-1}}\). [Packing statement and inverse maps, §1](../upper-slope2/NOTES.md)

The previous count bounds the number of incidences in doubles by \(|B|m\max_g h_g\), with \(B\) the selected outsiders. In fact their normalized number is \(\sum_g h_g h_{g^{-1}}+o(1)\), as shown below. Write \(b=|B|/m\), \(h=\max_g h_g\), taking \(h=0\) for an empty list. The loss in replacing the product sum by \(bh\) equals
\[
 h\left(b-\sum_g h_g\right)+\sum_g h_g(h-h_g)
                         +\tfrac12\sum_g(h_g-h_{g^{-1}})^2 .
\]
Thus if \(b\to1\) and \(h\to h_0>0\), equality to leading order requires equally large groups closed under inversion, up to \(o(m)\) outsiders. Indeed the first two terms force all but \(o(1)\) mass into the groups of size at least \(h_0/2\) in normalized units. There are boundedly many, each has mass tending to \(h_0\), and the third term forces its inverse to have the same limiting mass. In particular \(1/h_0\) must be an integer. The single-group window bound charges only \((\sqrt2-1)h\) against \(1-x\). At \(b=1\) its rounded counting test binds at \(x=0.84272410\ldots\) and budgets \(h=(5/2)(1+1/1024-x)\) strictly between \(1/3\) and \(1/2\). Equal groups of that size cannot partition unit mass. [Counting lemma and its two inequalities](../upper-slope2/NOTES.md) · [Counting root and cap floor](../upper-new-lever/NOTES.md)

For example, take the numerical profile \(x=81/100\), \(t=1\) with three self-inverse groups of mass \(1/3\) each. It satisfies every single-group constraint \(x+(\sqrt2-1)/3<1\) and even the count with the exact inverse-group product, \(x^2+2x<2+1/3\). In a terminal graph these three groups would all be isometric copies of subsets of the *same* seed. We prove that their squared masses must sum to at most \(C_*(1-x)^2<1/3\). This excludes the profile and, by (1), the whole interval from \(0.81\) to the old cap when \(t\ge1\).

## A window bound for several isometric copies

Use the following finite data. Let \(n=|U|\), let \(E\) be the number of graph edges, let \(P\) bound the number of ordered nonconstant three-term progressions in \(U\), and let \(Q\) bound the number of four-element subsets of \(U\) having equal disjoint pair sums and containing no graph edge. Suppose every sum and every nonzero signed difference in \(S\) has at most \(J\) ordered representations.

Take disjoint layers \(C_0=S,C_1,\ldots,C_{r-1}\subseteq U\). For each \(i\) fix an isometry \(p_i(z)=\pm z+c_i\) of the integers taking \(C_i\) into \(S\), with \(p_0\) the identity. Give \(u\in C_i\) the label \(p_i(u)\). Let \(d_a\) be the number of sites with label \(a\), including \(a\) itself, and give each such site weight \(1/\sqrt{d_a}\). Thus \(1\le d_a\le r\).

**Lemma 2 (paper proof).** Write \(r_w(d)\) for the sum of weight products over unordered site pairs in the layers at positive distance \(d\). Then
\[
 \sum_{d>0}(r_w(d)-1)_+ \ \le\
 T_r:=\binom r2 |S|+E+2P+6Q+2r^4(4E+n)J .                       \tag{3}
\]
Consequently for each fixed \(r\), uniformly in the chosen layers and isometries along a terminal sequence,
\[
                     \sum_{a\in S}\sqrt{d_a}\le(1+o(1))m.         \tag{4}
\]

*Proof.* For ordered layers \(i,k\), put \(h_{ik}=p_k^{-1}p_i\). If an integer isometry \(h\) differs from \(h_{ik}\), there are at most \(J\) choices of \(u\in C_i\) with \(h(u)\in C_k\). Indeed \(p_k h p_i^{-1}\) then acts on the labels as a nonzero translation or a reflection. Its intersections with \(S\) count an ordered difference or an ordered sum in \(S\), respectively.

First remove all pairs with the same label and all graph edges. These cost at most \(\binom r2|S|+E\) pairs. Remove the two equal-length pairs of each progression, and the six pairs of each edge-free additive four-set, at cost at most \(2P+6Q\). Any remaining comparison of distinct pairs at the same distance has four distinct endpoints. Those endpoints form an additive four-set, so some graph edge joins one pair to the other.

Orient and name such a comparison \(\{u,v\},\{w,z\}\) with \(u\) adjacent to \(w\), and let the four layers, in that order, be \(i,j,k,l\). Equality of distances gives an isometry \(h\) taking \(u\) to \(w\) and \(v\) to \(z\).

- If \(h\ne h_{jl}\), choose the oriented edge \(uw\) in at most \(2E\) ways and the sign of \(h\) in two ways. This fixes \(h\). There are at most \(J\) choices of \(v\) by the intersection bound, and \(z=h(v)\) is fixed.
- If \(h=h_{jl}\) and \(h\ne h_{ik}\), the layer indices already fix \(h\). There are at most \(J\) choices of \(u\), at most \(n\) choices of \(v\), and the two images are fixed.

Remove both pairs of each exceptional comparison. Summing over at most \(r^4\) index tuples costs at most \(2r^4(4E+n)J\). Every comparison still present has \(h=h_{ik}=h_{jl}\) for the chosen crossing edge. In particular \(p_i(u)=p_k(w)\) and \(p_j(v)=p_l(z)\).

It follows that all surviving pairs at one distance join the same two distinct label fibres, say \(a,b\). They form a matching since two that share a vertex would give a removed progression. Their total weight is at most
\[
                 \frac{\min(d_a,d_b)}{\sqrt{d_a d_b}}\le1.
\]
Restoring a removed pair increases total excess by at most its weight product, which is at most one. This proves (3), including distances with just one surviving pair.

The terminal estimates give \(n=O(m)\), \(E=O(mL)\), \(J=3L^2\), \(Q=O(mL^3)\) and \(P=O(m^{3/2}\sqrt L)\), so \(T_r=o(M)\) at each stated level for fixed \(r\). The weighted sliding-window inequality at width \(D>0\) now gives
\[
 \frac{\big(\sum_a\sqrt{d_a}\big)^2}{M+D}
       \le 1+\frac{|S|+2T_r}{D},
\]
because the total weight is \(\sum_a\sqrt{d_a}\) and the sum of squared weights is \(|S|\). Take \(D=\epsilon M\), pass to the limit, then let \(\epsilon\downarrow0\). This proves (4). [Terminal counts, §1](../upper-slope/NOTES.md) · [Seed multiplicity bound](../upper-sharper-threshold/NOTES.md) · [Weighted window inequality (5)](../upper-deletion-sharper/NOTES.md)

## The joint constraint and the cap

Take \(B=U\setminus S\), with \(x_m=|S|/m\) and \(t_m=|B|/m\). For fixed \(K\), select the \(K\) largest nonempty groups \(B_g\), or all of them if there are fewer. Call their index set \(H\). Use these groups as layers with \(p_i=g\). Their images in \(S\) may overlap. For \(a\in S\), let \(v_a\in\{0,1\}^H\) record which images contain \(a\). Then \(d_a=1+\|v_a\|_2^2\). For every integer \(j\ge1\),
\[
       \frac{\sqrt{j}}{\sqrt{1+j}-1}
          =\sqrt{1+1/j}+1/\sqrt j\le\sqrt2+1.
\]
The same inequality after multiplication by \(\sqrt{1+j}-1\) holds at \(j=0\). The Euclidean triangle inequality and (4) give
\[
 \left(\sum_{g\in H}h_g^2\right)^{1/2}
   =\frac1m\left\|\sum_a v_a\right\|_2
   \le\frac1m\sum_a\|v_a\|_2
   \le\frac{1+\sqrt2}{m}\sum_a(\sqrt{d_a}-1)
   \le(1+\sqrt2)(1-x_m+o_K(1)).
\]
The largest omitted mass is at most \(t_m/(K+1)\), and the sum of omitted masses is at most \(t_m\). Their squared masses therefore sum to at most \(t_m^2/(K+1)\). First let \(m\to\infty\) on the terminal subsequence, then let \(K\to\infty\), using \(t_m\le A\). This proves
\[
                        \limsup\sum_g h_g^2\le C_*(1-x)^2.          \tag{5}
\]

The packing discards \(D_{\rm bad}=o(M)\) incidences from \(B\times S\). The remaining distances avoid all positive seed differences and have multiplicity at most two. For each fixed \(u\in B_g\), a partner \(v\in B_{g^{-1}}\) determines the seed entry \(a=g^{-1}(v)\). Thus the number \(Z\) of surviving incidences that belong to a double is at most
\[
          m^2\sum_g h_g h_{g^{-1}}\le m^2\sum_g h_g^2 .
\]
Here missing groups have mass zero and inversion permutes the indices after closing the list under inversion. Conversely, every ordered pair \(u\in B_g,v\in B_{g^{-1}}\) gives the equal-distance incidences \((u,g^{-1}(v))\) and \((v,g(u))\). For each first incidence its designated partner is unique, and reversing the partnership recovers the first incidence. At most \(|B|\) ordered pairs have \(u=v\), and each discarded incidence spoils at most two ordered pairs. This proves the claimed lower estimate \(Z\ge m^2\sum_g h_g h_{g^{-1}}-|B|-2D_{\rm bad}\).

The number of distinct cross-distances is at least \(|B||S|-D_{\rm bad}-(m^2/2)\sum_g h_g^2\). The seed occupies at least \(\binom{|S|}{2}-o(M)\) additional distances. Their sum is at most \(M-1\). Divide by \(M/2\), pass to the limit and apply (5) to obtain (1). This uses the packing for arbitrary \(O(m)\) outsiders, including sequences approaching \(t=1\) from below. [Packing with vanishing error, Theorem 5](../upper-slope/NOTES.md) · [Counting the inverse group, Lemma 2](../upper-slope2/NOTES.md)

For \(t\ge1\), the polynomial \(F(z)=z^2+2z-2-C_*(1-z)^2\) has \(F(x)\le0\). It is strictly increasing on \([0,1]\), where \(x\) lies by the seed window bound. Its unique zero there is \(k_*\). The cap alone leaves the ray \((k_*,t)\), \(t\ge1\), in the relaxed parameter region. With the corner \((1,0)\), A3 then requires the target \(\kappa>k_*\) and \(\kappa>q\) at retention \(q\). Thus \(c^2=\kappa^2/q>\max(k_*^2/q,q)\ge k_*\). This gives the stated A3 floor for any lever retaining that ray. Equation (1) also bounds \(t\) as a function of \(x>0\), which allows the following direct application. [Proposition A3 and its ray hypothesis](../upper-new-lever/NOTES.md)

## An upper bound for the original Sidon problem

Set \(q=103/150\), \(\delta=1-q\), \(\kappa=7687/10000\), \(r_0=18167/20000\), and \(s=2880000/391819\). For every terminal limit with \(x\ge\kappa\), we show \(q(x+\delta t)<\kappa\) with a uniform positive margin.

For \(\kappa\le x\le r_0\), (1) gives \(t\le H(x)\), where we round \(C_*\) upward to \(C_+=5828428/10^6\) and put
\[
 H(z)=\frac{2+C_+(1-z)^2-z^2}{2z}
      =\frac{2+C_+}{2z}-C_++\frac{C_+-1}{2}z .
\]
The function \(z+\delta H(z)\) is convex for \(z>0\), so it suffices to test the two endpoints. For \(r_0\le x\le1\), we have \(r_0>1-1/s\), so the accepted four-fifths slope gives \(t\le s(1-x)\). Since \(\delta s>1\), the maximum of \(z+\delta s(1-z)\) on this interval occurs at \(r_0\). The three rational margins
\[
 \kappa-q(\kappa+\delta H(\kappa)),\quad
 \kappa-q(r_0+\delta H(r_0)),\quad
 \kappa-q(r_0+\delta s(1-r_0))
\]
all exceed \(1/50000\). [Four-fifths slope, §2.1](../upper-slope-floor/NOTES.md) · [Exact comparisons](check.log)

For each large \(N\), take \(M=\lfloor N/q\rfloor\). The fixed-density outer cover at \(\kappa\) and one final refinement give \(\exp(o(m))\) terminal pairs with \(O(m)\) vertices and records of size \(o(m)\), covering all Sidon targets of size \(\lceil\kappa m\rceil\). Retain pairs with record size plus independence number at least that target size. Every limit of retained pairs has \(x\ge\kappa\), so compactness and the strict margins give a uniform gap for all sufficiently large \(M\). [Fixed-density cover and retained pairs, §§1 and 4](../upper-slope/NOTES.md)

For independent retention at probability \(q\), the graph moment bound differentiated at \(y=1\) gives \(\mathbb E\alpha(G_q)\le q(x_m+\delta t_m)m\). A surviving target would exceed this mean by \(\Omega(m)\) even after allowing the entire record. Changing one of the \(O(m)\) independent site bits changes \(\alpha(G_q)\) by at most one, so bounded differences give probability \(\exp(-\Omega(m))\) per pair, and the union bound is still exponentially small. Since \(N<(M+1)q<N+1\), \(N\) is a binomial mode, of probability at least \(1/(M+1)\). Some host has exactly \(N\) points and all its Sidon subsets have size less than \(\kappa m\). Using \(M\le N/q\) gives (2). [Graph moment bound, Lemma 2](../upper-threshold/NOTES.md) · [Deletion criterion and concentration, A1 and C1](../upper-new-lever/NOTES.md)

## Reproduction and sources

Run from this directory with Python 3 using the standard library.

~~~sh
python3 -B check.py
~~~

The checker verifies the root and floor brackets, the three-group example, the three support bounds and the coefficient in (2). It enumerates actual doubles for a reflection and a pair of inverse translations. A separate five-layer example checks both exceptional cases and the surviving distance matchings from Lemma 2. [Expected output](check.log)

Phal and Gemini developed the fingerprint and random-host argument for this upper-bound problem. On the lower-bound side, Bailleul and Riblet proved the coefficient \(1/(3\sqrt3)\). The earliest proof of \(2/(3\sqrt3)\) in the available sources is the October 2026 sidon-palomar report, followed by Park's independent proof. The literature comparison is limited to the supplied offline sources. [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
