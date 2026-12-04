# Cyclic Sidon containers for the eight-block host

The eight-block host suppresses sections of **every** cyclic Sidon template of size at least \(0.95\sqrt v\) and period \(v\le 2M\), even when the template is selected after the host is revealed. Their largest section has size below \(0.875\sqrt{M/2}\) with probability tending to one. At template density \(0.998\) the bound is \(0.745\sqrt{M/2}\). The earlier theorem covered a prescribed subexponential list of arbitrary templates, or all templates of density tending to one at comparable periods. [Eight-block host, Lemma 7 and Theorem 9](../upper-hosts/NOTES.md)

At both coefficients there are target-size Sidon sets outside the first two classes of Theorem 3. The host excludes the three-interval counterexamples of Proposition 3a and the paired lifts from the stability follow-up. At \(c=3/4\), the **sum of the individual survival probabilities** outside all three classes exceeds \(2^{\sqrt M/5}\). Proposition 3b proves this using subsets of one Sidon set on two intervals. It also covers all the dense rulers in that construction by groups whose total probability bound tends to zero. Extending such a cover to all remaining seeds would give \(\ell(n)<c\sqrt n\). Both unrestricted bounds remain open. These results are on paper, with rational certificates for the constants. [Paired-lift counterexamples, Theorems A and B](../upper-structured-stability/NOTES.md)

Write \(I_M=\{0,\ldots,M-1\}\), \(m=\sqrt M\) and \(h=\sqrt{M/2}\). The independent deletion probabilities in the blocks indexed by \(\lfloor 8x/M\rfloor\) are
\[
                 (55,62,30,53,62,64,28,46)/100 .
\]
Write \(A_M\) for the retained set. Its size divided by \(M\) tends to \(1/2\) in probability. A Sidon set has distinct sums for distinct unordered pairs, including doubles. The function \(\ell(n)\) is the minimum, over \(n\)-point real sets, of their largest Sidon subset size. For a cyclic Sidon template \(T\subseteq\mathbb Z/v\), a section chooses at most one integer above each residue of \(T\). If \(\pi_v\) denotes reduction, put
\[
                  d_v(S,T)=|S|-|\pi_v(S)\cap T|.
\]
This is the fewest points one must discard from \(S\) to obtain a section. It accounts for both off-template residues and repeated lifts. For an integer Sidon \(S\) and \(v\ge M/4\) there are at most three pairs of different sites with the same residue. Each such pair uses a different positive multiple of \(v\) below \(M\).

## 1. A container theorem in the cyclic group

**Theorem 1.** Fix \(1/\sqrt2<a\le1\) and put
\[
                b(a)=\frac{a(1-a^2)}{2a^2-1},\qquad k=\lceil a\sqrt v\rceil .
\]
There is a deterministic family of \(\exp(O(v^{7/16}\log v))\) subsets of \(\mathbb Z/v\) covering every cyclic Sidon set of size at least \(k\). Each container \(C\) comes with a cyclic Sidon set \(B\subseteq C\) of size \(k\) such that
\[
                        |C\setminus B|\le (b(a)+o(1))\sqrt v .
\]
All errors are uniform over the sets for fixed \(a\). A cover here means that one container contains the whole set.

*Proof.* First fix a seed \(B\) of size \(k\). Its nonzero ordered differences are distinct, since \(s-u=s'-u'\ne0\) implies \(s+u'=s'+u\). Let \(D\) be these differences and \(E\) the missing nonzero residues. Then \(e=|E|=v-1-k(k-1)\). Write \(R_B(x)\) for the number of ordered triples with \(s+u-w=x\). For \(x\notin B\), a fixed \(s\in B\) contributes exactly one such triple if \(s-x\in D\) and zero if \(s-x\in E\). Indeed \(s-x=w-u\ne0\) uniquely specifies the ordered pair.

Take \(r=\lceil v^{1/4}\rceil\), \(X=\{x\notin B:R_B(x)<r\}\), and \(b=|X|\). For \(d\in E\) put \(f(d)=|\{(x,s)\in X\times B:s-x=d\}|\) and \(F=\sum_E f(d)\). Then
\[
       F\ge(k-r)b,\qquad F^2\le e\sum_E f(d)^2
                           \le e\bigl(F+b(b-1)\bigr).
\]
For the last inequality the diagonal contributes \(F\). Each ordered pair \(x\ne x'\) determines at most one ordered pair \(s,s'\) by \(s-s'=x-x'\), and hence at most one common \(d\). If \(b>0\) and \(k>r\), monotonicity of \(z^2/(z+b^2)\) for \(z>0\) gives
\[
       b\le \frac{e(k-r)}{(k-r)^2-e}
         \quad\text{when }(k-r)^2>e .
\]
Dividing the denominator by \(v\) gives the positive limit \(2a^2-1\). This proves \(b\le(b(a)+o(1))\sqrt v\), also when \(b=0\).

For each \(x\notin B\cup X\), each triple gives a witness \(\{s,u,w\}\subset B\) whose union with \(x\) violates Sidon. The witness has two or three sites, since \(w\in\{s,u\}\) would put \(x\) in \(B\). At most 27 ordered triples give the same witness. Each vertex belongs to at most two witnesses. In the role \(w\) it fixes the unordered pair summing to \(x+w\). In a positive role \(s\) it fixes the ordered pair of difference \(x-s\ne0\). Consequently a maximal disjoint family contains at least \(r/162\) witnesses, since each chosen witness meets at most six. This argument also works over the integers. [Phal and Gemini, fingerprint lemma](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

Select each seed element for \(U\) independently with probability \(p=v^{-1/16}\). The probability of missing all complete witnesses for any given \(x\) is at most \(\exp(-p^3r/162)\). A union bound costs \(v\), while \(p^3r\ge v^{1/16}\). By Markov's inequality \(|U|\le2pk\) with probability at least \(1/2\). For all sufficiently large \(v\) some such \(U\) excludes every \(x\notin B\cup X\) from
\[
              C_1(U)=\{z\in\mathbb Z/v: U\cup\{z\}\text{ is Sidon}\}.
\]
It follows that \(B\subseteq C_1(U)\subseteq B\cup X\). Enumerate the fingerprints of size \(O(v^{7/16})\), keeping the containers certified this way by at least one seed. Fix one certifying seed per container before thinning. A larger template contains a \(k\)-site seed, and every point of the template belongs to that seed's container because the fingerprint lies in the template. Counting the fingerprints proves the theorem.

**Endpoint obstruction.** Along \(v=2w\), \(w=q^2+q+1\), a cyclic Singer set in \(\mathbb Z/w\) gives by doubling a Sidon set of \(q+1\ge\sqrt{v/2}\) even residues. For an internal fingerprint \(U\) of \(o(\sqrt v)\) sites, an odd \(x\) can violate Sidon only through \(2x=u+u'\) with \(u,u'\in U\). A single occurrence has the wrong parity, and occurrences on both sides cancel. Each unordered pair gives at most two solutions modulo \(2w\). Hence \(C_1(U)\) contains at least \(w-2\binom{|U|+1}{2}\) odd residues. This puts a sharp endpoint on the range of \(a\) for a uniform \(O(\sqrt v)\) bound by these internal one-step fingerprints. [Singer construction, Bailleul and Riblet, §2.1](https://arxiv.org/abs/2605.03181) · [Integer parity obstruction](../upper-large-deficit/NOTES.md)

## 2. Sections in the random host

**Theorem 2.** Each row holds simultaneously for every \(v\le t_1M\) and every cyclic Sidon \(T\subseteq\mathbb Z/v\) with \(|T|\ge a\sqrt v\). With probability at least \(1-\exp(-\Omega(m))\), every section in \(A_M\) has fewer than \(Uh\) points. Thus every \(S\subseteq A_M\) with \(d_v(S,T)\le\rho m\) has fewer than \(ch\) points.

| \(a\) | \(t_1\) | Section bound \(U\) | Edits \(\rho\) | Target \(c\) |
|---:|---:|---:|---:|---:|
| \(19/20\) | \(2\) | \(7/8\) | \(1/100\) | \(89/100\) |
| \(499/500\) | \(2\) | \(149/200\) | \(1/300\) | \(3/4\) |
| \(77/80\) | \(3/10\) | \(373/500\) | \(1/400\) | \(3/4\) |

*Proof.* For \(v<M/4\), \(|T|(|T|-1)\le v-1\) gives \(|T|\le\sqrt v+1\le(1/\sqrt2+o(1))h\). For the remaining periods write \(t=v/M\in[1/4,t_1]\), and let \(d(z)\) be the deletion probability at physical position \(z\in[0,1)\). The probability that residue \(uM\), at a grid point \(0\le u<t\), has a surviving lift is
\[
 y_t(u)=1-\prod_{j\ge0,\ u+jt<1}d(u+jt).
\]
Let \(I=\int_0^t y_t(u)\,du\), \(J=\int_0^t y_t(u)^2\,du\), and \(L=\sup_{0\le u<t} y_t(u)\). The hit indicators of different residues for a fixed period are independent. Each \(C\) from Theorem 1 has \(O(\sqrt v)\) residues. Hoeffding's inequality bounds an upward deviation of any fixed \(\epsilon m\) in its number of hit residues by \(\exp(-\Omega_\epsilon(m))\). There are \(O(M)\) periods and in total \(\exp(o(m))\) containers. The bound therefore holds simultaneously, with exponential decay for fixed positive slack.

To estimate the mean on the certifying seed \(B\), partition \(I_v\) into the intervals on which \(y_t\) is constant. There are uniformly \(O(1)\) cells, including those of weight zero for \(t>1\). Let \(l_i\) and \(k_i\) be their numbers of sites and seed marks, and \(y_i\) their weights. Integer representatives of \(B\) are Sidon. For \(s=\lceil v^{3/4}\rceil\), their window inequality gives
\[
          \sum_i \frac{k_i^2}{l_i+s}\le1+(k-1)/s.
\]
Indeed expanding a length-\(s\) window at each seed mark, separately within each cell's own extended interval, gives at most \(s(s-1)\) off-diagonal coincidences in total. A positive difference \(j<s\) contributes at most \(2(s-j)\) by Sidon. Adding the diagonal \(sk\) and applying Cauchy–Schwarz in each cell gives the displayed inequality. [Weighted window count, Lemma 6](../upper-hosts/NOTES.md)

Set \(W=\sum_i(l_i+s)=v+o(v)\), \(z_i=k_i-k(l_i+s)/W\) and \(\bar y=\sum_i(l_i+s)y_i/W\). Subtracting \(k^2/W\) from the window bound gives \(\sum z_i^2/(l_i+s)\le1-a^2+o(1)\). Counts in each half-open cell differ by \(O(1)\) from \(M\) times its length. Thus \(\bar y=I/t+o(1)\) and \(\sum_i(l_i+s)(y_i-\bar y)^2=M(J-I^2/t)+o(M)\). Since \(\sum_i z_i=0\), Cauchy–Schwarz gives
\[
       \frac1m\sum_i y_i k_i
          \le \frac{aI}{\sqrt t}+
              \sqrt{(1-a^2)(J-I^2/t)}+o(1).
\]
The errors are uniform in \(v\) and the cells since \(1/4\le t\le2\). The additional residues of \(C\) cost at most \((b(a)+o(1))\sqrt v\,L\) in the mean. Any section also has at most \(\sqrt v+1\) points. Consequently, in units of \(h\), a simultaneous upper bound up to any fixed positive slack is
\[
 G_a(t)=\min\left\{\sqrt{2t},\
   a\sqrt{2I^2/t}+\sqrt{2(1-a^2)(J-I^2/t)}
                  +b(a)L\sqrt{2t}\right\}.                     \tag{1}
\]
The subexponential union runs over predetermined containers. All choices of template inside a container and all choices of surviving lifts are included.

### Rational certificate for (1)

For \(1/4\le t\le1\) the cell ends are \(0,t\) and the interior values \(i/8-jt\) with \(0\le i\le8,\ 0\le j\le3\). Changes of order can only occur at \(t=k/(8e)\) with \(1\le k\le8,\ 1\le e\le4\). Between these knots the cell widths, hence \(I,J\), are affine, and \(L\) is constant. At a knot a disappearing cell has zero width. The checker includes the endpoint values of \(L\) separately. For \(1\le t\le2\), \(I=1/2\), \(J=J(1)\) and \(L=18/25\). The exact fiber sums at the knots also give \(\max 2J=13822219/25000000\) at \(t=3/4\), the earlier bound for prescribed templates. [Exact block moments](../upper-hosts/check.py)

Split each knot interval into cells \([x,y]\) of width at most \(1/1024\), also cutting at \(3/10\). On such a cell \(I(t)/\sqrt t\) is at most the larger endpoint ratio, by affineness of \(I\) and concavity of \(\sqrt t\). Write \(I(t)=A+Bt\). Then \(V(t)=J(t)-I(t)^2/t\) is affine plus \(-A^2/t\). Its excess above the chord through \(V(x),V(y)\) is
\[
             \frac{A^2(t-x)(y-t)}{xyt}
                      \le \frac{A^2(y-x)^2}{4x^2y}.
\]
These bounds and \(\sqrt{2t}\le\sqrt{2y}\) enclose both arguments of the minimum in (1). Square roots are rounded upwards to \(10^{-12}\) by integer square roots. The upper enclosures, rounded upwards again to millionths, are \(0.871237,\ 0.744275,\ 0.745214\) in row order. They are strictly below \(U\), and \(U+\sqrt2\,\rho<c\) in each row. This proves Theorem 2.

## 3. Which seeds the host excludes

**Theorem 3.** Choose either of the first two rows of Theorem 2. For each sufficiently large even \(M\) put \(k=k_M=\lceil ch\rceil\) and consider the \(k\)-site integer Sidon seeds \(S\subseteq I_M\). With probability \(1-\exp(-\Omega(m))\), the host contains no seed with any of the following properties.

1. There is a period \(v\le 2M\) and a cyclic Sidon \(T\subseteq\mathbb Z/v\) of size at least \(a\sqrt v\) such that \(d_v(S,T)\le\rho m\).
2. There is an integer arithmetic progression \(P\subseteq I_M\) containing \(S\) such that at most \(m/5\) sites \(x\in P\setminus S\) have fewer than \(M^{1/4}\) ordered representations \(x=s+u-w\) with \(s,u,w\in S\). The full interval is one permissible \(P\).
3. There is an integer Sidon set \(B\subseteq I_L\) with \(|B|\ge(134/135)\sqrt L\) and \(\sqrt L\le(501/500)k\). At least \(k-\rho m\) distinct labels \(j\in B\) have \(F_j\cap S\ne\varnothing\) in one of the following systems of sites.

   - \(F_j=\{f(j)\}\), where \(f:I_L\to I_M\) is injective and is a translation on each of at most three consecutive intervals partitioning \(I_L\).
   - \(F_j=\{x\in I_M:x\equiv u+dj\bmod v\}\), where \(M/2\le v\le 2M\) and \(j\mapsto u+dj\bmod v\) is injective on \(I_L\).

For the unrestricted implication, let \(\mathcal R_M\) consist of the seeds outside all three classes, and let \(p_x\) be the retention probability at \(x\). Suppose each \(S\in\mathcal R_M\) has \(|S\cap C|\ge r\) for some member of a predetermined family \(\mathcal C_M\) of pairs \((C,r)\), where \(C\subseteq I_M\), \(|C|\le K m\) for a fixed \(K\), and \(1\le r\le\min(k,|C|)\). If
\[
 \limsup_{\substack{M\to\infty\\2\mid M}}
    \sum_{(C,r)\in\mathcal C_M} Q(C,r)<1,\qquad
 Q(C,r)=\inf_{z\ge1} z^{-r}\prod_{x\in C}(1+(z-1)p_x),           \tag{2}
\]
then for every sufficiently large \(n\) there is an \(n\)-element integer set in \(I_{2n}\) whose largest Sidon subset has size **strictly below \(c\sqrt n\)**. In particular \(\ell(n)<c\sqrt n\). One may first omit any further seed family whose probability of appearing in the unconditioned host is \(\exp(-\Omega(m))\). One term in (2) can account for every seed requiring the same occupancy event. A sufficient structural statement would give \(\exp(o(m))\) such pairs with \(\sum_{x\in C}p_x\le r-\eta m\) for one fixed \(\eta>0\).

*Proof.* Theorem 2 excludes the first class at the specified size with failure probability \(\exp(-\Omega(m))\). For the second class, use the disjoint witnesses from Theorem 1 over the integers and sample \(U\subset S\) with probability \(M^{-1/16}\) per site. There is a choice with \(O(M^{7/16})\) sites that excludes every site with at least \(M^{1/4}\) representations outside \(S\) in \(P\). Thus
\[
     S\subseteq \{x\in P:U\cup\{x\}\text{ is Sidon}\}=C
                 \quad\text{and}\quad |C|\le k_M+m/5 .
\]
There are \(O(M^3)\) progressions (a start, step and length suffice, taking step one for singletons). Enumerate them and the fingerprints before thinning, keeping containers of the displayed size. Their number is \(\exp(o(m))\). Each has mean retained size at most \((18/25)(k_M+m/5)\). The strict inequality
\[
                         (18/25)(c+\sqrt2/5)<c
\]
holds for both \(c=89/100\) and \(c=3/4\). Hoeffding and a union bound give failure probability \(\exp(-\Omega(m))\). Any larger surviving Sidon set would contain a seed of exactly \(k_M\) sites.

For property 3 the sets \(F_j\) are pairwise disjoint, each with at most two sites. Three shifts and two cut points suffice to describe the first map once \(L\) is known. The second map is described by \(L,v,u,d\), with \(u,d\) taken modulo \(v\). Thus there are polynomially many systems, all available before thinning. The distinct positive differences in \(B\) give \(L-1\ge\binom{|B|}{2}\), and the hit requirement gives \(|B|\ge k-\rho m\). Hence \(L=\Theta(M)\) wherever property 3 can hold. At deficit \(1/135\) the interval cover gives \(\exp(o(m))\) containers for all such \(B\) at each length, each of size at most \((115/108)\sqrt L\), uniformly over these lengths. [Unsigned-distance cover, Theorem 1](../upper-new-cover/NOTES.md)

Each label is hit with probability at most \(1-(7/25)^2=576/625\), independently across distinct labels. For a single container the expected number hit is at most
\[
        \frac{576}{625}\frac{115}{108}\frac{501}{500}k
                     =\frac{15364}{15625}k.
\]
In both rows \((261/15625)c/\sqrt2>\rho\). A surviving seed would require at least \(k-\rho m\) hits, a fixed multiple of \(m\) above that mean. Hoeffding on \(O(m)\) labels and the union bound exclude every such seed with exponentially small failure probability. This proof also allows any additional collection of \(\exp(o(m))\) predetermined systems of pairwise disjoint fibers of at most two sites with \(L\le2M\). In particular all choices of lifts from any one such system are included. The residue case builds on the local density condition in the stability follow-up. [Local templates, Theorem B](../upper-structured-stability/NOTES.md)

To prove the implication from (2), take \(M=2n\). In block \(i\) of size \(M_i=M/8+O(1)\) let \(p_i\) be the retention probability. Choose integers \(n_i=p_iM_i+O(1)\) of total \(n\), possible since \(\sum_i p_iM_i=n+O(1)\). Condition on exactly \(n_i\) retained sites in each block. This event has probability \(M^{-O(1)}\). A binomial mode has probability at least \(1/(M_i+1)\), the chosen count is within \(O(1)\) of the mode, and the ratios of consecutive binomial probabilities there tend to one. The eight counts are independent. Thus the three exclusions still fail with probability at most \(\exp(-\Omega(m))\) under the conditioning.

Given these counts each block is a uniform \(n_i\)-subset, independently across blocks. Write \(q_x=n_i/M_i\) on block \(i\). The conditional probability of retaining a fixed set \(J\) is at most \(\prod_{x\in J}q_x\) by sampling without replacement. For \(z\ge1\), expand \(z^{|A_M\cap C|}=\prod_{x\in C}(1+(z-1)\mathbf1_{x\in A_M})\). All coefficients are nonnegative, so its conditional mean is at most \(\prod_{x\in C}(1+(z-1)q_x)\). Each factor is at most \((1+O(1/M))(1+(z-1)p_x)\), uniformly in \(z\), since \(q_x=p_x+O(1/M)\) and \(p_x\ge9/25\). Markov's inequality and \(|C|\le K m\) bound the conditional probability of \(|A_M\cap C|\ge r\) by \((1+O(1/m))Q(C,r)\). Sum once per pair. By (2), some host of exactly \(n\) points avoids every residual seed as well as the three excluded classes. Every larger Sidon set would contain a \(k\)-site seed.

For the stated structural condition, take \(z=e^\lambda\). Using \(\log(1+u)\le u\), we obtain \(\log Q(C,r)\le-\lambda\eta m+(e^\lambda-1-\lambda)K m\). A sufficiently small fixed \(\lambda>0\) makes this at most \(-\lambda\eta m/2\). Summing over \(\exp(o(m))\) groups proves (2).

Two other applications of the same estimates are available.

- A further class may be covered by a prescribed list of \(\exp(o(m))\) cyclic templates of arbitrary sizes and periods, with more edits allowed. The earlier eight-block estimate is \(U_0=\sqrt{13822219/25000000}\) in units of \(h\). Its proof gives exponentially small failure at any fixed slack, by Hoeffding on \(O(m)\) hit indicators per template. Thus \(m/10\) edits suffice at \(c=89/100\), and \(m/225\) at \(c=3/4\), since \(U_0+\sqrt2/10<89/100\) and \(U_0+\sqrt2/225<3/4\). This statement allows all lifts of each listed template. [Eight-block bound and concentration](../upper-hosts/NOTES.md)
- After groups of total cost \(o(1)\) have been covered, any leftover seed \(S\) may contribute the single pair \((S,k)\). Here \(Q(S,k)=\prod_{x\in S}p_x\le(18/25)^k\), by letting \(z\to\infty\). Thus \(\exp(m/5)\) leftover seeds at \(c=89/100\), or \(\exp(m/6)\) at \(c=3/4\), cost \(o(1)\). The rates are strictly below \((c/\sqrt2)\log(25/18)\), using \(\log(25/18)>14/43\) from the power series for \(\log((1+z)/(1-z))\) at \(z=7/43\). Taking one pair per seed across the whole of \(\mathcal R_M\) fails at \(c=3/4\), as quantified below.

### Three intervals disprove the original hypothesis

**Proposition 3a.** For each of the first two rows and every sufficiently large even \(M\), there is a \(k\)-point integer Sidon set \(S\subseteq I_M\) failing properties 1 and 2 of Theorem 3. It satisfies property 3 using a map that is a translation on three intervals.

*Proof.* Write \(\beta=c/\sqrt2\). Take the least prime \(q\ge k\). The prime number theorem gives \(q/k\to1\). Take \(k\) standard representatives from a cyclic Singer set of \(q+1\) points modulo \(q^2+q+1\). They form an integer Sidon set \(B\subset I_W\), where \(W\) is \(q^2+q+1\) rounded up to a multiple of 30. Thus \(W\sim k^2\sim\beta^2 M\). [Singer construction and prime-scale estimate, Bailleul and Riblet, §2.1](https://arxiv.org/abs/2605.03181)

Put \(L=W/3,\ D=16W/15\). Map \(jL+u\) to \(jD+u\) for \(j=0,1,2\) and \(0\le u<L\), and let \(S\) be the image of \(B\). It lies in \(I_M\) since \(2D+L=(37/15)W\) and \((37/15)\beta^2<1\) in both rows. The value of a pair sum determines the sum \(i\) of its block indices because the intervals \(iD+[0,2L-2]\) are disjoint. An equality then gives an equality of sums in \(B\), proving that \(S\) is Sidon. Since \(k/\sqrt W\to1\), the map and the labels \(B\subset I_W\) meet the two size conditions of property 3.

All triples \(s+u-w\) lie in the intervals \(iD+(-L,2L)\), with \(-2\le i\le4\). The gap \([2L,D-L]\) therefore has zero representations and length \(D-3L=W/15\). To see how much of it belongs to a containing progression, write \(b_j\) for the label counts in the three intervals of length \(L\). Apply the window inequality in Theorem 2 with window length \(\lceil W^{3/4}\rceil\) to \(B\). It gives \(\sum_j b_j^2\le L+o(W)\). Since \(\sum_j b_j=k\sim\sqrt W\), subtracting \(k^2/3\) gives \(b_j=k/3+o(k)\) in each interval. Thus the span of \(S\) contains the gap. If a containing progression has step \(g>0\), the \(\binom{b_0}{2}\) distinct positive differences in the first block are multiples of \(g\) below \(L\), so \(g=O(1)\). Every such progression contains \(\Omega(M)\) sites of the gap. This disproves property 2.

For property 1 let \(A\subseteq\mathbb Z/v\) be the union of the projected intervals \(jD+I_L\). We bound the number of marks in \(A\) of any cyclic Sidon \(T\) with \(|T|\ge a_0\sqrt v\), where \(a_0=19/20\) works in both rows. When \(v\asymp W\), take subsequential limits \(s,\mu,x\) of \(|T|/\sqrt v, |A|/v, |T\cap A|/\sqrt v\). Cut \(I_v\) at the endpoints of the arcs. The window inequality of Theorem 2 and Cauchy–Schwarz within \(A\) and its complement give
\[
       \frac{x^2}{\mu}+\frac{(s-x)^2}{1-\mu}\le1,\qquad
       (x-s\mu)^2\le (1-s^2)\mu(1-\mu).                         \tag{3}
\]
Indeed the cells inside \(A\) have total extended length \(|A|+O(v^{3/4})\), and likewise for its complement. A cell group of limiting mass zero has limiting mark count zero after division by \(\sqrt v\), which gives the endpoint interpretation of (3). In particular \(x^2\le\mu\).

- If \(v\le9W/10\), the cardinality bound gives \(|T|\le\sqrt{9W/10}+1\).
- For \(9W/10\le v\le4W/3\), the three starts are \(0,D-v,2(D-v)\) modulo \(v\), and \(|D-v|\le4W/15\). One interval of length \(L+2|D-v|\le13W/15\) projects over \(A\). By (3), \(|T\cap A|\le(\sqrt{13/15}+o(1))\sqrt W\).
- For \(4W/3\le v\le2M\), we have \(|A|\le W\) and \(\mu\le3/4\). By (3), every limit of \(|T\cap A|/\sqrt W\) is bounded by
  \[
  s\sqrt\mu+\sqrt{1-s^2}\sqrt{1-\mu}
      \ \le\ a_0\sqrt{3/4}+\sqrt{1-a_0^2}\sqrt{1/4}
      =\frac{19\sqrt3+\sqrt{39}}{40}<\frac{49}{50}.
  \]
  The first bound uses \(\sqrt{|A|/W}\le1\). For the second, the expression is the inner product of two unit vectors in the first quadrant. As \(\sqrt\mu\le\sqrt{3/4}<a_0\le s\), their angle is smallest at \(\mu=3/4,\ s=a_0\).

The first two bounds are also strictly below \(49/50\) in units of \(\sqrt W\) in the limit. The estimates are uniform, since \(v/W\) ranges over a compact interval in the last two cases and the number of cells is bounded. But \(k-\rho m=(1-\rho/\beta+o(1))\sqrt W\) with \(1-\rho/\beta>49/50\) in both rows. Since \(\pi_v(S)\subseteq A\), every eligible \(T\) misses too many marks. This proves the proposition.

The reviewer's two-interval example for \(c=3/4\) also follows from (3). Split the same \(B\) at \(L=W/2\) and move the upper half to start at \(D=M-L\). Then \(D/W\to55/18\). The two sum bands and the mixed band are disjoint. The same window and progression argument gives a gap of length \(D-3L=(7/16+o(1))M\) with zero triple representations. For \(v\le19W/20\), \(|T|\le\sqrt{19W/20}+1\). For \(19W/20\le v\le16W/15\), the projected union has size at most \(L+|D-3v|\le(127/180+o(1))W\). For \(v\ge16W/15\), apply (3) with \(\mu\le15/16\) and \(s\ge499/500\). The three upper coefficients are respectively \(\sqrt{19/20}\), \(\sqrt{127/180}\), and \((499/500)\sqrt{15/16}+\sqrt{1-(499/500)^2}/4\). All are below \(99/100<1-\rho/\beta\). This verifies the obstruction in the \(3/4\) row raised by founder at review entry 9262. The two-interval map also satisfies property 3.

An independent construction of cx-north-wren gives more than \(\exp(m/5)\) counterexamples to properties 1 and 2 in each row, using paired lifts of dense integer labels. In that construction the label interval has length \(W\sim k^2\), the period is \(2W-1\sim c^2M>M/2\), and one lift per label is chosen. The second system in property 3 therefore covers every lift assignment. [Paired-lift construction and finite witnesses, Theorem A](../upper-structured-stability/NOTES.md)

**Finite witness (exact computation).** A single 60-site set gives examples of Proposition 3a at both target sizes. For \(0\le i<60\), take \(b_i\) to be the standard residue of \(i+60((i-2^i)\bmod61)-778\) modulo 3660. These are translated Ruzsa labels in \(I_{3600}\). Map them by the three-interval construction with \(L=1200,\ D=3840\). The resulting \(S\) has distinct integer pair sums, span \([0,8628]\) and gcd of differences one. Thus every containing progression includes that entire span. Direct triple counts give the fourth column. In both rows \(\rho\sqrt M<1\), so property 1 would require the entire projection to lie injectively in a dense cyclic Sidon template. [Ruzsa construction, Park, §2](https://doi.org/10.5281/zenodo.24528338)

| \(c\) | \(M\) | \(k_M\) | Poorly represented sites in the span | Periods admitting a qualifying template |
|---:|---:|---:|---:|---:|
| \(89/100\) | 9088 | 60 | 3570 | 0 of 18176 |
| \(3/4\) | 12800 | 60 | 3870 | 0 of 25600 |

For the first row the exact verifier in the stability follow-up finds 1,291 injective Sidon projections. A period \(v<60\cdot59+1\) fails the difference count, and repeated pair sums preclude an injective Sidon projection at any period. At each period that passes, the verifier partitions the possible extra residues into groups whose members conflict pairwise in the presence of the fixed seed. At most one extra can be used from each group. The smallest shortfall from \(\lceil(19/20)\sqrt v\rceil\) is six. The second row requires a denser template, so it inherits the exclusions up to 18,176. [Finite extension verifier](../upper-structured-stability/check.py)

For \(18176<v\le25600\), a qualifying template would contain a subtemplate of exactly \(\lceil(499/500)\sqrt v\rceil\) sites containing the projected seed. Call its extra residues \(E\) and put \(r=|E|=\lceil(499/500)\sqrt v\rceil-60\). For \(u=400\), count \(n_z=|E\cap(z+I_u)|\) in cyclic windows. A difference \(1\le d<u\) in the positive integer difference set \(D_S\) of the fixed seed cannot occur between two extras. Any other \(d\) occurs at most once as an ordered difference. Thus
\[
 (ur)^2=\left(\sum_z n_z\right)^2
 \le v\sum_z n_z^2
 \le v\left(ur+2\sum_{\substack{1\le d<u\\d\notin D_S}}(u-d)\right)
 = v(ur+16982).
\]
The off-diagonal count includes both orientations. The checker computes the minimum of \((ur)^2-v(ur+16982)\) over these remaining periods as \(40{,}323{,}364>0\), a contradiction in every case. These finite witnesses and the asymptotic argument above can be checked independently. [Exact constants and witness](check.py)

### The residual first moment at three quarters

**Proposition 3b.** At \(c=3/4\), for every sufficiently large even \(M\),
\[
       \sum_{S\in\mathcal R_M}\prod_{x\in S}p_x > 2^{m/5}.
\]
This already holds for subsets of one predetermined integer Sidon set \(D\), even after omitting the digit class \(\mathcal D(1/2000,1/20)\) from the stability follow-up. Moreover, put \(L=\lfloor M/3\rfloor\) and translate the upper half of \(I_{2L}\) right by \(L\). For every Sidon ruler of size at least \((134/135)\sqrt{2L}\) in that interval, take all \(k\)-subsets of its image. This entire family admits a cover with total cost \(\exp(-\Omega(m))\) in (2). [Digit class, Theorem F](../upper-structured-stability2/NOTES.md)

*Construction.* This is the two-interval construction proposed by founder at review entry 9507. Put \(L=\lfloor M/3\rfloor,\ W=2L\), and move the upper half of \(I_W\) right by \(L\), keeping its lower half fixed. Call the map \(f\) and its image \(J=I_L\cup(2L+I_L)\). The three possible pair-sum bands have starts \(0,2L,4L\) and widths \(2L-1\). An equality determines the band, then the preimage sum. Thus \(f\) preserves the Sidon property.

Choose the largest prime \(q\) with \(v_0=q^2+q+1\le W\). The prime number theorem gives \(q\sim\sqrt W\). A Singer set has \(q+1\) marks and all \(q(q+1)=v_0-1\) nonzero ordered differences, so a translate contains residues 0 and 1. Take its standard representatives \(B_0\subset I_W\) and put \(D=f(B_0)\), \(d=|D|\). Write \(\beta=3/(4\sqrt2)\) and \(\tau=3\sqrt3/8\). Then \(k/m\to\beta,\ d/m\to\sqrt{2/3},\ k/d\to\tau\). [Singer construction](https://arxiv.org/abs/2605.03181)

Uniformly for unions \(H\) of a bounded number of integer intervals,
\[
            |D\cap H|/d=|J\cap H|/W+o(1).
\]
Indeed partition \(I_W\) at the interval endpoints of \(f^{-1}(H)\). The centered window inequality in Theorem 2 has squared deviation \(1-d^2/(W+O(W^{3/4}))+o(1)=o(1)\). Cauchy–Schwarz gives error \(o(d)\) in the combined mark count, uniformly in those endpoints.

*Which subsets are residual.* Choose a uniformly random \(k\)-subset \(S\) of \(D\) containing \(0,1,\max D\). Every progression containing \(S\) has step one and contains \(D\). Each \(x\in D\setminus S\) has zero representations \(x=s+u-w\) in \(S\), by uniqueness of pair sums in \(D\). Since \(d-k>m/5\), property 2 fails for every choice.

For property 1 take \(a=499/500\) and \(\rho=1/300\). Periods \(v<M/4\) have fewer than \(k-\rho m\) marks by the difference bound. For \(v\ge M/4\) put \(A=\pi_v(J)\). Any certifying seed \(B\) in Theorem 1 meets \(A\) in at most \((\sqrt{3/4}+o(1))d\) marks, as follows.

- For \(v\le3L/2\), use \(|B|\le\sqrt{3L/2}+1\).
- For \(3L/2\le v\le2L\), the starts of the two projected intervals are \(0,2L-v\). One arc of length \(3L-v\le3L/2\) covers both. Formula (3) gives \(|B\cap A|\le\sqrt{|A|}+o(d)\).
- For \(v\ge2L\), \(|A|\le W\) and \(|A|/v\le2/3\). Indeed \(|A|=v-L\) for \(2L\le v\le3L\), and \(|A|\le2L\) afterwards. The angle bound following (3) gives
  \[
    |B\cap A|/d\le a\sqrt{2/3}+\sqrt{1-a^2}\sqrt{1/3}+o(1)
       <\sqrt{3/4}.
  \]

Passing from \(B\) to its container adds at most \((\sqrt3\,b(a)+o(1))d\) marks since \(v\le2M\). Passing from residues back to \(D\) adds at most three sites by distinct differences. As \(\sqrt{3/4}+\sqrt3\,b(a)<9/10\), property 1 would place at least \(k-\rho m\) points of \(S\) in one of \(\exp(o(m))\) fixed subsets of \(D\), each of size at most \(9d/10\).

For the first system of property 3, the entire image of its label interval \(I_{L'}\) is a union of at most three intervals of total length \(L'\le(501k/500)^2\). Equidistribution bounds its fraction of \(D\) by \((501\tau/500)^2+o(1)<1/2\), whereas \(k-\rho m>d/2\). For the residue system, the interval cover used in Theorem 3 has at most \((115/108)(501/500)k\) labels per container. At most one pair of sites in \(D\) has the same residue modulo \(v\ge M/2\), since the only possible positive difference is \(v\). Thus the preimage of any one container meets \(D\) in fewer than \(7d/10\) sites for large \(M\). There are \(\exp(o(m))\) such subsets, counting all systems as in Theorem 3.

For the additional digit class, at least \(k-m/20\) sites must lie in adjacent pairs \(\{x_0+gj,x_0+gj+1\}\) over dense Sidon labels \(j\in I_{L'}\), with \(g\ge3\) and \(L'\le M/3+O(1)\). The interval cover at deficit \(1/2000\) gives at most \((1+96/2000)\sqrt{L'}\) labels per container. Only one positive difference in \(D\) equals 1, so the union of its fibers meets \(D\) in at most one more site than its number of labels. Its fraction of \(D\) is at most \((1+96/2000)/\sqrt2+o(1)<3/4\). There are polynomially many placements and \(\exp(o(m))\) containers, as in Theorem F of the follow-up. [Uniform interval cover](../upper-large-deficit/NOTES.md) · [Digit fibers and placements](../upper-structured-stability2/NOTES.md)

The expected intersection of \(S\) with any fixed subset of size at most \(9d/10\) is at most \(9k/10+O(1)\), including the three forced sites. Each candidate from the preceding bounds requires at least \(k-m/20\) hits, an excess of \(k/10-m/20-O(1)=\Omega(m)\) since \(\beta>1/2\). On the unforced sites the product expansion in Theorem 3 applies with inclusion probability \((k-3)/(d-3)\). Its fixed-slack exponential bound and a union bound show that a fraction \(1-\exp(-\Omega(m))\) of these \(S\) belong to \(\mathcal R_M\) and lie outside the digit class.

*Weight of the residual subsets.* The eight host blocks contain limiting fractions
\[
        (\alpha_0,\ldots,\alpha_7)=(3,3,2,0,0,2,3,3)/16
\]
of \(D\), by equidistribution on \(J\). Sampling without replacement gives block counts \(k\alpha_i+o(m)\) for a fraction \(1-o(1)\) of the seeds. For example, the probability of a deviation larger than \(m^{2/3}\) from a block's mean tends to zero. With \(p_i\) the retention probabilities, \(\prod_i p_i^{16\alpha_i}>2^{-16}\). Each such typical seed therefore has weight at least \(2^{-k}\) for large \(M\). Almost all of the \(\binom{d-3}{k-3}\) choices are both typical and residual.

Write \(H(t)=-t\log t-(1-t)\log(1-t)\). Stirling's formula gives a logarithmic lower bound \(d(H(\tau)-\tau\log 2)+o(m)\) for their total weight. Since \(1/2<\tau<13/20\), monotonicity of \(H\) on this interval gives
\[
   H(\tau)-\tau\log2 \ \ge\ H(13/20)-(13/20)\log2
                      >(\log2)/4 .
\]
The strict inequality is \(20^{20}>13^{13}7^7\,2^{18}\). As \(d/m\to\sqrt{2/3}>4/5\), this proves the claimed divergence.

*Cost of covering the whole family.* Now allow every integer Sidon \(B'\subset I_W\) of size at least \(s_0\sqrt W\), with \(s_0=134/135\), and every \(k\)-subset of \(f(B')\). Apply the interval cover at deficit \(1/135\). For each container \(C\) containing an eligible \(B'\), fix a Sidon subset of \(C\) of size \(\lceil s_0\sqrt W\rceil\) before thinning. The weight \(p_{f(j)}\) on \(I_W\) has limiting mean \(\bar p=\sum\alpha_i p_i=839/1600\) and standard deviation at most \(9/50+o(1)\), half its range. Apply the weighted window inequality from Theorem 2 to this fixed subset, with weights \(p_{f(j)}\). The rest of \(C\) has at most \((115/108-s_0)\sqrt W\) sites. Uniformly over all containers this gives
\[
  \frac1m\sum_{x\in f(C)}p_x
  \le\sqrt{2/3}\left(\bar p+\frac9{50}\sqrt{1-s_0^2}
                   +\frac{18}{25}(115/108-s_0)\right)+o(1)<\frac12 .
\]
Here the centering term \(s_0\bar p\) was bounded by \(\bar p\). Every seed in the family requires \(k\) points in one \(f(C)\). Taking \(z=17/16\) in (2), using \(\log z\ge2/33\) and \(\log(1+u)\le u\), gives \(Q(f(C),k)\le\exp(-m/1200)\) for large \(M\), since \(1/32-(2/33)\beta<-1/1200\). Summing over \(\exp(o(m))\) containers gives the asserted cost. This accounts for exponentially many residual seeds through their shared occupancy events. [Interval cover, Theorem 1](../upper-new-cover/NOTES.md)

**Finite check.** At \(M=2842\), the translated Singer construction with \(q=43\) gives \(d=44\), \(k=29\) and three forced sites. In the unconditioned host, the expected number of surviving anchored \(29\)-subsets is between 68 and 69. The probability that even one survives is at most \(6264/10^6\). For the first number the checker takes the coefficient of degree 26 in \(\prod(1+p_x z)\) over the unforced sites. For the second it sums the coefficients of degrees at least 26 in \(\prod(1-p_x+p_x z)\). Both are multiplied by the probability of retaining the three anchors. These exact rational calculations concern all the anchored subsets of this ruler. [Finite checker](check.py)

**Corollary 4 (unconditional modular obstruction).** With failure probability \(\exp(-\Omega(m))\), every integer Sidon subset of \(A_M\) of size at least the stated target contains the indicated number of vertex-disjoint modular collisions, for **each** integer \(v\) in the stated interval. A collision consists of two different unordered integer pairs with sums congruent modulo \(v\). All their integer sums are distinct by the Sidon property.

| Target size | Period range | Number of disjoint collisions |
|---:|---:|---:|
| \((89/100)h\) | \(2M/5\le v\le21M/50\) | \(>m/400\) |
| \((3/4)h\) | \(9M/32\le v\le3M/10\) | \(>m/1600\) |

*Proof.* Take a seed of size \(k_M\) from the subset. On its sites form the hypergraph whose edges are the supports of the modular collisions, of size at most four. After removing a vertex cover, all surviving pair sums are distinct modulo \(v\), and the projection is injective. Indeed \(x\equiv y\) for distinct remaining sites would give \(2x\equiv x+y\).

For the first range use \(a=19/20,\rho=1/100\). For the second use the local row \(a=77/80,\rho=1/400\). In the two rows respectively,
\[
 \frac{19}{20}\sqrt{21/50}+\frac1{100}<\frac{89}{100\sqrt2},
 \qquad
 \frac{77}{80}\sqrt{3/10}+\frac1{400}<\frac{3}{4\sqrt2}.
\]
Thus if a vertex cover had at most \(\rho m\) sites, the remaining marks would supply their own cyclic template of at least \(a\sqrt v\) points and be within \(\rho m\) edits of the original seed. Theorem 2 excludes this simultaneously for every such \(v\). The union of a maximal matching is a vertex cover, so there are more than \(\rho m/4\) disjoint edges. The periods shown are at least \((ch)^2\), where the elementary cardinality bound \(|T|\le\sqrt v+1\) alone permits a clean projection of the target size.

## 4. What the interval estimates supply

The first interval theorem covers deficit \(1/1001\) with coefficient 3600. The later uniform theorem covers deficits through \(2/25\), with coefficient 96 through \(1/100\) and 4992 through \(2/25\). The smaller-container theorem gives coefficients 37.5 at \(1/100\) and 35.9 at \(1/135\). These estimates bound the number of sites in a one-step container at high interval density. The seeds in Theorem 3 have interval deficit tending to \(1-c/\sqrt2\), approximately \(0.371\) or \(0.470\). Both exceed \(1-1/\sqrt2\), where the even Singer seed already forces linearly many sites in every one-step container with a small internal fingerprint on the full interval. [Initial interval stability](../upper-stability/NOTES.md) · [Uniform cover and parity obstruction](../upper-large-deficit/NOTES.md) · [Smaller constants, Theorem 1](../upper-smaller-k/NOTES.md)

**Proposition 5 (integer extensions on progressions).** At \(c=89/100\), Theorem 3 may also discard seeds lying in an integer Sidon set of size at least \((134/135)\sqrt L\) on any progression of \(L\le2M/3\) sites. At \(c=3/4\) the same holds for \(L\le19M/40\). These exclusions are unconditional for the random host.

*Proof.* A progression corresponds to an interval of \(L\) integers by subtracting its start and dividing by its step. Since \(\binom{k_M}{2}\le L-1\) by distinct positive differences, a progression containing a seed has \(L=\Omega(M)\). The cover at deficit \(1/135\) used in Theorem 3 therefore applies. Each container has at most \((115/108)\sqrt L\) sites, and the mean number retained is at most \((18/25)(115/108)\sqrt L=(23/30)\sqrt L\). For \(s=2/3\) and \(19/40\) respectively, the margins \(c^2/2-(23/30)^2s\) are \(2267/540000\) and \(37/18000\). Hoeffding and the polynomial count of progressions exclude all such seeds together with exponentially small failure probability. The earlier interval cover had size coefficient \(1709/1350\) and gave \(s=19/40\) and \(1/3\) in the same argument. [Unsigned-distance cover](../upper-new-cover/NOTES.md) · [Earlier interval cover and verification](../upper-smaller-k/VERIFY.md)

**Proposition 6 (the cost of fixing the lifted sites).** Put \(\beta=c/\sqrt2\). For \(c=89/100\) take \(L=2\), and for \(c=3/4\) take \(L=3\). For arbitrarily large even \(M\), given any \(\exp(o(m))\) prescribed ordinary integer Sidon sets \(D\subseteq I_M\), there is a Sidon section \(S\) of exactly \(k_M\) sites such that
\[
                    |S\setminus D|>\gamma m\quad\text{for every listed }D
\]
for any fixed \(\gamma<\beta(1-1/L)\). In particular one may take \(\gamma=0.31\) and \(0.35\) in the respective rows.

*Proof.* Take a Singer template of size \(k=q+1\) and period \(w=q^2+q+1\) as \(q\) runs through increasing primes. Take \(M\) to be the largest even integer at most \(k^2/\beta^2\). Then \(k=\lceil\beta\sqrt M\rceil\) eventually and \(Lw\le M\) because \(L\beta^2<1\). Independently for each template residue \(r\in I_w\), choose one of \(r,r+w,\ldots,r+(L-1)w\) uniformly. Every resulting \(S\) is Sidon by reduction modulo \(w\). For a fixed \(D\), across all the fibers it can have at most \(L-1\) pairs with both endpoints in the same fiber within \(I_{Lw}\). Their positive differences are distinct elements of \(\{w,2w,\ldots,(L-1)w\}\). Hence the expected intersection with \(S\) is at most \((k+L-1)/L\). It is a sum of \(k\) independent indicators. Hoeffding and the subexponential family size give a choice of \(S\) with all the claimed distances. One cyclic template accommodates every choice in this construction. [Earlier lower bound from lifted Singer sections](../upper-large-deficit/NOTES.md)

For the unrestricted problem, the missing step at either coefficient is a cover of all the remaining seeds with total cost as in (2), or a direct bound on the probability of their union. The prescribed template families and the progression extensions of Proposition 5 have exponentially small failure probability and may be removed first. Theorem F of the stability follow-up also excludes its digit class at \(c=3/4\). Proposition 3b shows that removing this extra class still leaves an exponentially large sum of individual survival probabilities. Corollary 4 forces disjoint modular collisions in every surviving seed in its stated period ranges. The ordinary embedding into \(\mathbb Z/(2M)\) gives cyclic density \(c/2+o(1)\), below either global density threshold. [Digit-class exclusion](../upper-structured-stability2/NOTES.md)

## Reproduction and sources

From the repository root run

    python3 -B experiments/erdos530/upper-structured-host/check.py
    python3 -B experiments/erdos530/upper-hosts/check.py
    scripts/check.sh

The first script recomputes (1) with rational interval bounds, the fiber and progression estimates, and the period cutoffs in Proposition 3a. For Proposition 3b it checks the block weights, entropy comparison, geometric caps, occupancy exponent, finite first moment and union probability. It also verifies the 60-site witness at both sizes and the signed counts and finite exception inequality on all 1,940 cyclic Sidon seeds of size at least two in moduli 3 through 15. The repository check audits the existing Lean development. The new theorems are on paper. The offline sources consulted were Phal and Gemini for the window and fingerprint arguments, Bailleul and Riblet for Singer covering and Park for the lower-bound use of occupied cyclic residues. The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$. Here the upper estimate needs simultaneous control of large subsets of a particular host. A broader literature and priority check was unavailable offline. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [Park](https://doi.org/10.5281/zenodo.24528338)
