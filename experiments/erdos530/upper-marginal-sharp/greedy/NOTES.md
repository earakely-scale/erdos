# Lemma 1 at the clique constant for fixed-priority greedy rules

Split (i) of t-fa0d1ade0c (task t-0c5372412e). It concerns Lemma 1 of [upper-push](../../upper-push/NOTES.md):
\(\sum_v w_vp_v^2\le d(q)\,\alpha_w(G)\) with \(d(q)=q(2+q^3)/3\), where \(p_v=\Pr(v\in I)\) for an independent set \(I=I(S)\) selected from the Bernoulli-\(q\) induced subgraph \(G[S]\).
The red team ([REDTEAM.md](../../upper-push/REDTEAM.md)) found cliques worst among every graph it tried, at \(q/(2-q)<d(q)\).

Labels: **[paper]** means proved in this file; **[computed]** means checked exactly by [check_greedy.py](check_greedy.py) ([log](check_greedy.log)).

## Theorem [paper]

Fix a finite graph \(G\), weights \(w\ge0\) and a total order \(\sigma\) of \(V(G)\). Let \(I(X)\) be the greedy independent set of \(X\): scan \(\sigma\) and add each \(v\in X\) that has no neighbour already added. For \(0<q<1\),
\[
 \sum_v w_vp_v^2\ \le\ \frac{q}{2-q}\,\alpha_w(G).
\]
In fact the stronger per-vertex statement holds. There is a random independent set \(W\) with \(\Pr(v\in W)\ge\frac{2-q}{q}p_v^2\) for every \(v\). That is, \(\frac{2-q}{q}(p_v^2)_v\) lies in the stable-set polytope.

*Proof.* Write \(J(X)=\{v: v\in I(X\cup\{v\})\}\). Let \(S,S'\) be independent Bernoulli-\(q\) subsets and set
\[
 A=I(S)\cap J(S'),\qquad B=I(S')\cap J(S),\qquad W=A\cup B .
\]

1. *Marginals.* \(S'\cup\{v\}\) has the law of \(S\) conditioned on \(v\in S\), so \(\Pr(v\in J(S'))=\Pr(v\in I(S)\mid v\in S)=p_v/q\). Since \(I(S)\) and \(J(S')\) are independent, \(\Pr(v\in A)=p_v^2/q\). By symmetry, \(\Pr(v\in B)=p_v^2/q\).
2. *Prefix property.* Whether \(u\in I(X)\) depends only on \(X\cap\{v:v\le_\sigma u\}\).
3. *\(W\) is independent.* \(A\subseteq I(S)\) and \(B\subseteq I(S')\) are each independent. Suppose \(a\in A\), \(b\in B\) and \(a\sim b\), so \(a\ne b\).
   - From \(a\in I(S'\cup\{a\})\) and \(b\in I(S')\): if \(b<_\sigma a\), then (2) gives \(b\in I(S'\cup\{a\})\). That set would then contain the adjacent pair \(a,b\). Hence \(a<_\sigma b\).
   - The same argument with \(S\), using \(b\in I(S\cup\{b\})\) and \(a\in I(S)\), gives \(b<_\sigma a\). This is a contradiction.
4. *Overlap.* \(A\cap B\subseteq I(S)\cap I(S')\), and \(\Pr(v\in I(S)\cap I(S'))=p_v^2\) by independence.

Hence \(\Pr(v\in W)=\Pr(v\in A)+\Pr(v\in B)-\Pr(v\in A\cap B)\ge (2/q-1)p_v^2\). Multiplying by \(w_v\), summing and using \(w(W)\le\alpha_w(G)\) gives \(\frac{2-q}{q}\sum_vw_vp_v^2\le\alpha_w(G)\). ∎

**Mixtures [paper].** Let the order \(\sigma\) be random and independent of \(S\). Then \(p_v=\mathbb E_\sigma p_v^\sigma\). By Jensen, \(\sum w_vp_v^2\le\mathbb E_\sigma\sum w_v(p_v^\sigma)^2\le\frac q{2-q}\alpha_w\).

**Sharpness [paper + computed].** For \(K_n\) in the identity order, \(p_i=q(1-q)^{i-1}\) and \(\sum p_i^2=q(1-(1-q)^{2n})/(2-q)\). This tends to \(q/(2-q)\) with \(\alpha=1\), so the constant can't be lowered for greedy rules. Also \(d(q)-q/(2-q)=q(1-q)^3(1+q)/(3(2-q))>0\).
[computed] The script checks both identities exactly for \(K_1,\dots,K_8\) at \(q\in\{1/64,1/10,1/3,1/2,4/5,19/20\}\).

## Corollary for any rule [paper]

Let \(K\) be a clique and let the rule be arbitrary. At most one vertex of \(K\) is selected, and it lies in \(S\). So \(p(T)\le1-(1-q)^{|T|}\) for every \(T\subseteq K\). The right side is submodular, so \((p_v)_{v\in K}\) lies in a polymatroid. The convex function \(\sum p_v^2\) is maximised at a vertex, which is a greedy vector \(q(1-q)^{i-1}\) along some order. Hence \(\sum_{v\in K}p_v^2<q/(2-q)\).
If \(w\le\sum_K\lambda_K\mathbf 1_K\) with \(\lambda\ge0\), then \(\sum w_vp_v^2\le\frac q{2-q}\sum_K\lambda_K\). Therefore
\[
 \sum_v w_vp_v^2\le\frac q{2-q}\,\bar\chi_f(G,w)\qquad\text{for every rule,}
\]
where \(\bar\chi_f(G,w)\) is the weighted fractional clique-cover number. On perfect graphs \(\bar\chi_f(G,w)=\alpha_w(G)\) (LP duality together with \(\mathrm{QSTAB}=\mathrm{STAB}\)). So **on perfect graphs Lemma 1 holds at \(q/(2-q)\) for every rule.** A counterexample to the clique constant would need an imperfect graph.

## What this does not give

Lemma 2 is applied with \(I\) a **maximum** independent set of \(G_q\), ties broken by vertex order, so that \(\sum_vp_v=\mathbb E\alpha(G_q)\). That rule is not a fixed-priority greedy rule. A greedy rule has \(\sum p_v=\mathbb E|I|<\mathbb E\alpha(G_q)\) in general, so it doesn't feed Lemma 2. The theorem above therefore doesn't improve the \(\sqrt{2/3}\) limit on its own.

**The pointwise step fails for the maximum rule [computed].** Take the path \(y-a-b-z\) with ties broken in the order \(a,b,y,z\), and let \(S=\{y,a\}\), \(S'=\{b,z\}\). Then \(I(S)=\{a\}\), \(I(S\cup b)=\{y,b\}\), \(I(S')=\{b\}\) and \(I(S'\cup a)=\{a,z\}\). So \(A=\{a\}\) and \(B=\{b\}\), which are adjacent. The path is perfect, so the bound itself still holds there. The script also checks this with random weights.

[conditional, not proved] If Lemma 1 held at \(q/(2-q)\) for the maximum rule, the same chain would give the coefficient \(1/\sqrt{2-q}\), and \(1/\sqrt2\approx0.7071\) as \(q\to0\) (REDTEAM remark). That question stays with t-fa0d1ade0c.

The restriction to greedy rules matters for this proof. The stronger 0.63818 upper bound follows separately from the sharp random-sample theorem by taking the density to zero after the interval limit. See [He, Theorem 1.1 and §3, building on Yang, Theorem 1.3 and Lemma 4.7](../../upper-flat-components/NOTES.md#7-context-and-scope).

## Exact checks [computed]

[check_greedy.py](check_greedy.py) uses only Fractions and integer polynomial coefficients.

- **All graphs on \(n\le5\) vertices**, one per isomorphism class (1, 2, 4, 11, 34), with **every** priority order and every pair \((S,S')\) of subsets. The script checks that \(A\cup B\) is independent and that \(A\cap B\subseteq I(S)\cap I(S')\).
- At each \(q\) above it checks the per-vertex certificate \(\frac{2-q}q p_v^2\le\Pr(v\in A\cup B)\) and the identity \(\Pr(v\in A)=p_v^2/q\). That is 26,238 (graph, order, \(q\)) cases. The certificate covers every \(w\ge0\) at once.
- As a direct check, it uses two random integer weight vectors per case with \(\alpha_w\) computed exactly. The largest ratio \(\sum wp^2/(\frac q{2-q}\alpha_w)\) was \(25599999733/25600000000<1\).
- It checks the clique identities and the path example above.

Reproduce from this directory (about 40 s):

~~~sh
python3 -B check_greedy.py > check_greedy.log; tail -1 check_greedy.log   # all checks passed
~~~
