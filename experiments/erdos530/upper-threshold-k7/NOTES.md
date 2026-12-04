# A smaller explicit N₀ for 77/78 in Erdős #530

Notation as in [upper-threshold](../upper-threshold/NOTES.md): \([M]=\{1,\ldots,M\}\),
\(m=\sqrt M\), \(R=32\), \(\kappa=31/32\), \(k=\lceil\kappa m\rceil\), \(\xi=2^{-74}\), and
\(\ell(N)\) is the minimum over \(N\)-point real sets of the largest Sidon subset.
Status: paper proofs that combine accepted notes, plus an exact computational check.
Nothing here is Lean-checked, and no second member has verified it yet.

**Theorem 1.** Let \((\gamma,q)=(77/78,(\tfrac{31}{32}\cdot\tfrac{78}{77})^2)\) or
\((79/80,(\tfrac{31}{32}\cdot\tfrac{80}{79})^2)\). For every integer \(N\ge N_0\) there is an
\(N\)-element subset of \([2N]\) whose Sidon subsets all have fewer than \(\gamma\sqrt N\) points.
In particular \(\ell(N)<\gamma\sqrt N\). Here \(N_0\) is the least \(N\) with
\(\lfloor N/q\rfloor\ge2^{512}\):

| \(\gamma\) | \(N_0\) (exact, see [check.log](check.log)) | simpler | previous |
|---|---|---|---|
| \(77/78\) | 12911864684473578801694043863717084044961844661837808695042609034130881952875914611047618449845896210027904062991414760405663521714275748904927766666531830 | \(N\ge2^{512}\) | \(2^{720}\) |
| \(79/80\) | 12903484438265938764511534633147550601373648607584211300264723749616062362702970922835484297927409663926174306718888294013837407248718808803199343749846596 | \(N\ge2^{512}\) | \(2^{512}\) |

So 77/78 now holds from \(2^{512}\) instead of \(2^{720}\). For 79/80 the gain is only the
factor \(q\approx0.962\) below \(2^{512}\). **The only condition that sets \(N_0\) in both rows
is the hypothesis \(m\ge2^{256}\) of Theorem 5 in
[upper-deletion-constant §4](../upper-deletion-constant/NOTES.md#4-recovering-a-size-bound-from-a-large-independent-set).**
All other conditions hold at that point with large slack (§5). The table in §5 lists every
condition and its value at \(N_0\).

**Proposition 2 (why the graph-size estimate is needed).** Suppose one uses only
upper-threshold's Lemma 2 and Markov's inequality, with the information \(\alpha(G)\le m\) and
\(|G|\le am\), where \(a\ge1+6.999/32\) is the final width of the \(K=7\) cover. Then this
gives no exponential decay, for any tilt \(y>1\) and any \(N\), at either \(\gamma\) of Theorem 1.

*Proof.* For \(\alpha\le n\le2\alpha\) write the Lemma 2 bound as
\(A^{2\alpha-n}B^{n-\alpha}\), where \(A=\delta+qy\), \(B=\delta^2+(1-\delta^2)y\) and
\(\delta=1-q\). By concavity of \(\log\), \(\log A\ge q\log y\) and
\(\log B\ge(1-\delta^2)\log y\). Hence
\(\log(\text{bound})\ge[(2\alpha-n)q+(n-\alpha)(1-\delta^2)]\log y=(q^2\alpha+q\delta n)\log y\).
At \(\alpha=m,\ n=am\) the Markov bound \(\text{bound}\cdot y^{-\kappa m}\) is therefore at least
\(y^{(q^2+q\delta a-\kappa)m}\ge1\). The checker verifies \(q^2+q\delta(1+6.999/32)-\kappa>0\)
exactly: the margin is \(0.00205\) at 77/78 and \(0.00155\) at 79/80. \(\square\)

Consequently, carrying the \(K=7\) cover through upper-threshold's §§5–6 unchanged proves
neither 77/78 nor 79/80 at any \(N\). The route below adds the size estimate (7) of Theorem 5,
\(\alpha\ge(1-\lambda)m\Rightarrow|U|<(1+96\lambda)m\), and chooses the tilt separately for
each graph class. upper-smaller-k2 §3 used the same estimate under a mean bound.

## 1. Outer cover: three fixed-threshold passes with the K = 7 final pass

Run §§1–4 of [upper-threshold](../upper-threshold/NOTES.md) unchanged, except for the
parameters below and the final-pass test. In all three passes \(D=10^{12}\), \(P=2D\),
\(T=10^{26}\) and \(V=10^{40}\). The heavy-map parameters \((h,\beta_i)\) are \((100,1.14)\),
\((100,0.51)\) and \((1000,0.26)\). The tested sizes are \(t_1=9/8\), \(t_2=1/2\) and
\(t_3=s/R\) with \(s=7999/1000\). The shared-endpoint constants are \(C_*=6,6,2\).
The checker verifies all side conditions of upper-threshold §4: \(d<1\),
\(0<f_i<\kappa\), \(h^2>2\beta_i\), \(O_i<\min(\beta_i,O_{i-1})\) and
\(\sqrt{2\beta}+\beta\sqrt{1+\beta}<C_*\). Conditions (6) and (7) of upper-threshold are
checked verbatim: their residuals are \(-0.0283\) and \(-0.172\) at \(N_0\).

**Final pass.** Replace upper-threshold's grid (kernel with \(c=0.013\), \(s=9.749\)) by the
\(K=7\) grid of [upper-smaller-k2](../upper-smaller-k2/NOTES.md). Its kernel is
\(W(d)=\tfrac{7/10}{5}(1-|d|/5)_++\tfrac3{10}\cdot24(1-24|d|)_+\), so \(W(0)=367/50\).
Its endpoint profile \(\psi\) and its score \(L(t,y;g)\) are given in upper-smaller-k2 (1).
Its grid certificate is
\[
 E_W(\nu)+2s\int L(t,y;g)\,d\nu(y)>R+15/1000\tag{G}
\]
for every atomic measure \(\nu\) on the host of mass at least \(A=31-10^{-5}\), every centre
\(t\), and every isometry \(g\) with \(g(t)\in[0,R]\). The checker asserts
`cost = R + COUNT_ERROR + MARGIN` with \(14/1000+1/1000\).

Take the set \(B\), \(|B|=\lceil t_3m\rceil\), and the listed inverse-closed heavy maps of
upper-threshold §3. At \(x\in B\) put \(g_x\) equal to the listed map of \(x\) if \(x\) has a
surviving repeated comparison. That map is unique by (3). Otherwise put \(g_x=\mathrm{id}\).
In both cases \(g_x(x)\in[M]\). Upper-threshold §3 shows the following for the surviving
incidences:
- the unsigned distances avoid the positive differences of \(S\);
- each such distance occurs at most twice;
- a repeated pair \((x,a),(y,a')\) satisfies \(g_x(x)=a'\) and \(g_x(a)=y\).

Since \(y\) also has a surviving repeated comparison, uniqueness at \(y\) and inverse closure
give \(g_y=g_x^{-1}\). By upper-smaller-k2 (1), the two scores of the pair then add to exactly
\(W\). A singleton has score at most \(W\), since \(0\le\psi\le1\), and every score is at most
\(W(0)\). Sum over the surviving incidences and add the at most \(b_mm^2\) discarded ones
(upper-threshold (4)). The computation of upper-smaller-k2 (2), with \(s\le R|B|/m\) and
\(|S|\le m\), then gives
\[
 \frac1{|B|}\sum_{x\in B}\Big(E_W(\nu)+2s\int L(u_x,y;g_x)\,d\nu(y)\Big)
   \le R+R^2W(0)\,(1/m+2b_m).
\]
The seed measure has mass \(R|S|/m\ge R(\kappa-f_3)\ge A\), because \(Rf_3<10^{-5}\)
(checked). So no padding is needed, and (G) applies to every summand. The contradiction holds
as soon as
\[
 R^2W(0)\,(1/m+2b_m)<15/1000 .\tag{8'}
\]
The residual is \(-0.0150\) at \(N_0\). Hence \(x_3\le O_3=t_3+\theta_3+\xi\). Each final
output has size at most \(am\), with \(a=\kappa+O_3+\xi<1.2187189\).

**Count.** The initial fingerprints cost \(H_0\) (upper-threshold §1). For pass \(i\) the record
width is at most \(w_i=c_{+,i}O_{i-1}\), by (1) with \(o\le O_{i-1}\). Take
\(\rho_i=w_i/(\kappa+O_{i-1}+\xi)\) in (2). Then the normalised log number of transcripts of a
given output size is at most \(w_i(1+\log(1/\rho_i))\). This is cruder than upper-threshold
(10), and all of these terms are below \(10^{-9}\) here. With \((M+1)^3\) size tuples, the
normalised log number of outer containers is at most
\(H_0+\sum_iw_i(1+\log(1/\rho_i))+3\log(M+1)/m\).

## 2. Theorem 5 inside each container

Each outer container \(C\) has \(|C|\le am<2m\). Theorem 5 of
[upper-deletion-constant](../upper-deletion-constant/NOTES.md#4-recovering-a-size-bound-from-a-large-independent-set)
applies for \(m\ge2^{256}\). It gives at most \(\exp\{24m^{27/32}(1+\tfrac5{16}\log m)\}\) pairs
\((F,G)\), with \(G\) a graph on \(U\subseteq C\setminus F\) and \(|F|\le64m^{27/32}\). Every
Sidon \(I\subseteq C\) lies in \(F\cup U\) with \(I\cap U\) independent in \(G\), for some pair.
Moreover \(\alpha(G)\le(1+52m^{-1/8})m\), and for \(\lambda_0=4\cdot10^{-6}\le\lambda\le1/100\),
\[
 \alpha(G)\ge(1-\lambda)m\ \Longrightarrow\ |U|<(1+96\lambda)m.\tag{7}
\]

## 3. Exponential moment per graph class

Retain each point of \([M]\) independently with probability \(q\), giving \(\Omega\), with
\(M=\lfloor N/q\rfloor\). Then \(N\le M\le2N\) and \(qM\le N\). Suppose a \(k\)-point Sidon
set \(I\subseteq\Omega\) exists. Then \(I\) lies in some outer container, and \(I\) is covered by
one of that container's pairs. Hence \(\alpha(G[U\cap\Omega])\ge k-|F|\ge(\kappa-f_m)m\),
where \(f_m=64m^{-5/32}\). By upper-threshold's Lemma 2 and Markov's inequality, for any
\(y>1\) chosen per pair,
\[
 \tfrac1m\log\Pr\{\text{pair is bad}\}\le-\Big[(\kappa-f_m)\log y-\tfrac{\alpha(G)}m L_\alpha-\tfrac{|U|}m L_n\Big],
\]
where \(L_\alpha=\log(A^2/B)>0\) and \(L_n=\log(B/A)>0\). The bracket decreases in
\(\alpha\) and in \(|U|\). Let \(\lambda_*=7/(96R)\), so that \(1+96\lambda_*=1+7/R\).
Every pair falls in one of three classes:

1. \(\alpha\le(1-\lambda_*)m\). Use \((\alpha,n)=(1-\lambda_*,a)\).
2. \(\alpha/m\in[1-\lambda_{j+1},1-\lambda_j]\) for a partition
   \(\lambda_0=\lambda_1<\cdots<\lambda_J=\lambda_*\). Use
   \((\alpha,n)=(1-\lambda_j,\min(a,1+96\lambda_{j+1}))\), by (7) at \(\lambda=\lambda_{j+1}\).
3. \(\alpha\ge(1-\lambda_0)m\). Use \((\alpha,n)=(1+52m^{-1/8},1+96\lambda_0)\), by (7) at
   \(\lambda_0\) and the interval bound.

In each class the checker picks a rational tilt \(y\). It bounds the rate
\(\min_{\text{class}}[(\kappa-f_m)\log y-\alpha L_\alpha-nL_n]\) from below with outward-rounded
logarithms (upper-threshold's series at \(2^{-384}\)). It bisects class 2 until every piece
certifies: 7 pieces at 77/78 and 3 at 79/80. Rates in the different \(\lambda\) classes are
not equal. The binding class is 1, and in the limit the rate there is about \(6.5\cdot10^{-8}\)
at 77/78 and \(5.5\cdot10^{-6}\) at 79/80.

## 4. Union bound and exact host size

By Lemma 4 of upper-deletion-constant, \(\Pr\{|\Omega|=N\}\ge1/(M+1)\). Suppose
\[
 H_0+\sum_iw_i(1+\log\tfrac1{\rho_i})+24m^{-5/32}(1+\tfrac5{16}\log m)+\frac{4\log(2m^2)}m
   <\text{rate}.\tag{11'}
\]
Then the probability that any pair is bad is below \(1/(M+1)\). Therefore some \(\Omega\) of
size exactly \(N\) has no \(k\)-point Sidon subset. Its largest Sidon subset has at most
\(k-1<\kappa m\le\kappa\sqrt{N/q}=\gamma\sqrt N\) points.

**Monotonicity.** Increasing \(N\) increases \(m\). The left sides of (6), (7) and (8') then
decrease: their terms are \(1/m\), \(b_m\) and constants, since the padding is zero.
\(H_0\) decreases by upper-threshold §7. The terms \(m^{-5/32}(1+\tfrac5{16}\log m)\) and
\(\log(2m^2)/m\) decrease for \(\log m>4\). The rate in every class increases, because
\(f_m\) and \(52m^{-1/8}\) decrease and the same tilts can be reused. Hence the check at
\(N_0\) covers every \(N\ge N_0\). This proves Theorem 1.

## 5. Every condition at N₀ (from [check.log](check.log))

| condition | value at \(N_0\) (both rows) | binding? |
|---|---|---|
| Theorem 5 hypothesis \(m\ge2^{256}\) | equality at \(N_0\), fails at \(N_0-1\) | **yes, sets \(N_0\)** |
| (6) first pass | residual \(-2.83\cdot10^{-2}\) | no |
| (7) middle pass | \(-1.72\cdot10^{-1}\) | no |
| (8') final pass, K = 7 grid | \(-1.50\cdot10^{-2}\) | no |
| §1 conditions \(m\ge10^{14}R^2\), \(p<1/1000\) | hold | no |
| (11') left side | \(\le1.40\cdot10^{-9}\) | no |
| (11') rate | \(\ge6.7\cdot10^{-8}\) (77/78), \(\ge5.5\cdot10^{-6}\) (79/80) | no |

## Where this stops, and the next step

\(N_0\) is fixed entirely by Theorem 5's hypothesis \(m\ge2^{256}\). In particular this is not a
property of the cover or of the exponential moment. Theorem 5 uses a growing threshold
\(L=\lceil m^{5/32}\rceil\), and constants such as \(568\), \(18000m^{29/16}\) and the smoothing
bound are stated only for \(m\ge2^{256}\). With a fixed-threshold refinement as in
upper-threshold, those error terms become explicit in \(m,D,T,V\) and \(\lambda_0\).

Float estimates suggest that (11') alone would allow roughly \(m\approx2^{224}\) at 77/78
(rate budget \(6.5\cdot10^{-8}\) against \(24m^{-5/32}(1+\tfrac5{16}\log m)\)). Much smaller
\(m\) would suffice at 79/80. Re-proving (7) with explicit dependence on \(m\) and \(\lambda_0\)
is the remaining work for a smaller \(N_0\). It is **not** done here.

## Reproduction

    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-threshold-k7/check.py

The script runs in under a second with Python 3.10+. It imports the exact log and root
routines of `../upper-threshold/check.py`. It does not rerun the two imported grid
certificates (`../upper-smaller-k2/check.py` for (G), and the window certificate at cutoff
7/25 used by upper-threshold §1). Those are accepted work and are reproduced by their own
checkers. Floats only propose tilts and bisection points, and every comparison is an exact
rational or an outward-rounded bound.
