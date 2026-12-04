# One-step Sidon containers at positive relative deficit

**Theorem.** Write $m=\sqrt M$, $[M]=\{1,\ldots,M\}$, and
$C_1(T)=\{x\in[M]:T\cup\{x\}\text{ is Sidon}\}$.
Here Sidon means uniqueness of unordered sums, including repeated summands.
If $0<\tau\le1/100$ and $m\ge 10^{14}\tau^{-2}$, every Sidon
$S'\subseteq[M]$ of size at least $(1-\tau)m$ has a fingerprint
$T\subseteq S'$ such that
$$
 S'\subseteq C_1(T),\qquad |C_1(T)|\le (1+96\tau)m .
$$
The family of these containers has size at most
$\exp(O(\tau^{-1/3}M^{1/3}(\log M)^{4/3}))$, with an absolute
implied constant. The same conclusion holds for **every** $0<\tau\le1/50$
with $K=100$, and for **every** $0<\tau\le2/25$ with $K=4992$.

The following parameters give the dependence on $\tau_{\max}$. At each
displayed $\tau=1/R$, use $K=2s$. The $R=100,80$ rows also hold for
every smaller positive deficit.

| Inverse deficit $R$, in decreasing order | $s$ |
|---:|---:|
| 100 | 48 |
| 80 | 50 |
| every integer from 79 down to 50 | 49 |
| 45 | 51 |
| 40 | 55 |
| 32 | 62 |
| 25 | 70 |
| 20 | 105 |
| 18 | 145 |
| 16 | 250 |
| 15 | 280 |
| 14 | 600 |
| 13 | 720 |
| $25/2$ | 2400 |

For intermediate $\tau$ use the next larger table deficit $1/R_i$.
A set meeting the threshold at $\tau$ also meets it at $1/R_i$.
This gives size at most $(1+2s_i/R_i)m$ throughout
$(1/R_{i-1},1/R_i]$. In particular a uniform $K(\tau_{\max})$
is 96 through $1/100$, and otherwise is the maximum of 100 and the
numbers $2s_i R_{i-1}/R_i$ for subsequent intervals beyond $1/80$
that meet $(0,\tau_{\max}]$. On the consecutive integer rows the latter
numbers are $98(R_i+1)/R_i\le99.96$. Through $1/25$ this gives
$K\le179.2$, and the final interval gives $4800\cdot13/(25/2)=4992$.
The host-size and fingerprint bounds continue to hold at $\tau$.
Section 6 gives a lower bound on the necessary coefficient and an obstruction for larger deficits.

Phal and Gemini proved a subexponential covering by one-step extensions
using sliding windows and triples $a+b-c=x$. The verified swarm
estimate reaches $\tau=1/1001$ with $K=3600$. Its boundary term
and the multi-window integer multiplicity test from the later note
are derived below in the form needed here. The change is to count
**signed** displacements with a distinct kernel on each side of $x$.
An ordered pair of exceptional points spends at most one collision
across both signs together. The reverse direction contributes little
near the endpoint, precisely where the forward kernel has a large
positive inner product with the missing-difference boundary profile.
Keeping this inner product makes the estimate uniform in $x$, including
the endpoints and points next to a gap in the Sidon set.
[Phal and Gemini, Lemmas 3.2 and 4.4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) ·
[Verified stability estimate](../upper-stability/VERIFY.md) ·
[Earlier weighted test, §§1–4](../upper-best/NOTE.md)

The proof is on paper with exact rational certificates. From the repository
root run

    python3 experiments/erdos530/upper-large-deficit/check.py

## 1. A signed count for each half of the interval

Fix a seed $S$ of exact size $k=\lceil(1-\tau)m\rceil$. Write
$\kappa=k/m$, so $1-\tau\le\kappa\le1$. Let $D$ be the positive
differences of $S$. Every nonzero signed difference has a unique ordered
representation because $a-b=c-d$ implies $a+d=c+b$. For $x\notin S$
let $R_S(x)$ count ordered triples $a+b-c=x$ in $S^3$. Call
$x\in[M]\setminus S$ exceptional if $R_S(x)<r\tau m$, where
$r=10^{-4}$.

Place each integer $a$ at $y_a=(a-\tfrac12)/M\in[0,1]$. Reflection
$a\mapsto M+1-a$ acts by $y\mapsto1-y$ and preserves all triple
counts after reflecting $S$. We bound the exceptional points with
$y_x\le1/2$ and apply the same bound to the reflected seed. This also
accounts for the central point when $M$ is odd.

For a row take the positive lengths $\lambda_i$, coefficients $c_i$,
reverse weights $\beta_i$, and ramp factors $a_i$ from the checker.
Put $H=\max_i\lambda_i$. All rows have $\tau H\le1$. With
$t_+=\max(t,0)$, define the nonincreasing functions
$$
 w_+(u)=\sum_i c_i(1-u/\lambda_i)_+,\quad
 w_-(u)=\sum_i c_i\beta_i(1-u/\lambda_i)_+,\quad
 g_\pm(u)=\min_{j\in\mathbb Z_{\ge1}}\{j-1+w_\pm(u)/j\}.
$$
They vanish for $u\ge H$. Write $g_*=\max(g_+(0),g_-(0))$.
For a point $x$ let $F_x$ be the sum over $a\in S$ of
$g_{\operatorname{sign}(a-x)}(|a-x|/(\tau M))$.
For a set $B$ of exceptional points of the left half write $b=|B|$,
$f(d)=|\{x\in B:x+d\in S\}|$ for nonzero **signed** integers $d$,
and put
$$
 Q=\sum_{d\ge1,\ d\notin D}(w_++w_-)(d/(\tau M)).
$$
Then
$$
 \sum_{x\in B}(F_x-g_*r\tau m)\ \le\ b(b-1)+Q .                 \tag{1}
$$
Indeed, for $|d|\in D$ write $d=u-v$ with $u,v\in S$.
The point $a=x+d$ gives the triple $(a,v,u)$ at $x$.
Distinct signed displacements at $x$ give distinct triples. For each
remaining signed $d$, $g_\pm f(d)\le f(d)(f(d)-1)+w_\pm$ by setting
$j=f(d)$ if $f(d)>0$. For any ordered $x\ne x'$ the equation
$(x+d)-(x'+d)=x-x'$ determines the two points of $S$ and hence
at most one signed $d$. This proves (1).

## 2. The weighted missing differences

Represent the seed by $\mu=m^{-1}\sum_{a\in S}\delta_{y_a}$, a measure
of mass $\kappa$ on $[0,1]$. For $0<h\le1$ define
$u_h(t)=\mu([t,t+h])/h$. Each pair of points at distance $d/M$
belongs to windows with a set of starts of length $(h-d/M)_+$.
Counting the diagonal and the two orders gives
$$
 \int_{\mathbb R}u_h(t)^2\,dt
  =\frac{k}{Mh}+\frac{2}{Mh}\sum_{d\in D}(1-d/(Mh))_+ .
$$
The right-endpoint sum of the decreasing tent on the full positive grid
is at most its integral, $Mh/2$. It follows that
$$
 M^{-1}\!\sum_{d\ge1,\ d\notin D}(1-d/(Mh))_+
 \le \frac{k}{2M}+\frac h2\left(1-\int u_h^2\right).             \tag{2}
$$
This continuous-window form of the Phal–Gemini count permits every real
width $h$, without rounding it to a lattice multiple.

On $[-h,1]$ let $l(t)=|[t,t+h]\cap[0,1]|/h$ and
$b(t)=1-a(1-l(t))$. The two ramps of $l$ contribute
$\int(1-l)=h$ and $\int(1-l)^2=2h/3$. Thus
$\int b^2=1+h(1-2a+2a^2/3)$. For $W_h(y)=(h-y)_+^2/(2h)$,
integration over the starts that contain $y$ gives
$$
 h\int(1-l)u_h=\int [W_h(y)+W_h(1-y)]\,d\mu(y).
$$
For example the left ramp contributes $\int_y^h(1-v/h)\,dv$
when $y<h$. Expand $\int(u_h-\kappa b)^2\ge0$ on $[-h,1]$
and substitute into (2). The resulting bound is
$$
 \frac{k}{2M}+\frac h2(1-\kappa^2)
 +\frac{h^2\kappa^2}{2}(1-2a+2a^2/3)
 +a\kappa\int[W_h(y)+W_h(1-y)]\,d\mu(y).
$$

Set $d_i=c_i(1+\beta_i)$, $C_0=\sum_i d_i$,
$C_1=\sum_i d_i\lambda_i$, and
$$
 p(u)=\sum_i\frac{d_i a_i}{2\lambda_i}(\lambda_i-u)_+^2,\quad
 P(y)=p(y/\tau)+p((1-y)/\tau),\quad
 C_2=\sum_i d_i\lambda_i^2\bigl(1/6+(1-a_i)^2/3\bigr).
$$
With $h_i=\tau\lambda_i$, sum the preceding bounds with weights $d_i$.
Since $\int_0^1P(y)\,dy/\tau=2\int_0^H p=\sum_i d_i a_i\lambda_i^2/3$,
this gives the convenient centered form
$$
 \frac{Q}{M\tau^2}\le
 \frac{\kappa C_0}{2m\tau^2}
 +\frac{1-\kappa^2}{2\tau}C_1+\kappa^2 C_2
 +\frac{\kappa}{\tau}\int P(y)\,(d\mu(y)-\kappa\,dy).          \tag{3}
$$
In particular the geometric $1/6$ term is retained. Widths as large
as $M$ lattice spacings are allowed, including overlap of the two
boundary profiles. The boundary integrals account for the actual positions of the seed points.

## 3. Comparing the local count with the same boundary profile

For $y>y_x$ put $Z_x(y)=g_+((y-y_x)/\tau)$, and for $y<y_x$
put $Z_x(y)=g_-((y_x-y)/\tau)$. Set $Z_x(y_x)=0$.
For exceptional $x$, $F_x=m\int Z_x\,d\mu$. Define
$\Phi_x=Z_x-\kappa P/s$, where $s$ is the row's half-size
coefficient, and write $b_0=s\tau m$. Subtracting (3) yields
$$
 \frac{F_x-Q/b_0}{\tau m}\ \ge\
 \kappa\frac{\int_0^1 Z_x}{\tau}
 -\frac{(1-\kappa^2)C_1/(2\tau)+\kappa^2 C_2}{s}
 -\frac{\kappa C_0}{2ms\tau^2}
 +\frac1\tau\int\Phi_x(d\mu-\kappa\,dy).                       \tag{4}
$$
The negative term in the square of $Z_x-\kappa P/s$ will lower the
variance bound near either endpoint.

Take $\epsilon=10^{-5}$, $D_0=10^{14}$, $\sigma=10^{-3}$
and $l=\epsilon^2\tau$. Replace every atom at $y$ by the law of
$(y+v)/(1+l)$, with $v$ uniform on $[0,l]$, preserving its mass.
The resulting density $f$ is supported in $[0,1]$, and every new
location is within $l$ of its source. Before the rescaling it is a
translate of $u_l$. By the window identity and the full tent bound,
$$
 \|f\|_2^2\le(1+l)(1+k/(Ml))\le1+\sigma\tau,\qquad
 \|f-\kappa\|_2^2\le (2-\tau+\sigma)\tau .
$$
Indeed $1/(ml)\le\tau/(D_0\epsilon^2)$ by the host hypothesis.
Multiplying the two factors costs at most
$(\epsilon^2+1/(D_0\epsilon^2)+1/D_0)\tau<\sigma\tau$.

To compare the two integrals of $\Phi_x$, set $V_*=4g_*+2p(0)/s$.
There is a positive measure of mass at most $V_*$ whose mass on
the closed interval joining $y,y'$ bounds
$|\Phi_x(y)-\Phi_x(y')|$. Indeed the two monotone pieces of $Z_x$
have total variation at most $2g_*$. Put an additional mass
$g_+(0)+g_-(0)\le2g_*$ at $y_x$ to cover the jump and its
assigned value zero. Each boundary component of $P$ is monotone
of variation at most $p(0)$. The absolute slopes on the continuous
pieces, together with the stated atom, give the required measure.

For each $z$ in an interval of movement, the new location belongs
to $[z-l,z+l]$. The $f$-mass there is at most
$2l+\sqrt{2l}\|f-\kappa\|_2\le(2\epsilon^2+3\epsilon)\tau$,
since $2(2+\sigma)<9$. Integrating first over the moving mass,
then over the variation measure, bounds the loss in replacing
$\mu$ by $f\,dy$ in (4), including its $1/m$ term, by
$$
 E_0=V_*(2\epsilon^2+3\epsilon)+C_0/(2sD_0).
$$
This use of bounded variation keeps the host condition proportional
to $\tau^{-2}$.

Write $\bar\Phi_x=\int_0^1\Phi_x$. Since $f-\kappa$ has mean zero,
Cauchy–Schwarz bounds the remaining error from below by
$$
 -\sqrt{(2-\tau+\sigma)V_x},\qquad
 V_x=\frac1\tau\int_0^1(\Phi_x-\bar\Phi_x)^2\,dy.               \tag{5}
$$
The covariance with $P$ and the squared mean in this variance are both retained for fixed-deficit rows.

## 4. The rational certificate

Here is the numerical lemma used in (4). Let $n=1/\tau$,
$t=y_x/\tau\in[0,n/2]$, and $p_n(u)=p(u)+p(n-u)$ on $[0,n]$.
Let $z_t(u)$ equal $g_+(u-t)$ to the right of $t$ and
$g_-(t-u)$ to its left. In these coordinates put
$$
 I=\int_0^n z_t,\quad I_2=\int_0^n z_t^2,\quad
 J=\int_0^n z_t p_n,\quad P_1=2\int_0^H p,\quad P_2=\int_0^n p_n^2 .
$$
Changing variables in (5) gives exactly
$$
 V_x=I_2+\kappa^2P_2/s^2-2\kappa J/s
            -\tau(I-\kappa P_1/s)^2 .                              \tag{6}
$$
For each row of the checker and its indicated range the following
quantity is positive and its square exceeds $(2-\tau+\sigma)V_x$:
$$
 \kappa I-\frac{(1-\kappa^2)C_1/(2\tau)+\kappa^2 C_2}{s}
 -s-rg_*-E_0 .                                                    \tag{7}
$$

We give the certificate details so the finite calculation can be reproduced
without a numerical optimizer. For a row with inverse deficit $R$, put
$\kappa_-=1-1/R$. The two uniform rows use $n\ge R$,
$\kappa_+=1$, $(1-\kappa^2)/(2\tau)\le1$ and $2-\tau\le2$.
All fixed rows use $n=R$, $\kappa_+=1-1/R+1/D_0$,
$(1-\kappa^2)/(2\tau)\le1-1/(2R)$. The ceiling and size hypothesis
give $\kappa_-\le\kappa\le\kappa_+$ in both cases. The uniform rows
have $H\le R/2$, so the entire forward kernel is available.

Take mesh $\Delta=1/d$ from the row ($d=64$ except as specified
in the checker), and scale $A=2^{20}$. At every mesh point up to $H$
store the floor of $A$ times each of $g_+,g_-,p$. All entries
are rational before taking floors. For a tent value $w$ the active
integer $j$ satisfies $j(j-1)\le w\le j(j+1)$, by comparing
the lines for consecutive integers. The checker finds it with an
integer square root. Extend $p$ by zero beyond $H$.
For these decreasing functions, a right-endpoint floor divided by
$A$ gives a lower rectangle. A left-endpoint floor plus one divided
by $A$ gives an upper rectangle, also after squaring.

For the cell $t\in[i\Delta,(i+1)\Delta]$ the negative integration
length is between $\min(H,i\Delta)$ and
$\min(H,(i+1)\Delta)$. The positive length for a fixed row lies
between $\min(H,R-(i+1)\Delta)$ and $\min(H,R-i\Delta)$.
Sum the appropriate rectangles to get $I_{\rm lo},I_{\rm hi}$
and an upper bound for $I_2$. For the uniform rows the positive
length is $H$. Once $t\ge H$, both lengths are $H$.

For $P_2$ use
$$
 P_2\le 2\int_0^H\bigl[p(v)^2+p(v)p(R-v)\bigr]\,dv .
$$
This also treats overlapping ramps when $2H>R$. For the product on
$v\in[j\Delta,(j+1)\Delta]$, use the upper entries at $j\Delta$
and $R-(j+1)\Delta$.

For $J$, each positive-distance mesh interval that fits the entire
cell contributes at least its length times the three factors arranged as
$$
 g_+((j+1)\Delta)\,
 \big[p((i+j+2)\Delta)+p(R-(i+j)\Delta)\big].
$$
Here the witness coordinate is $t+v$. On the negative side it is
$t-v$, and the lower product uses
$$
 g_-((j+1)\Delta)\,
 \big[p((i+1-j)\Delta)+p(R-(i-j-1)\Delta)\big].
$$
Take floors for these lower factors. The uniform rows omit the
right-hand boundary contribution to $J$, and use $J\ge0$ for
the full-kernel case $t\ge H$. These choices cover every position
of $x$ and every $n\ge R$ in those rows.

In (6) use $\kappa_+^2$ in the positive term and $\kappa_-$ in
the cross term. For fixed rows, bound the final square from below
by the squared distance from zero to
$[I_{\rm lo}-\kappa_+P_1/s,\ I_{\rm hi}-\kappa_-P_1/s]$.
Uniform rows bound this square by zero from below. This gives an upper
bound $V_{\rm hi}$. In (7) use $\kappa_- I_{\rm lo}$ for its
first term and the upper cost just specified, giving a lower bound $A_0$.
The program checks $A_0>0$ and $A_0^2>(2-\tau+\sigma)V_{\rm hi}$
with the upper variance factor for the row. The inequalities therefore
hold throughout each cell, including its endpoints. For example, the
uniform $R=100,s=48$ row has lower squared margin $66.253$, and
the $R=25/2,s=2400$ row has lower squared margin $8702.905$.
The checker prints the smallest certified squared margin and the cell
giving that bound for every row. Its integer rectangles and rational
comparisons constitute the finite part of the proof. [Exact checker](check.py)

## 5. From the certificate to canonical containers

Combining (4), (5) and (7) gives
$F_x-g_*r\tau m-Q/b_0>b_0$ for every exceptional $x$ of the left
half. If that half contained $e\ge b_0$ exceptional points, sample a
set $B$ of them by retaining each independently with probability
$b_0/e$. Then $\mathbb E b=b_0$ and
$\mathbb E[b(b-1)]=e(e-1)(b_0/e)^2\le b_0^2$.
The expected left-hand side of (1) would exceed $b_0^2+Q$.
This contradiction proves $e<b_0$, even when $b_0$ is nonintegral.
Reflect the seed for the right half. The full exceptional set $E$ has
$$
                         |E|<2s\tau m .                             \tag{8}
$$

For completeness, take $x\notin S\cup E$. Each of its at least
$r\tau m$ ordered triples supplies a support of size two or three
in $S$ whose inclusion in $T$ excludes $x$ from $C_1(T)$.
A support represents at most 27 ordered triples. A fixed element in the
negative role fixes the unordered positive pair by its sum. In a
positive role it fixes the other two elements by their nonzero signed
difference. Thus the degree of the supports is at most two. Each
member of a maximal disjoint family meets at most six supports counting
itself, so there are at least $r\tau m/162$ disjoint supports.
This is the fingerprint argument of Phal and Gemini, Lemma 4.4.
[Original proof](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

Sample each seed point with probability
$q=\min(1,(324\log M/(r\tau m))^{1/3})$. For $q<1$, the
probability of missing all disjoint supports at $x$ is at most
$\exp(-q^3r\tau m/162)=M^{-2}$. A union bound costs at most
$1/M$, and Markov's inequality bounds the probability of
$|T|>2qm$ by $1/2$. For $q=1$ take $T=S$. We obtain
$T\subseteq S\subseteq C_1(T)\subseteq S\cup E$ and
$|C_1(T)|\le(1+2s\tau)m$ by $k\le m$.
Take all fingerprints with $|T|\le2qm$, retaining the containers
that satisfy this size bound. There are at most
$M^{\lfloor2qm\rfloor+1}$ fingerprints by summing the powers
of $M$. This gives the stated exponent. For a larger Sidon set $S'$,
choose any $k$-element seed inside it. Its fingerprint satisfies
$T\subseteq S'$, and then every point of $S'$ belongs to $C_1(T)$.

## 6. Lower bounds and the remaining range

**Proposition.** For any fixed $0<\tau\le1-1/\sqrt2$, a cover by
$\exp(o(m))$ arbitrary containers as in the theorem requires
$K\ge1/(1-\tau)$ in the asymptotic bound $(1+K\tau)m$.

Let $v=q^2+q+1$ for a prime power $q$ tending to infinity. Singer's
construction gives a Sidon set of size $k=q+1$ in $\mathbb Z/v$.
Take $M=\lfloor v/(1-\tau)^2\rfloor$, so $v\le M\le2v$
for all sufficiently large $q$. Exactly $M-v$ residues have two
representatives in $[M]$. Averaging translations yields a translate
of the cyclic Sidon set with $j\ge k(M-v)/v$ of these residues.
Each of the $2^j$ sections choosing one representative at every
residue is Sidon over the integers, by reduction, and has
$k\ge(1-\tau)m$. If a container of size $L$ contains one such section,
at most $L-k$ of the $j$ choices can be free within it. It covers
at most $2^{L-k}$ sections. A subexponential cover therefore needs
$L\ge k+j-o(m)\ge kM/v-o(m)=(1/(1-\tau)-o(1))m$.
Rearranging gives the proposition. At one percent the lower coefficient
is $100/99$, compared with the certified upper coefficient 96. At eight percent
the same lower argument gives $25/23$, while the uniform upper
coefficient through that deficit is 4992.
[Bailleul and Riblet, Singer covering lemma in §2.1](https://arxiv.org/abs/2605.03181)

**Proposition.** At and above $\tau=1-1/\sqrt2$, some seeds of the
required size have $|C_1(T)|=\Omega(M)$ for **every**
$T\subseteq S$ of size $o(\sqrt M)$.

Take $M=2v$. Lift the Singer set to $[v]$ by positive representatives
and double these integers. This even Sidon set $S\subseteq[M]$ has
$q+1\ge m/\sqrt2$ points. In a nontrivial equal-sum collision involving odd $x$,
a copy of $x$ on each side would cancel and force agreement of
the other summands. Parity therefore forces both copies onto a single
side, giving $2x=a+b$ for $a,b\in T$. There are at most
$\binom{|T|+1}{2}$ such odd integers. Consequently
$|C_1(T)|\ge M/2-\binom{|T|+1}{2}$. The restriction $T\subseteq S$
is essential to this argument.

The largest certified deficit here is $2/25$. For larger deficits
below $1-1/\sqrt2$ we have neither a covering theorem nor a
counterexample. In the certificate one needs (7) to dominate (6)
at every position, including both endpoints of the half interval.
A failed choice of kernels gives no upper bound on the optimal range.
Likewise a visible saving for the guaranteed Sidon subset size
$\ell(N)$ still requires a deletion estimate for the conflict
hypergraphs of these containers. The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$. This holds for arbitrary real sets.
A broader
literature and priority check remains open.
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
