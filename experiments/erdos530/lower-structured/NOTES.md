# A Sidon lower bound for four residue classes modulo nine

Choose the least prime $q>3$ with $q^2\ge N/4+1$ and set
$m=3(q^2-1)\sim3N/4$. An $N$-point real set has a Sidon subset of size
at least $(9/20)\sqrt N$ whenever an outcome of Park's affine compression
modulo $m$ misses at most $m/30$ positions of a union of four
residue classes modulo nine. The gain over the universal lower coefficient exceeds
$1/16$. There is a stronger direct bound when the four classes
have about $N$ positions and the input contains an integer representative
of each. For every sufficiently large $N$, the sets in Corollary 5(b)
still contain a Sidon subset of size at least $(3/4)\sqrt N$ after arbitrary
replacement of ten percent of their elements. These are paper proofs.

Write $C_v=\mathbb Z/v\mathbb Z$. A Sidon set has distinct sums of
unordered pairs, including pairs with repeated summands. Write $s(A)$
for the largest size of a Sidon subset of $A$. The structured family is
the union-of-cosets example from the dense extraction problem, at density
$4/9$. The choice of four out of nine classes is arbitrary throughout.
[Dense extraction, Theorem 3](../dense/NOTES.md)

## Reindexing cosets

**Lemma 1.** Let $r,h\ge1$ be integers and let
$U=\{u_0,\ldots,u_{k-1}\}$ be a nonempty Sidon subset of $C_r$.
Let $E_U$ be its full preimage in $C_{rh}$ under reduction modulo $r$.
If $C_{kh}$ contains a Sidon set of size $b$, then for every
$D\subseteq C_{rh}$,

$$
s(D)\ \ge\ b\,\frac{|D\cap E_U|}{kh}.
$$

*Proof.* Represent $u_i$ in $[0,r)$. Every member of $E_U$ has a
unique form $u_i+rt$ with $t\in C_h$. The map

$$
f(u_i+rt)=i+kt\pmod {kh}
$$

is a bijection onto $C_{kh}$. For a sum equality in $E_U$, reduction
modulo $r$ gives equality of the unordered pairs of rows, by the Sidon
property of $U$. The integer row representatives therefore cancel,
including when a row occurs twice. The equality in $C_{rh}$ now gives
equality of the two sums of $t$'s modulo $h$. The sums of their images
under $f$ agree in $C_{kh}$.

Translate the size-$b$ Sidon set uniformly in $C_{kh}$. Each point of
$f(D\cap E_U)$ occurs with probability $b/(kh)$. At least one translate
meets that image in at least the stated number of points. The preimage
of the intersection is Sidon since
$f$ preserves sum equalities and is injective. $\square$

**Lemma 2.** Every four-element subset $R$ of $C_9$ contains a Sidon
triple.

*Proof.* Two distinct members $a,b$ lie in the same class modulo three.
That class has size three, so choose $c\in R$ from a different class.
The sum of a pair from $\{a,b,c\}$ modulo three determines the number
of occurrences of $c$, since $c-a$ has order three modulo three. For
zero occurrences the sums $2a,a+b,2b$ are distinct modulo nine because
$b-a$ has order three there. For one occurrence $a+c$ and $b+c$ are
distinct. Two occurrences give a single pair. $\square$

## The finite bound and its transfer

**Theorem 3.** Let $q$ be a prime power with $3\nmid q$, and put
$h=(q^2-1)/3$, $m=9h$. For any four residues $R\subset C_9$ write
$E_R=\{x\in C_m:x\bmod 9\in R\}$. For every $D\subseteq C_m$ and
$e=|E_R\setminus D|$,

$$
s(D)\ \ge\ q\left(1-\frac{e}{3h}\right).
$$

More precisely, $q$ times the largest occupied fraction of the three
rows of a Sidon triple in $R$ is a lower bound.

*Proof.* The Bose–Chowla construction gives $q$ Sidon labels in
$C_{q^2-1}$. Indeed, take the discrete logarithms of $\theta+x$ for
$x\in\mathbb F_q$ to a generator $\theta$ of $\mathbb F_{q^2}^{\,*}$.
Equality of two label sums gives equality of the corresponding products.
The independence of $1,\theta$ over $\mathbb F_q$ gives equal sums and
equal products of the two field entries, so their unordered pairs agree
as the roots, with multiplicities, of the same monic quadratic.
Apply Lemma 1 with $k=3$ to any triple from Lemma 2. Its $3h=q^2-1$
positions contain at most $e$ holes. $\square$
[Bose–Chowla construction and its offline implementation](../bh/NOTES.md)

**Corollary 4.** Let $|A|=N$, where $A\subset\mathbb R$. Suppose a
subset of $A$ admits a map into $C_m$ preserving two-term sum
equalities. Let $D$ be its image. With $q,m,R$ as in Theorem 3, if
$q\ge\sqrt N/2$ and $|E_R\setminus D|\le\eta m$, for $0\le\eta\le1/3$,
then

$$
s(A)\ \ge\ \frac{1-3\eta}{2}\sqrt N .
$$

In particular, $\eta=1/30$ gives $s(A)\ge(9/20)\sqrt N$. The same
conclusion holds under the two-sided hypothesis
$|D\mathbin{\triangle}E_R|\le m/30$.

*Proof.* Choose one preimage of each member of the Sidon set given
by Theorem 3. A sum equality of the chosen points maps to one of labels,
which fixes the unordered pair of chosen points. Now $e/(3h)\le3\eta$.
The coefficient exceeds $2/(3\sqrt3)$ whenever
$\eta<(1-4/(3\sqrt3))/3$. At $\eta=1/30$, subtracting $1/16$ from
$9/20$ gives $31/80>2/(3\sqrt3)$ by squaring. $\square$

This applies to a single outcome of Park's affine compression. After an
integer model of $A$ is chosen, Park takes representatives of $ua+v$
modulo a large prime $P$ and retains those below
$m\lfloor P/(2m)\rfloor$. On a sum equality of inputs the two image
sums are congruent modulo $P$ and both lie in $[0,P)$, hence they agree
as integers. Their reductions modulo $m$ supply the map of Corollary 4.
The template in Theorem 3 lives in $C_{m/3}$. Park's restriction to
the lower half of $[0,P)$ works for any positive integer $m$.
[Park, “Occupancy of a cyclic Sidon set”](https://doi.org/10.5281/zenodo.24528338)
· [Bailleul and Riblet, compression and real-to-integer transfer](https://arxiv.org/abs/2605.03181)

**Corollary 5 (perturbing the original set).** Let $q,h,m,R$ be as in
Theorem 3 and let $t$ be a positive integer. Suppose an $N$-point real
set $A_0$ contains at least $t$ integer representatives of each position
in $E_R$. Their heights and the other elements of $A_0$ are arbitrary.
If up to $d$ points are
replaced by arbitrary reals to form an $N$-point set $A$, then

$$
s(A)\ \ge\ q\left(1-\frac{d}{3ht}\right).
$$

In particular, the following families exist for every sufficiently large
$N$, for every choice of $R$.

* **(a) Two representatives.** Take the least prime $q>3$ with
  $q\ge\sqrt{N/4+1}$ and $t=2$. Replacing up to $N/20$ points leaves
  $s(A)\ge(9/20)\sqrt N$. Here $m/N\to3/4$.
* **(b) One representative.** Take the largest prime $q>3$ with
  $q\le\sqrt{3N/4+1}$ and $t=1$. Replacing up to $N/10$ points leaves
  $s(A)\ge(3/4)\sqrt N$. Here $m/N\to9/4$, so the four classes
  together contain $(1+o(1))N$ distinct labels.

*Proof.* Reduce the surviving integers in $A\cap A_0$ modulo $m$.
Each missing label of $E_R$ costs at least $t$ removed points, so
Theorem 3 gives the first inequality by taking one representative per
chosen label. A model exists whenever $4ht\le N$, by choosing $t$
distinct integers per label and filling any remaining positions.

By the prime number theorem both the least prime above a real $x$ and
the largest prime below $x$ have ratio to $x$ tending to one. Indeed,
each fixed relative interval $[x,(1+\epsilon)x]$ or $[(1-\epsilon)x,x]$
contains a prime for large $x$ and $0<\epsilon<1$. In (a) this gives
$8h/N\to2/3$. Also $m\ge3N/4$ by the choice of $q$, so at most
$N/40\le m/30$ labels are missing. Corollary 4 applies. In (b) we
have $4h\le N$ and $4h/N\to1$. The explicit lower bound divided by
$\sqrt N$ is at least

$$
\frac{q}{\sqrt N}\left(1-\frac{N}{30h}\right)
\ \longrightarrow\ \frac{\sqrt3}{2}\cdot\frac{13}{15}
=\frac{13\sqrt3}{30}.
$$

The square of this limit exceeds $(3/4)^2$ by $1/1200$, so the
claimed bound holds for all sufficiently large $N$, uniformly over
the representatives and replacements. $\square$

For example, take $N=4H$ and any four progressions
$\{r+9(b_r+j):j=0,\ldots,H-1\}$ for $r\in R$, where the $b_r$ are
arbitrary integers. Each progression meets every one of the $h$
positions in its row modulo $m$, because $h\le H$ in (b).
Thus the $3/4$ coefficient after ten percent replacements holds even
when the four progressions are arbitrarily far apart. A common
invertible affine change of coordinates preserves this conclusion,
since it preserves the equality of two pair sums in both directions.

## Bounds on the exact model and the remaining gap

**Proposition 6.** For every four-row model in $C_{9h}$,
$s(E_R)\le 2+2\sqrt h$. In the moduli of Theorem 3,
$s(E_R)\ge\sqrt{3h+1}$. Along any sequence $m=9h\to\infty$,
every ambient Sidon set $S\subset C_m$ with $|S|/\sqrt m\to1$ meets
$E_R$ in $(4/9+o(1))\sqrt m$ points, uniformly in the four rows.

*Proof.* Let $t_i$ be the counts of a Sidon set in the nine rows.
All ordered nonzero differences between its points are distinct. Indeed,
$a-b=c-d\ne0$ gives $a+d=c+b$, forcing $a=c$ and $b=d$ by the Sidon
property and $a\ne b$. Differences within a row are nonzero
multiples of nine. Consequently $\sum_i t_i(t_i-1)\le h-1$.
If the set lies in four rows, Cauchy–Schwarz gives
$|S|^2\le4(h-1+|S|)$ and hence $(|S|-2)^2\le4h$.
The lower bound uses Theorem 3 at $e=0$. For an ambient set of size
$s\sim\sqrt m$ the same count gives

$$
\sum_{i=0}^8(t_i-s/9)^2\le h-1+s-s^2/9=o(m).
$$

Each of the nine counts is $s/9+o(\sqrt m)$, proving the intersection
estimate. $\square$

Whenever asymptotically full ambient Sidon sets exist, their trace on
an exact model has coefficient $4/9$ on the $\sqrt m$ scale. The
three-row construction gives $1/\sqrt3$ on the same scale.

**Corollary 7.** On the exact models $E_R$ with $q=19^j$, $j\ge1$,
quotient spread for every divisor $L\ge2$ of $m$ and the short-window
estimates for $2\le L\le5$ certify at most $4/9+o(1)$ on the
$\sqrt m$ scale. The inputs formed from three consecutive lifts per
label also fail the earlier fourth-moment sufficient condition for a gain.

*Proof.* The integer $h$ is divisible by $120$ because
$360\mid 19^{2j}-1$. For each subgroup of order $2,3,4,5$ every one
of its cosets is contained in a row. For such an order $L$ the
occupied fraction in $C_{m/L}$ is again $4/9$. A Sidon set in $C_v$
has size at most $\sqrt v+1$ by the ordered difference count, so the
quotient spread estimate certifies at most
$(4/9)(\sqrt{m/L}+1)$. For $L\ge6$ even full quotient occupancy
certifies at most $\sqrt{m/6}+1$.

For $L=2,3,4,5$ the quotient support repeats every nine positions.
Every length-$w$ interval with invertible step has density
$4/9+O(1/w)$, by counting complete blocks of nine. The short-window
estimate for $2(w-1)<m/L$ multiplies this fraction by a Sidon template
size at most $\sqrt{Lw}+1$. The product is at most
$(4/9)\sqrt{Lw}+O(1)$ uniformly in $w\ge1$, since $L\le5$.
As $Lw<m/2+L$, division by $\sqrt m$ gives at most
$(4/9)/\sqrt2+o(1)$.
[Spread and short-window estimates](../dense-structured/NOTES.md)

For the same $q$, an explicit input is obtained by taking three
integer representatives $y,y+m,y+2m$ of each $y\in E_R$, using
$0\le y<m$.
It has $N=12h=4m/3$ elements and diameter below $3m=9N/4$.
Proposition E of the earlier randomness analysis bounds its normalized
fourth-moment error from below by
$(1-o(1))N^2/(288\cdot3m)-O(1)$, which diverges. Both gains in its
raw fourth-moment criterion therefore fail on these inputs. Reduction
modulo $m$ gives the exact four-row model, and Corollary 4 applies
with $\eta=0$. $\square$
[Earlier randomness criterion, Theorem D and Proposition E](../dichotomy/NOTES.md)

Park's baseline controls the number of occupied labels. The gap to a
dichotomy is to show that failure of a randomness estimate forces an
image with a Sidon triple of rows of occupied fraction greater than
$4/(3\sqrt3)$ by a fixed amount, or to handle the other images. For
instance, the interval $D=[0,4h)$ in $C_{9h}$ also has density $4/9$.
Each row contains at most $\lceil4h/9\rceil$ of its points, so
$|E_R\setminus D|\ge4h-4\lceil4h/9\rceil=(20/81+o(1))m$ for every
choice of $R$.
The October 2026 sidon-palomar report and Park's independent November proof give the universal coefficient $2/(3\sqrt3)$.
Phal and Gemini's interval-host construction addresses the upper bound.
A broader literature and priority check was unavailable.
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338) · [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

## Reproducibility

From the repository root run

~~~sh
python3 -B experiments/erdos530/lower-structured/check.py
~~~

The script checks the constants with rational arithmetic, verifies
all 126 four-residue patterns, and checks every sum equality for all
54 Sidon triples at $1\le h\le8$. It constructs the following two
examples at $q=19$, $m=1080$ and checks all $360$ translates in each.
The last column gives a verified witness size.

| Original set | $N$ | Replacements | Missing labels | Mean intersection | Sidon witness |
|---|---:|---:|---:|---:|---:|
| At least two representatives per label | 1440 | 72 | 36 | $171/10$ | 19 |
| Four distant progressions, half-integer replacements | 480 | 48 | 48 | $247/15$ | 19 |

Both samples use $R=\{0,1,2,4\}$, with every hole in row $1$. Both
Sidon triples in this pattern contain that row. The other two triples
have $0+2=1+1$ or $0+4=2+2$, respectively.
