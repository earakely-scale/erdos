# Erdős #864 experiments

Let $H(M)$ be the maximum size of an ordinary Sidon set in $[1,M]$. Let $g(M)$ be the maximum with the additional restriction that $w=x+y+z$ has no solution in the set, with repeats allowed. The interval baseline is $H(M-\lfloor M/3\rfloor)$. Let $d(n)$ be the maximum size of a set $D=-D$ in $\mathbb Z/n\mathbb Z$ in which each nonzero residue has at most one unordered representation as a sum, allowing doubling.

## Reduction to Erdős #864

Consider $A=C\cup(-C)$ for $C\subseteq[1,M]$. The positive sums of $A$ consist of sums of two positive terms and positive differences of elements of $C$. Within the sums of two positive terms, uniqueness is precisely the Sidon condition. That same condition gives uniqueness of positive differences. An equality $a-b=c-d>0$ gives $a+d=c+b$, so uniqueness of unordered sums forces $a=c$ and $b=d$. Conversely, write a collision of distinct unordered pairs as $a+b=c+d$, order each pair increasingly, and exchange the pairs so that $a<c$. Then $c-a=b-d>0$, and the difference pairs $(c,a)$ and $(b,d)$ are distinct because $a<c\le d<b$. Thus a finite set is Sidon exactly when its positive differences are distinct.

A collision between a positive sum and a positive difference is precisely $x+y=w-z$, or $w=x+y+z$, in $C$. Negation carries each collision at a negative sum to a collision at a positive sum. Thus $C$ satisfies the two constraints exactly when $A$ has unique representations at every nonzero sum. Translation by $M+1$ places $A$ in $[1,2M+1]$ and translates the sole possible exceptional sum to $2(M+1)$. The interval computation therefore gives sets of size $2g(M)$ for #864 in that interval. For the baseline, any three terms of $C\subseteq(M/3,M]$ sum to more than $M$, and translation preserves the Sidon condition.

For the cyclic problem choose representatives in $[0,n-1]$. Any two distinct unordered pairs with the same integer sum would collide modulo $n$, so their shared sum is a multiple of $n$. In $[0,2n-2]$ only $0$ and $n$ can be such multiples, and $0$ can only be $0+0$. Adding 1 to each representative produces a set in $[1,n]$ with at most one repeated sum. Every logged cyclic witness with $3d(n)^2>4n$ therefore exceeds $2\sqrt{n/3}$ at its finite $n$.

## Why the searches are exact

The interval search builds an increasing prefix. The difference mask records its positive differences. If $x$ is appended, the new differences $x-a$ for prefix terms $a$ are mutually distinct, so they need only avoid the existing mask. To filter a later value $y$, the search deletes every $a+d$ where $a$ is in the enlarged prefix and $d$ is in its difference mask. This is precisely the condition that some new difference $y-a$ already exists.

The pair-sum mask includes doubling and stores sums at most $M$. Every triple sum with largest term $x$ is $x+s$ for a pair sum $s$ of the enlarged prefix. The computation adjoins these values to the previous triple mask, retaining bits only in $[1,M]$. Truncating the pair and triple masks is safe because all summands are positive. If a newly added term participates in a forbidden equation, it must be its largest term and therefore its left-hand side. The candidate mask consists of the values above the last prefix term that individually extend the prefix and were retained by the current enumeration choices. The search branches on the smallest remaining candidate and then continues with that candidate removed, covering both inclusion and exclusion.

To reach a target size, suppose a branch needs $r$ additional terms and the remaining candidates lie in $[x,y]$. There must be at least $r$ candidates, that interval must admit a Sidon set of size $r$, and at least $\binom{r}{2}$ of the positive differences at most $y-x$ must still be unused by the prefix. Each test is a necessary condition. The ordinary search fixes the minimum to 1 by translation. The search consults the ordinary span bound only for widths for which it has already computed the exact maximum.

When the span is tight, the search also bounds the sum of the differences between terms one, two or three places apart in the sorted set. A target of $k\ge 6$ requires $T=3k-6$ such differences, so their sum is at least $T(T+1)/2$. A difference $d>T$ already forced by the prefix increases this lower bound by at least $d-T$. For several such differences, each replaces a separate value at most $T$ in the baseline list $1,\ldots,T$. For each position offset $j$, summing all differences telescopes to the sum of the last $j$ terms minus the sum of the first $j$. Summing this identity for $j=1,2,3$ gives weights $3,2,1$ on the three terms at each end. The candidate extremes bound these weighted sums using the minimum possible first terms and the maximum possible last terms. If that upper bound is below the required lower bound, the branch is infeasible.

The interval driver works in blocks. Given the last completed width and its maximum $k$, it searches for size $k+1$ at the right end of the block. If none exists there, monotonicity gives maximum $k$ throughout the block. If one exists, binary search finds its first feasible width. At that first width the maximum is exactly $k+1$, since removing the right endpoint from a set can reduce its size by at most one. The driver then repeats for the next target. It computes the ordinary table for each block before computing the three-sum-free table. An ordinary witness translated into $(M/3,M]$ certifies feasibility whenever its size reaches the target.

The cyclic search enumerates the orbits of negation. An orbit is either a singleton or a pair. On adding one orbit, it inserts every nonzero sum of an unordered pair involving at least one new term, once each. A repeated bit rules out the extension. A branch can therefore discard every orbit that individually fails with the current prefix. For a symmetric set of $k$ terms with $s$ self-inverse terms, there are exactly $(k+s)/2$ unordered pairs summing to zero. Since $s\le 2$, feasibility implies $k(k+1)/2-\lfloor(k+2)/2\rfloor\le n-1$. This left-hand side is nondecreasing in $k$, so together with the total size of the available orbits it gives the branch upper bound. Every remaining branch is searched in orbit order.

## Reproduction

Run from this directory with G++ and Python 3. The native architecture flag enables local processor instructions and can be omitted.

~~~sh
g++ -O3 -march=native -std=c++17 -Wall -Wextra -Wconversion search.cpp -o /tmp/erdos864-search
/tmp/erdos864-search interval 126 > interval.log
/tmp/erdos864-search cyclic 150 > cyclic.log
python3 verify.py
~~~

Each interval row contains $M,g(M),H(M),H(M-\lfloor M/3\rfloor)$ followed by a $g(M)$ witness. Each cyclic row contains $n,d(n)$ followed by a witness in $[0,n-1]$. The Python checker validates every logged witness by forming unordered sums directly and, for the interval witnesses, all triple sums. It independently computes all three interval maxima at $M=1,\ldots,12,16,22,28$ by enumerating subsets, and the cyclic maxima at $n=1,\ldots,16,23,28,31,32,40$ by enumerating orbit subsets. It also checks ordinary integer sums of every unrolled cyclic witness and independently checks the disputed $M=46$ baseline.

## Cyclic results

The computed maxima exceed $2\sqrt{n/3}$ at 145 of the 150 moduli. The exceptions are $1,3,4,7,12$. In particular, the row for $n=150$ gives the following set in $[1,150]$ after adding 1 to the representatives:

$$
\{1,2,5,12,18,38,47,61,91,105,114,134,140,147,150\}.
$$

Its sole repeated sum is $152$, which occurs for $2+150$ and $5+147$. Its size $15$ exceeds $2\sqrt{150/3}$. The finite range leaves open whether the coefficient can be exceeded along an unbounded sequence of moduli.

## Interval results

All ten supplied values of $g(M)$ were reproduced. The original witness at $M=64$ also passes the independent check. The one correction is the interval baseline at $M=46$. Its interval $(46/3,46]$ has width 31, and $H(31)=7$. The checker verifies a seven-element witness and tests all $\binom{30}{7}=2{,}035{,}800$ eight-element candidates whose minimum is 1. Translation ensures that these candidates suffice to rule out size eight.

| $M$ | 16 | 22 | 28 | 34 | 40 | 46 | 52 | 58 | 64 | 70 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $g(M)$ | 5 | 5 | 6 | 7 | 7 | 8 | 8 | 9 | 9 | 9 |
| $H(M)$ | 5 | 6 | 7 | 7 | 8 | 9 | 9 | 10 | 10 | 10 |
| Baseline | 4 | 5 | 6 | 6 | 7 | 7 | 8 | 8 | 8 | 9 |

The completed interval table covers $1\le M\le126$. The difference between $g(M)$ and the interval baseline is zero at 71 widths and one at 55 widths. It fluctuates within that range. The maximum $g(M)$ first reaches $12$ at $M=116$, and $g(126)=12$ with baseline $11$. The data leave growth of the gap at larger widths open.

The bounded runs targeting widths 130 and 150 both ended at width 126. The 24-minute run of the submitted solver timed out in block 127–134. Its full output is in the workspace file erdos864-interval-tight.log and matches the submitted interval log byte for byte. The independent verifier passed, and scripts/check.sh completed 9054 jobs. Their workspace logs are erdos864-verify.log and erdos864-check-final.log.
