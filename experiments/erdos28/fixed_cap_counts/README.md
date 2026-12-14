# Targets with a bounded number of representations: base-five digits $\{0,1,3\}$

Let $D=\{0,1,3\}$, let $F$ be the set of nonnegative integers whose base-five digits all lie in $D$ (`digitFamily 5 D`), and let $R(n)=\#\{(x,y)\in F^2:x+y=n\}$ (`AdditiveCombinatorics.sumRep F n`; ordered, zero allowed). For a cap $B\ge1$ put

$$
E_k(B)=\#\{0\le n<5^k : R(n)\le B\},\qquad l=\lfloor\log_2 B\rfloor .
$$

The accepted paper [base-five-exponent](../base-five-exponent/README.md) finds the typical size $R(n)=n^{\tau+o(1)}$ with $\tau\approx0.32296$. This note counts the rare targets whose representation count stays below a fixed cap.

**Theorem (proved on paper).** For all $k\ge0$ and $B\ge1$,

$$
E_k(B)=2^k\sum_{j=0}^{l}\binom kj+\mathcal R_k(B),
$$

where $\mathcal R_k(B)=0$ if $l=0$, and for $l\ge1$

$$
0\le\mathcal R_k(B)\le K(B)\,2^k(k+1)^{l-1},\qquad K(B)=l\,(3/2)^{l-1}\,G(B).
$$

Here $G(B)$ is the number of finite multisets of powers of two whose sum is at most $\lfloor B/2\rfloor-1$. Equivalently, $G(B)=b(2\lfloor B/2\rfloor-2)$ with $b$ the binary partition function, because $\sum_{m\le M}b(m)=b(2M)$. Also $G(B)\le\lfloor B/2\rfloor^{\,l}$ for $B\ge4$. Consequently $E_k(1)=2^k$, and for every fixed $B\ge1$

$$
\frac{E_k(B)}{2^k k^l}\longrightarrow\frac1{l!}\qquad(k\to\infty).
$$

So a proportion $\sim(2/5)^k k^l/l!$ of the targets below $5^k$ have at most $B$ representations. For the small caps, $E_k(2)=E_k(3)=(k+2)2^k-1$ exactly.

## The carry column (Lean-checked)

For $n<5^k$ let $(a,c)=(P_k(n),P_k(5^k+n))$, where $P_k(t)$ counts ordered pairs of $k$-digit words over $D$ (leading zeros allowed) with sum $t$. The accepted theorems in [Erdos28BaseFiveCarry.lean](../../../ErdosSwarm/Erdos28BaseFiveCarry.lean) say that this column is `baseFivePair k n`. It equals $(1,0)$ for $k=0$ (`baseFivePair_zero`). Appending the high target digit $r<5$ applies `baseFiveStep r` (`baseFivePair_succ`):

| $r$ | $0$ | $1$ | $2$ | $3$ | $4$ |
|---|---|---|---|---|---|
| $(a,c)\mapsto$ | $(a,2c)$ | $(2a+c,a)$ | $(a+2c,c)$ | $(2a+c,0)$ | $(2a+2c,0)$ |

By `sumRep_digitFamily_eq_block_of_lt` in [Erdos28DigitPolynomialGrowth.lean](../../../ErdosSwarm/Erdos28DigitPolynomialGrowth.lean), $R(n)=a$ for $n<5^k$. Reading the $k$ digits of $n$ from the least significant end is a bijection from targets $n<5^k$ to words in $\{0,\dots,4\}^k$. Therefore $E_k(B)$ is the number of words $w$ whose column $T_w(1,0)$ has $a\le B$. Call such words *admissible*. Call the digits $1,3,4$ *marked*. Three facts follow directly from the table.

1. $a$ never decreases, so $a\ge1$ throughout.
2. A marked digit at least doubles $a$. A word with $m$ marked digits ends with $a\ge2^m$, so an admissible word has at most $l$ marked digits, because $2^{l+1}>B$.
3. While $c=0$, the digits $0$ and $2$ fix the column, and $3$ and $4$ double $a$ and keep $c=0$.

## Proof of the theorem (paper)

**Words without a 1: the whole main term.** By fact 3, a word over $\{0,2,3,4\}$ keeps $c=0$ and ends with $a=2^j$, where $j$ is its number of digits $3$ or $4$. It is admissible exactly when $j\le l$. There are $\binom kj2^j2^{k-j}$ such words with a given $j$, so these words contribute $2^k\sum_{j\le l}\binom kj$. This is `digitBinomialMajorant 2 2 k l` from [Erdos28DigitBinomialCounts.lean](../../../ErdosSwarm/Erdos28DigitBinomialCounts.lean). So $\mathcal R_k(B)\ge0$ is the number of admissible words containing a 1. If $l=0$, a 1 gives $a\ge2>B$, so $\mathcal R_k(1)=0$ and $E_k(1)=2^k$. The case $k=0$ is the empty word, with $\mathcal R_0(B)=0$.

**The stretch after the first 1.** Let $w$ be admissible with its first 1 at position $p$. Before it the column is $(a_0,0)$ with $a_0=2^{j_0}\ge1$, and after it the column is $(2a_0,a_0)$. Let the *stretch* be the maximal run of digits from $\{0,2\}$ that follows, of length $h\ge0$. It ends at the next marked digit, or at the end of the word (the terminal stretch). Inside the stretch $c\ge a_0\ge1$: a 0 doubles $c$ and a 2 adds $2c$ to $a$. If the $i$-th 2 has $z_i$ zeros of the stretch before it, then it adds $2a_02^{z_i}\ge2\cdot2^{z_i}$. Fact 1 and admissibility give $2+2\sum_i2^{z_i}\le B$, that is, $\sum_i2^{z_i}\le\lfloor B/2\rfloor-1$. For a given $h$ the stretch is determined by the multiset $\{z_i\}$. So **at most $G(B)$ stretches of each length $h$ occur**, against $2^h$ unrestricted words over $\{0,2\}$.

**Counting.** Delete the first 1 and its stretch from $w$. What remains is the prefix followed by the suffix, a word $u$ of length $L=k-1-h$. By fact 2 it has at most $l-1$ marked digits. The cut point $p$ is either $L$ or the position in $u$ of a marked digit, because a nonempty suffix starts with a marked digit by maximality of the stretch. So $p$ has at most $l$ possible values, and $w$ is recovered from $(h,u,p,\text{stretch})$. Words of length $L$ with at most $l-1$ marked digits number at most

$$
\sum_{j\le l-1}\binom Lj3^j2^{L-j}\le\Bigl(\tfrac32\Bigr)^{l-1}2^L\sum_{j\le l-1}\binom Lj\le\Bigl(\tfrac32\Bigr)^{l-1}2^L(L+1)^{l-1}.
$$

The last step uses $\binom Lj\le L^j/j!\le\binom{l-1}jL^j$ for $j\le l-1$, then the binomial theorem. With $L+1\le k$, summing over $h$ gives

$$
\mathcal R_k(B)\le\sum_{h=0}^{k-1}l\,G(B)\Bigl(\tfrac32\Bigr)^{l-1}2^{k-1-h}k^{l-1}
<l\,G(B)\Bigl(\tfrac32\Bigr)^{l-1}2^k(k+1)^{l-1}.
$$

The geometric sum $\sum_h2^{-h-1}<1$ is where one factor of $k$ is saved. An unrestricted gap would contribute about $k$ times as much.

**The bound on $G$.** Let $B\ge4$ and $M=\lfloor B/2\rfloor-1\ge1$. Then $M<2^l$, so the powers of two up to $M$ are $2^z$ with $z\le l-1$. Each occurs at most $M$ times, so $G(B)\le(M+1)^l=\lfloor B/2\rfloor^l$.

**The limit.** For $l\ge1$, $\binom kl/k^l=\frac1{l!}\prod_{i<l}(1-i/k)\to1/l!$, and $\binom kj/k^l\le1/k$ for $j<l$. Also $\mathcal R_k(B)/(2^kk^l)\le K(B)(k+1)^{l-1}/k^l\to0$. For $l=0$ the ratio is $1=1/0!$.

**Caps 2 and 3.** The value $a=3$ never occurs. A column with $a=1$ has $c=0$, and from $(1,0)$ the digits give $a\in\{1,2\}$. From $a\ge2$, a marked digit gives $a\ge4$, a 0 keeps $a$, and a 2 gives $a+2c$, which equals 3 only if $a=3$ already. Hence $E_k(3)=E_k(2)$. For cap 2 the main term is $(k+1)2^k$. A word with a first 1 at position $p$ is admissible exactly when it has no 3 or 4 before that 1 ($a_0=1$), no later marked digit, and an all-zero stretch ($G(2)=1$): then the column stays $(1,0)$, becomes $(2,1)$ and keeps $a=2$. Its prefix is any word over $\{0,2\}$, giving $\sum_{p<k}2^p=2^k-1$ further words. So $E_k(2)=(k+2)2^k-1$.

## Computations (checked by Python)

[`check.py`](check.py) uses only the standard library and exact integer and rational arithmetic. It runs in about two seconds. From this directory, `python3 -B check.py | diff - check.log` reproduces the [recorded output](check.log) byte for byte. The checker does the following.

- Enumerates all ordered pairs of $k$-digit words over $D$ for $k=0,\dots,7$ (5,380,840 pairs, 97,656 targets) and confirms $R(n)\ge1$. For $n<5^4$ it recounts $R(n)$ split by split, testing $x$ and $n-x$ digit by digit.
- Computes $E_k(B)$ from a separately coded carry recurrence that saturates both coordinates at $B+1$. Saturation is exact because each transition coordinate has coefficient at least 1 on every input it uses. The two agree for all $k\le7$ and $B\in\{1,2,3,4,5,6,7,8,15,16,31,32\}$, which includes both dyadic endpoints $2^l$ and $2^{l+1}-1$ for $l\le4$. It reprints the counts $(1,1,1),(2,5,5),(4,15,22),(8,39,76)$ at caps 1, 2, 4 for $k\le3$.
- Using the recurrence for $k\le160$, it checks $E_k(1)=2^k$ and $E_k(2)=E_k(3)=(k+2)2^k-1$. It checks $0\le\mathcal R_k(B)\le K(B)2^k(k+1)^{l-1}$, with $\mathcal R_k(1)=0$, and the sandwich $2^k\sum_{j\le l}\binom kj\le E_k(B)\le\sum_{j\le l}\binom kj3^j2^{k-j}$, at every listed cap.
- Tracks the stretches after a first 1 from the column $(2,1)$ for lengths up to 40. Their number is nondecreasing, reaches $G(B)$ by length $\lfloor B/2\rfloor-1$ and never exceeds it. It also checks $G(B)=b(2\lfloor B/2\rfloor-2)$ and $G(B)\le\lfloor B/2\rfloor^l$.
- Prints $l!\,E_k(B)/(2^kk^l)$ for $B=2,4,8,16$ and $k=10,40,160,640$, approaching 1 roughly like $1+O(1/k)$.

**Observation (computation only, not proved).** For $B=2^l$ the printed values of $\mathcal R_k(B)/(2^kk^{l-1})$ approach $1,1,1/2,1/6$ for $l=1,2,3,4$. This suggests $\mathcal R_k(2^l)\sim2^kk^{l-1}/(l-1)!$, so the order $k^{l-1}$ of the remainder is attained. The proved constant $K(B)$ is far from sharp: the largest observed ratio $\mathcal R_k/(2^k(k+1)^{l-1})$ is $1.61$ at $B=6,7$, against $K=12$.

## Status of the claims

- **Lean-checked (accepted):** the carry table, the initial column and the identification $R(n)=a$ (files linked above). Also **Lean-checked (accepted)**, task t-57cbfbb931, in `ErdosSwarm/Erdos28BaseFiveSmallCounts.lean`: the finite sandwich between `digitBinomialMajorant 2 2 k l` and `digitBinomialMajorant 3 2 k l` (`baseFiveSmallCount_bounds`), $E_k(1)=2^k$ (`baseFiveSmallCount_one`) and $E_k(2)+1=(k+2)2^k$ (`baseFiveSmallCount_two`). Fixture: `experiments/erdos28/base_five_small_counts/CheckBaseFiveSmallCounts.lean`. The `check.py` computations of these quantities below remain as cross-checks.
- **Proved on paper (this note):** the decomposition into the main term and $\mathcal R_k(B)$, the explicit bound with $K(B)$, the bound on $G(B)$, the limit $1/l!$, and $E_k(3)=E_k(2)$.
- **Computation (`check.py`):** the agreements and inequalities listed above, for the stated ranges, and the observation on the second-order constant.
