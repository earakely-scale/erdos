# How many STEPS primes fit in $(X,2X]$?

**[Proved on paper + exact computation]** For every integer $1\le k\le146502$ and every $X\ge15k$, the interval $(X,2X]$ contains at least $k$ primes. This range of $k$ is sharp under the sole hypothesis $X\ge15k$. At $k=146503$, the interval with $X=15k=2197545$ contains exactly $146502$ primes.

**[Cited]** In the STEPS construction, $k$ counts the pools, $X=\max(B_h,\max_j S_j)$, $s^*$ is the greatest step used, and $F=s^*/(X+1)$. HOSTM H4 gives $X\ge15k$ by counting the disjoint positive ruler differences. H3 gives $s^*\le p_{\pi(X)+k}$, where $p_n$ is the $n$th prime. Thus the theorem gives $s^*\le2X$ and $F\le2X/(X+1)<2$ throughout this range. [STEPS rule](DENSITY4_STEPS.md) · [HOSTM, H3–H4](DENSITY4_HOSTM.md)

## Explicit estimates

**[Cited]** Write $D(x)=\pi(2x)-\pi(x)$, with $\pi(y)$ counting primes at most $y$. All logarithms are natural. We use Pierre Dusart, *Estimates of Some Functions Over Primes without R.H.* (2010), Theorem 6.9, p. 9. Equation (6.5) gives

$$
\frac y{\log y}\left(1+\frac1{\log y}\right)\le\pi(y)
\quad(y>599),\qquad
\pi(y)\le\frac y{\log y}\left(1+\frac{1.2762}{\log y}\right)
\quad(y>1).
$$

Equation (6.6) gives $\pi(y)\ge y/(\log y-1)$ for $y>5393$ and $\pi(y)\le y/(\log y-1.1)$ for $y>60184$. These ranges suffice at all uses below. [Dusart, Theorem 6.9](https://arxiv.org/pdf/1002.0442#page=9)

**[Proved on paper]** The following two strict bounds handle the infinite ranges:

$$
D(x)>\frac{x}{\log x+2}\quad(x\ge300),\qquad
D(x)<\frac{x}{\log x}\quad(x\ge60185).
$$

For the lower bound put $u=\log x>5$ and $a=\log 2<3/4$. Subtract the upper estimate (6.5) at $x$ from its lower estimate at $2x$. Since $u+a<5u/4$, we have $2/(u+a)^2>(32/25)/u^2>1.2762/u^2$. Hence

$$
\frac{D(x)}x
\ge \frac2{u+a}+\frac2{(u+a)^2}-\frac1u-\frac{1.2762}{u^2}
> \frac2{u+a}-\frac1u > \frac1{u+2}.
$$

The last inequality clears to $(2-2a)u>2a$, which follows from $u>5$ and $a<3/4$.
For the upper bound use (6.6) in the opposite direction and $a>3/5$. This gives

$$
\frac{D(x)}x\le\frac2{u+a-1.1}-\frac1{u-1}
<\frac2{u-1/2}-\frac1{u-1}
=\frac1u-\frac{1}{2u(u-1/2)(u-1)}<\frac1u .
$$

**[Proved on paper]** The lower estimate alone gives a uniform range up to $k=\lfloor e^{13}/15\rfloor=29494$, with the following small cases. For integers $15\le x<300$, each column counts primes in $(b,2a_0]$, a common subinterval of $(x,2x]$ for every $a_0\le x\le b$. Trial division through $23$ suffices for all eight counts. Each count is at least $\lceil b/15\rceil$.

| $a_0$ | 15 | 23 | 37 | 61 | 91 | 137 | 197 | 277 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $b$ | 22 | 36 | 60 | 90 | 136 | 196 | 276 | 299 |
| Prime count | 2 | 3 | 4 | 6 | 10 | 14 | 19 | 39 |

For $300\le x\le e^{13}$ we have $\log x+2\le15$, so $D(x)>x/15$. Beyond $e^{13}$, the function $x/(\log x+2)$ increases and already equals $e^{13}/15$ there. This proves the stated range whenever $x\ge15k$. It suffices to test integer $x$ for this uniform claim, since $\lfloor x\rfloor\ge15k$ and $D(x)\ge D(\lfloor x\rfloor)$.

## Sharp cutoffs

**[Exact computation]** On every integer $15\le X\le4000000$ the sieve asserts $D(X)\ge\min(\lfloor X/15\rfloor,146502)$. For the stronger test $D(X)\ge\lceil X/15\rceil$, the largest uninterrupted interval starting at $34$ ends at $N=2197512$. The minimum of $15D(X)/X$ on $[34,N]$ is $732505/732504$, attained at $N$. The log lists every later interval of success, 46 in all, with inclusive endpoints. [Exact sieve output](density4_hostm_primes.log)

| Integer $X$ | $\pi(X)$ | $\pi(2X)$ | $D(X)$ | Meaning |
|---:|---:|---:|---:|---|
| 2197512 | 162513 | 309014 | 146501 | End of the successful prefix |
| 2197513 | 162514 | 309014 | 146500 | First failure of the ceiling test |
| 2197545 | 162516 | 309018 | 146502 | First failure at $X=15k$, with $k=146503$ |
| 2202900 | 162859 | 309719 | 146860 | Last success, at equality, with $k=146860$ |
| 2202915 | 162860 | 309720 | 146860 | Next multiple of 15 |

**[Proved on paper + exact computation]** For $x\ge4000000$, monotonicity and $\log(4000000)<16$ give $D(x)>4000000/18>146502$. This completes the uniform theorem using the finite assertion above. At its first ceiling failure, $\lfloor2197513/15\rfloor=146500$ still suffices for all admissible pools. Sharpness follows from the third row of the table.

**[Proved on paper + exact computation]** The two analytic estimates squeeze $D(x)/(x/\log x)$ to $1$. In particular, $D(15k)/k\sim15/\log(15k)\to0$. Explicitly, $D(x)<x/15$ already for $x\ge e^{15}$ by the upper estimate. Since $e^{15}<4000000$, the finite sweep and this tail together show that $D(15k)<k$ for **every $k\ge146861$**, with equality at $k=146860$. The first failure and this permanent failure differ because the count can recover locally. The same tail makes the 47 successful integer intervals in the log exhaustive for $X\ge34$.

## Consequence for the host

**[Proved on paper, using cited H1–H6]** Every row of the HOSTM table ($k\le64$) lies in the uniform $F<2$ range, which extends through $k=146502$ for arbitrary admissible rulers. The observed $F$ values in the table and any smaller H5 bound still apply. At fixed $\alpha=\alpha^*_{\rm new}$, H1–H2 give $M_{\rm new}\le F\,\mathrm{Mb}(X+1,\alpha)$, so for positive $t,V$ the lower estimate for $t^3/(M_{\rm new}V)$ exceeds $t^3/(2\,\mathrm{Mb}(X+1,\alpha)V)$. Comparing this guarantee with an old-layout bound uses the same $t,V,\alpha$. The redraw can change $\alpha$ and the occupied host. Above the uniform cutoff, an individual row with $D(X)\ge k$ still has $F<2$. Failure at $X=15k$ only rules out the prime-count certificate there. H5 continues to give $F<(1.25506/\log X+k/X)(\log X+\log\log X)$, which is $O(\log k)$ for the greedy rulers, and H6 gives the corresponding eventual logarithmic lower growth on that family. [HOSTM, H1–H6 and table](DENSITY4_HOSTM.md)

**[Exact computation]** Run the following commands from this directory to reproduce the log. The script uses HOSTM's sieve through $8000000$ and two binary searches per $X$. It compares fractions by integer cross multiplication. The first run took 4.91 s wall time and 49108 KiB peak RSS. The first failed assertion would occur at $N+1$ if the required prefix were extended, irrespective of the runtime budget. [Sieve driver](density4_hostm_primes.py)

~~~sh
python3 -ISB density4_hostm_primes.py > /tmp/density4_hostm_primes.log
cmp /tmp/density4_hostm_primes.log density4_hostm_primes.log
~~~

**[Cited]** For the underlying Sidon-subset problem, Phal and Gemini give an upper coefficient below one. Bailleul and Riblet prove the lower coefficient $1/(3\sqrt3)$. The October sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ found in the local collection, followed by Park's independent proof. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338)
