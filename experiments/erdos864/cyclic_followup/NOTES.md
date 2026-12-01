# Erdős #864 cyclic follow-up

Call $D\subseteq\mathbb Z/n\mathbb Z$ admissible if $D=-D$ and every nonzero residue has at most one unordered representation as a sum of two elements of $D$, allowing equal terms. Write $d(n)$ for the maximum size. The asymptotic question is whether $\limsup_{n\to\infty}d(n)/\sqrt n>2/\sqrt3$. This requires a gap of at least a fixed positive multiple of $\sqrt n$ along infinitely many moduli. Choosing representatives in $[0,n-1]$ and adding 1 gives a set for [Erdős Problem 864](https://www.erdosproblems.com/864), as proved in [the earlier experiment](../NOTES.md).

## Theorem 1. A Singer family with absolute excess tending to 1

For every $q=3^j$ with $j\ge 1$, there is an explicit admissible set modulo $n=3(q^2+q+1)$ of size $2(q+1)$. In particular, $d(n)\ge 2\sqrt{n/3}+1-o(1)$ along these moduli.

**Proof.** Put $m=q^2+q+1$. Choose a generator $\gamma$ of $\mathbb F_{q^3}^{\times}$ and let $W=\mathbb F_q+\gamma\mathbb F_q$. Let $B\subseteq\mathbb Z/m\mathbb Z$ be the exponents of the classes of $W\setminus\{0\}$ in $\mathbb F_{q^3}^{\times}/\mathbb F_q^{\times}$, with generator $[\gamma]$. Its size is the number of projective points of $W$, namely $(q^2-1)/(q-1)=q+1$. This is the construction from [Singer's finite projective geometry theorem](https://doi.org/10.1090/S0002-9947-1938-1501951-4).

Each nonidentity multiplier class $[\alpha]$ has exactly one ordered representation as the ratio of two projective points of $W$. Indeed, $W\cap\alpha W$ has dimension at least one by the dimension formula. Dimension two would imply $W=\alpha W$ and make $W$ stable under $\mathbb F_q[\alpha]=\mathbb F_{q^3}$, since $\alpha\notin\mathbb F_q$ and the extension has prime degree. Multiplying any nonzero point of $W$ by the entire field would then put the entire field in $W$. Thus the intersection has dimension one. Its unique projective point $[x]$ determines the ratio representation $[x]/[\alpha^{-1}x]$. Passing to exponents, all nonzero ordered differences of $B$ occur exactly once. This also makes unordered sums unique. If $b_1+b_2=b_3+b_4$ and $b_1\ne b_3$, the equality $b_1-b_3=b_4-b_2$ forces $b_1=b_4$ and $b_3=b_2$. For $b_1=b_3$, cancellation gives $b_2=b_4$.

Because $m\equiv 1\bmod 3$, the Chinese remainder theorem identifies the target group with $\mathbb Z/3\mathbb Z\times\mathbb Z/m\mathbb Z$. Set $D=\{(1,b),(-1,-b): b\in B\}$. The sums using two terms of the same sign lie in two distinct nonzero first-coordinate classes and are unique by the Sidon property of $B$. Mixed sums lie in the zero first-coordinate class and have second-coordinate values $b-b'$. Their only repetitions have second coordinate zero. This proves admissibility. Any admissible set supported on those two cosets has an ordinary Sidon fiber of size $b$ in each, since sums within one fiber have nonzero first coordinate. Its count of nonzero differences gives $b(b-1)\le m-1$. Thus the construction is optimal among sets with this support at these moduli.

Finally,
$$
2(q+1)-2\sqrt{n/3}=\frac{2q}{q+1+\sqrt{q^2+q+1}}\longrightarrow 1.
$$
The normalized gap of the constructed sets tends to zero. $\square$

## Theorem 2. A bound from the number of occupied quotient classes

Let $D$ be admissible modulo $n=dm$, let $k=|D|$, and let $t$ be the number of its occupied classes modulo $d$. Let $s$ count those occupied classes that are their own negatives. Then
$$
k^2\le 2t\,(m-1+k/2+s),\qquad k-t\le m-1.
$$
Consequently, for fixed $d$, any sequence supported on at most $2d/3$ quotient classes has $\limsup k/\sqrt n\le 2/\sqrt3$. The same conclusion holds if $d\ge3$ and $m\ge2$ can vary and the set of occupied classes is itself admissible modulo $d$.

**Proof.** Write $D_i$ for the fiber over $i\in\mathbb Z/d\mathbb Z$ and let $\Delta_i$ be the set of its nonzero differences, lying in the kernel of order $m$. For distinct classes $i,j$ with $i+j\ne0$, the sets $\Delta_i,\Delta_j$ are disjoint. Otherwise $x-y=u-v\ne0$, with $x,y\in D_i$ and $u,v\in D_j$, would give $x+v=y+u$, a nonzero sum with two different unordered representations. The pairs differ because each has exactly one term from $D_i$, and $x\ne y$.

Choose one representative for each opposite pair of occupied classes and include every occupied class fixed by negation. The difference sets of these representatives are pairwise disjoint. For a nonfixed representative $i$, sums within $D_i$ have nonzero quotient class $2i$, so they are unique as unordered sums. From $x-y=u-v\ne0$ within $D_i$, the equality $x+v=u+y$ thus forces $x=u$, $v=y$, since the other matching would force $x=y$. Writing $k_i=|D_i|=|D_{-i}|$ gives $|\Delta_i|=k_i(k_i-1)$.

For a fixed class $j$, one has $D_j=-D_j$, so $\Delta_j$ is also the set of its nonzero sums. There are $(k_j+e_j)/2$ unordered zero-sum pairs, with $e_j\le 2$ the number of self-inverse points in $D_j$. Hence $|\Delta_j|=(k_j^2-e_j)/2\ge k_j^2/2-1$. Summing the disjoint contributions gives
$$
\sum_{i\ \mathrm{paired}} k_i^2+\tfrac12\sum_{j\ \mathrm{fixed}} k_j^2
\le m-1+\sum_{i\ \mathrm{paired}} k_i+s
\le m-1+k/2+s.
$$
If there are $r$ opposite pairs, Cauchy–Schwarz applied to $k=2\sum_i k_i+\sum_j k_j$ bounds $k^2$ by $4r+2s=2t$ times the left-hand side.

For a nonfixed representative $i$, its difference set of size $k_i(k_i-1)$ pays for all $2(k_i-1)$ points in excess of one per class in $D_i$ and $D_{-i}$. For a fixed class $j$, its difference set has size at least $k_j-1$. This is immediate for $k_j=1$, and for $k_j\ge2$ follows from $(k_j^2-2)/2\ge k_j-1$. Hence $k-t\le m-1$.

The same zero-sum count for the whole group gives $k^2\le 2n$. For fixed $d$ this makes $(k/2+s)/m$ tend to zero, so the squared asymptotic coefficient is at most $2t/d$ when $t$ is fixed, and at most $4/3$ if $t\le 2d/3$ throughout. If the quotient support is admissible, $t^2\le 2d$ implies $t\le 2d/3$ for $d\ge 5$, and gives $t\le2$ for $d=3$. For $d=4$, the orbit $\{1,3\}$ is forbidden because both doubles are 2, so again $t\le2$.

For varying $d,m$, take a subsequence tending to the limsup and pass to a further subsequence on which each factor is fixed or tends to infinity. Fixed $d$ is covered above. If $d$ tends to infinity with $m$ fixed, the bound $k\le t+m-1$ shows $\limsup k/\sqrt{dm}\le \sqrt{2/m}\le 1$. If both factors tend to infinity, then $s\le2$ and the first inequality give $k^2\le 2t(m+1)+tk$, hence $k\le t+\sqrt{2t(m+1)}$. After division by $\sqrt{dm}$ the first term is at most $\sqrt{2/m}$ and the second tends to zero because $t/d\le\sqrt{2/d}$. This proves the varying-factor conclusion. $\square$

This restricts product constructions with sparse support. Quotient classes can have colliding sums even when the original set is admissible. The bound leaves lifts using more than $2d/3$ quotient classes open.

**Corollary.** For $\gcd(3,m)=1$, consider all three quotient classes in $\mathbb Z/3\mathbb Z\times\mathbb Z/m\mathbb Z$. Their fibers have the form $C,B,-B$, respectively, with $C=-C$. The set is admissible exactly when $C$ is admissible, $B$ is ordinary Sidon, the nonzero difference sets of $B$ and $C$ are disjoint, and $C\cap(B+B+B)=\varnothing$.

**Proof.** In class 0 the sums come from $C+C$ and $B-B$. Their internal uniqueness outside zero requires $C$ to be admissible and $B$ to have distinct nonzero ordered differences. The latter is the ordinary Sidon property. Disjointness outside zero is exactly disjointness of the nonzero difference sets, since $C=-C$. In class 1 the sums come from $B+C$ and $-(B+B)$. The first has unique representations because a collision between two different pairs would give a common nonzero difference. The second has unique representations because $B$ is Sidon. Their intersection is empty precisely when $C\cap -(B+B+B)=\varnothing$, or equivalently $C\cap(B+B+B)=\varnothing$. Negation carries the class 1 conditions to class 2. $\square$

In particular, with a full Singer fiber the nonzero differences already exhaust the kernel, so the third class can supply at most one point. Growing excess through all three classes requires finding room for a growing symmetric fiber while also avoiding the triple sumset.

## Theorem 3. Testing one or two multiplicative cosets in prime moduli

Let $p$ be an odd prime and $H\le\mathbb F_p^\times$ a subgroup of even order $h$ with generator $g$. As an additive set, $H$ is admissible exactly when the $h/2$ values
$$
(1+g^i)^h,\qquad 0\le i<h/2,
$$
are distinct. Call the resulting set of values $U$. For $a\notin H$, the set $H\cup aH$ is admissible exactly when the lists for $U$, $a^h U$, and $\{(1+ar)^h:r\in H\}$ together contain $2h$ distinct values. In either test one can adjoin 0 precisely when the sum tags are disjoint from the tags of the occupied multiplicative cosets, $\{1\}$ or $\{1,a^h\}$.

**Proof.** A nonzero sum from $H$ can be written $x(1+r)$ with $r\in H\setminus\{-1\}$. The orbit of unordered pairs $\{x,xr\}$ under multiplication by $H$ has ratio class $\{r,r^{-1}\}$. Each class is represented once by $r=g^i$ for $0\le i<h/2$. For that $r$, distinct $x$ give distinct sums filling $(1+r)H$. Two nonzero field elements give the same coset exactly when their $h$-th powers agree, since the kernel of the power map is $H$. This proves the first test.

Pairs inside $aH$ give the scaled sum cosets. A mixed pair has a distinguished term $x\in H$ and other term $axr$ for a unique $r\in H$. For this $r$, varying $x$ fills $(1+ar)H$ once. These sums are nonzero since $-1\in H$ and $a\notin H$. The second test therefore counts $h/2+h/2+h=2h$ sum cosets associated with different pair classes. Adding 0 creates one sum for every original point and a zero sum, giving the final test. $\square$

These tests cover one or two cosets up to scaling. If the subgroup has odd order, negation must exchange the two cosets of any admissible union. Scaling one coset to $H$ gives $H\cup(-H)$, itself an even-order subgroup. A symmetric quadratic-residue subgroup has $h=(p-1)/2$, so $h^2\le 2(p-1)$ rules it out for $p>9$.

### The witness modulo 305

The maximum witness at $305=5\cdot61$ uses fibers $H,aH,-aH,-H$ over the four nonzero classes of $\mathbb Z/5\mathbb Z$, where $H=\langle 9\rangle$ has order 5 in $\mathbb F_{61}^\times$ and $a=16$. It also uses the field coordinate zero in classes $0,2,3$. The computation in `crt5.py` tests this form for any odd prime $p\ne5$, any odd $h\ge3$ dividing $p-1$, and all choices of $aH$. It tries all six admissible symmetric subsets $T$ of $\mathbb Z/5\mathbb Z$ for the points with zero field coordinate. These are the empty set, $\{0\}$, and one opposite pair with or without 0. A set with both opposite pairs gives the collision $1+1=3+4$ modulo 5.

Theorem 3's proof gives an exact test in each fixed quotient sum class. For fibers $xH,yH$ in different classes, the nonzero field sums for ratio $r\in H$ fill $(x+yr)H$ once. If $x+yr=0$, the $h$ different pairs all give the same point, which is allowed precisely when the quotient sum class is zero. Within a single fiber, ratios are taken up to inversion, including ratio 1. Since $h$ is odd, every such field sum is nonzero. Distinct contributions in one quotient sum class must have different tags. Each extra zero-coordinate point from $T$ contributes the tags of each nonzero fiber, shifted by its quotient coordinate. These shifts must avoid previous tags and each other in the arrival class. Pairs entirely in $T$ use only the zero field coordinate, and their validity was checked in $\mathbb Z/5\mathbb Z$. Thus the tests account for every unordered pair, including doubles and the zero exception.

The subgroup scan is finite at each cutoff because admissibility requires $(4h)^2\le 10p-2$ for the base set without vertical points, and exceeding the baseline with at most three extra points requires $20p<3(4h+3)^2$. After these bounds the program checks the exact counting and baseline conditions for each size. The normalization $H$ in the first fiber loses no cases when comparing scaled cosets of the same subgroup in each fiber, since multiplication of the field coordinate by a unit is an automorphism.

## Exact enumeration of cyclic maxima

The solver in `search.cpp` indexes the negation orbits by their least nonnegative representatives. Each orbit contributes all its internal unordered pairs, and each two distinct orbits contribute all pairs using one point from each. It rejects any contribution with a repeated nonzero residue. Each valid contribution is invariant under negation, so two contributions share a nonzero residue precisely when their sets of folded residues $\min(x,n-x)$ intersect. This includes the self-inverse residue of an even modulus.

At each node the used mask is the union of the contributions of the chosen orbits. Each candidate stores all the contributions it would add, including its own internal one. All candidates are individually compatible with the current prefix. Inserting $x$ adds its mask to the used mask. A later candidate $y$ remains compatible if its old mask avoids the mask just added and the new two-orbit contribution for $x,y$ is valid and disjoint from both the updated used mask and the old mask for $y$. Adding this new contribution to the candidate mask proves the invariant by induction. Recursing through suffixes enumerates the surviving subsets in increasing order.

The solver tries all configurations of the singleton orbits. Given $s$ singletons, the total number of nonzero unordered sums at size $k$ is $(k^2-s)/2$, which gives the counting cutoff. Twice the number of remaining candidates bounds the possible increase at each node.

### Multiplier symmetry

Multiplication by a unit preserves validity and fixes the singleton orbits. Among the nonsingleton orbits in an admissible set, choose one of smallest $g=\gcd(x,n)$. A unit sends it to the orbit represented by $g$. Indeed $x/g$ is a unit modulo $n/g$, and its inverse lifts to a unit modulo $n$. To lift, extend the desired residue at each prime dividing $n/g$ to the corresponding prime power of $n$. At primes dividing only $n$, use the residue 1 and combine by the Chinese remainder theorem. Thus the solver tries each anchor $g$ dividing $n$ and keeps only nonsingleton orbits with gcd at least $g$. Configurations with zero or one nonsingleton orbit are recorded directly.

For two distinct orbits, define their score to be the least representative to which either can be sent by a unit taking the other to the anchor. If neither can reach the anchor, use an out-of-range score. This score is symmetric and invariant under a common unit multiplier. For a set with at least two nonsingleton orbits, normalize it to attain its smallest pair score $b$. The normalized set contains the anchor and an orbit $b$. Every other nonsingleton orbit has representative at least $b$, since the identity multiplier could use the anchor to give its representative as a score upper bound. All its pairs have scores at least $b$. The algorithm tries $b$ after the anchor with score exactly $b$ and tests every further pair against that minimum. This normalization guarantees that some representative of every admissible set survives. Units up to sign suffice because the indices themselves are negation orbits.

## Reproduction

Run from this directory with G++ and Python 3.9 or newer. The accepted table and unordered-sum checker one directory up are inputs.

~~~sh
g++ -O3 -march=native -std=c++17 -Wall -Wextra -Wconversion search.cpp -o /tmp/erdos864-cyclic-search
/tmp/erdos864-cyclic-search 1 337 > /tmp/erdos864-cyclic.log
cmp /tmp/erdos864-cyclic.log cyclic.log
python3 subgroups.py 10000000 > /tmp/erdos864-subgroups.log
cmp /tmp/erdos864-subgroups.log subgroups.log
python3 crt5.py 10000000 > /tmp/erdos864-crt5.log
cmp /tmp/erdos864-crt5.log crt5.log
python3 analyze.py
~~~

Each cyclic row gives the modulus, exact maximum, and one sorted witness. The analyzer checks every witness by direct unordered sums, symmetry and uniqueness after unrolling. It compares the first 150 maxima with the earlier exact solver. The subgroup search enumerates even $h$ dividing $p-1$, subject to the integer counting and baseline cutoffs $k^2-s\le 2(p-1)$ and $3k^2>4p$, with $k$ the total size and $s\in\{0,1\}$ the zero flag. For two cosets it checks the powers $a=u^j$ of a primitive root $u$ with $1\le j\le\lfloor(p-1)/(2h)\rfloor$. Swapping the cosets and rescaling sends $j$ to $(p-1)/h-j$, which accounts for the other representatives. The analyzer reconstructs and directly checks each logged multiplicative witness. It independently computes all hit sizes through $p=191$ by forming the actual coset elements and checking their unordered sums.

For an additional independent check of the unrestricted maxima, the previous solver can cover $151\le n\le190$ by raising its driver cap within that solver's 192-bit storage and starting the loop at 151. This preserves the original enumeration, which uses neither of the multiplier filters.

~~~sh
sed -e 's/mode == "cyclic" && limit > 150/mode == "cyclic" \&\& limit > 191/' \
    -e 's/for (int n = 1; n <= limit; ++n)/for (int n = 151; n <= limit; ++n)/' \
    ../search.cpp > /tmp/erdos864-cyclic-original.cpp
g++ -O3 -march=native -std=c++17 /tmp/erdos864-cyclic-original.cpp -o /tmp/erdos864-cyclic-original
/tmp/erdos864-cyclic-original cyclic 190 > /tmp/erdos864-cyclic-original.log
python3 analyze.py --independent /tmp/erdos864-cyclic-original.log
~~~

## Computed results

The exact scan of one or two multiplicative cosets, with optional zero, covers the odd primes $p\le 10^7$. The last above-baseline hit for a single coset is at $p=769$, with 32 nonzero points and zero. For two cosets the last is at $p=883$, with 36 points. The scan leaves unions of three or more cosets and larger primes open.

The four-fiber scan for moduli $5p$, with $p\le10^7$, recovered the modulus-305 pattern and found no other prime giving an above-baseline witness of this form. The analyzer directly checks each logged witness and independently exhausts the hit sizes and vertical sets through $p=151$.

The unrestricted table gives exact maxima through $n=337$. Of the 187 new moduli, 185 strictly exceed $2\sqrt{n/3}$. The two exceptions are 331 and 332, both with maximum 21. The largest absolute excess in the new range is about $2.8340$ at $n=305$, with 23 points. The largest normalized size is $18/\sqrt{181}\approx1.3379$, attained by a multiplicative subgroup of order 18.

| Moduli | Strictly above baseline | Mean absolute excess | Mean $d(n)/\sqrt n$ |
| --- | ---: | ---: | ---: |
| 101–150 | 50 / 50 | 1.0058 | 1.2448 |
| 151–200 | 50 / 50 | 1.0759 | 1.2361 |
| 201–250 | 50 / 50 | 0.9292 | 1.2165 |
| 251–300 | 50 / 50 | 0.9606 | 1.2127 |
| 301–337 | 35 / 37 | 0.9468 | 1.2078 |

Least squares on $151\le n\le337$ gives $d(n)-2\sqrt{n/3}\approx1.3260-0.0223\sqrt n$. Fits within individual blocks have slopes of both signs. The absolute excess averages near 1 while the block averages of $d(n)/\sqrt n$ decline. These finite data are consistent with a lower-order gap. Whether the leading coefficient can be increased remains open. The analyzer compares thresholds and ranks the extreme gaps using exact integer arithmetic. The displayed means and fits are descriptive floating-point summaries.

Ten of the 187 selected witnesses have a unit stabilizer larger than $\{1,-1\}$. This counts the chosen witness at each modulus. Among the 62 new moduli divisible by 3, 60 chosen witnesses use all three residue classes. At 47 of these moduli, every maximum must use all three, since its size exceeds both the counting bound for a set inside the kernel and twice the ordinary Sidon counting bound for sets supported on the two opposite classes.

## Verification and runtime

The independently rerun original enumeration agrees through $n=190$. The new solver reproduced all rows through $n=280$ byte for byte on a rerun and passed an undefined-behavior sanitizer run through $n=120$. Both structured scans reproduced their logs byte for byte. The final independent witness checks and statistics are in the workspace log `erdos864-cyclic-followup-verify.log`.

The 25-minute search targeting $281\le n\le380$ timed out while working on $n=338$. Its last completed row was $n=337$. The raw output is in the workspace log `erdos864-cyclic-followup-281-progress.log`.

`scripts/check.sh` passed at the checkout head, completing 9088 jobs. The axiom audit checked 1016 theorems and found no `sorry` among 1152 constants. The output is in `erdos864-cyclic-followup-check.log`. The theorems, corollary and search correctness arguments in this note are paper proofs.
