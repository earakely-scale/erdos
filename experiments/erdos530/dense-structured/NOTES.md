# Erdős #530: Sidon extraction from unions of small fibres

Task t-da908c5658, building on t-e21e83f893 and [its extraction note](../dense/NOTES.md). The results below are paper proofs. The finite checks are identified separately. The general constant-factor improvement remains open in this work.

## Setup

Let m = Lq, let π: Z_m → Z_q be reduction, and let H = ker π, of order L. Write F_m(D) for the maximum size of a Sidon set in D ⊆ Z_m. We use the strong convention, including repeated summands. Equivalently, all ordered differences between distinct elements of a Sidon set are distinct.

## 1. Projection and lifting

**Proposition.** Let R be nonempty and let T ⊆ π⁻¹(R) be Sidon. At most L−1 of its ordered differences have zero projection, and at most L have any given nonzero projection. In particular,

- deleting at most ⌊(L−1)/2⌋ elements makes π injective on T;
- |T|(|T|−1) ≤ L|R−R|−1;
- the projected injective subset has at most L ordered representations of each nonzero difference;
- F_m(π⁻¹(R)) ≥ F_q(R).

Indeed, each nonzero difference of T is a distinct member of the fibre of its projected difference. The sum of k(k−1) over the fibre multiplicities k of T bounds the cost of deleting duplicates, since k(k−1) ≥ 2(k−1) for k≥1. Counting all available differences gives the second inequality. Finally, choose one arbitrary lift of each point of a Sidon subset of R. Reduction of a putative sum equality forces the two unordered pairs of quotient points to agree, and injectivity then recovers the lifted pair.

When L=2, every Sidon subset projects injectively, and there is an exact test for lifting any prescribed U ⊆ R. Give u ∈ U its representative in [0,q) and write its lift as u+q e_u with e_u ∈ {0,1}. Let c(u,v)=1 when u<v and 0 otherwise. For two ordered pairs (a,b),(c,d) of distinct elements with the same quotient difference, the lifted differences are distinct if and only if

    e_a + e_b + e_c + e_d = 1 + c(a,b) + c(c,d)  in F₂.

In fact the lifted difference has sheet e_u−e_v−c(u,v), since u−v differs from its representative in [0,q) by −q c(u,v). Thus a quotient difference with more than two representations rules out a lift, and otherwise the displayed linear system is necessary and sufficient. It also constructs lifts by Gaussian elimination.

The order-two difference cap alone is insufficient. In Z_8, U={0,1,2,5} has at most two ordered representations of each nonzero difference. Difference 1, from (1,0),(2,1), requires e_0+e_2=1. Difference 3, from (0,5),(5,2), requires e_0+e_2=0. So no lift is Sidon in Z_16.

## 2. Short quotient intervals

**Theorem.** Let R ⊆ Z_q be arbitrary, let a cyclic interval I of length d in Z_q satisfy 2(d−1)<q, and set D=π⁻¹(R). For any integer 1≤w≤d, if Z_{Lw} has a Sidon set of size b, then any subinterval J ⊆ I of length w gives

    F_m(D) ≥ (|R∩J|/w) b.

In particular, for fixed L=2 and d tending to infinity,

    F_m(D) ≥ (|R∩I|/d − o(1)) √(2d).

For fixed L the same asymptotic bound, with 2 replaced by L, applies when primes p≡1 mod L are available with p(p−1)≤Ld and p(p−1)~Ld. The prime number theorem in arithmetic progressions gives this for each fixed L. For L=2 ordinary PNT suffices.

Translate J to [0,w) using a lift of its starting point. In the full box π⁻¹(J) the elements are x+e q with 0≤x<w and 0≤e<L. Map them bijectively to x+e w in Z_{Lw}. A sum equality in Z_m implies equality of the two x-sums as integers, because their difference is a multiple of q of absolute value at most 2(w−1)<q. It then implies equality of the sheet sums modulo L. Hence the map preserves all sum equalities in the box. Average the intersections of the image of D in this box with all translates of a size-b Sidon set in Z_{Lw}. The density of the image is |R∩J|/w, so a translate attains the claimed size and its preimage is Sidon.

For the asymptotic statement, choose w=p(p−1)/L≤d with p as specified. The loss in |R∩I| from truncating to a subinterval of length w is at most d−w=o(d). Ruzsa's construction gives b=p−1~√(Ld). In the CRT decomposition Z_{p(p−1)} ≅ Z_{p−1} × F_p, it takes (i,g^i) for a generator g of F_p^×. Equality of sums on this graph fixes both the sum and the product of the two field entries, hence recovers their unordered pair as the roots of a monic quadratic. This is the same construction used by Park.

**Matching upper bound for a full interval.** For fixed L, as d→∞ under 2(d−1)<q,

    F_m(π⁻¹(I)) ≤ √(Ld) + O_L(d^(1/4)),
    F_m(π⁻¹(I)) ≥ (1−o(1))√(Ld).

For the upper bound, translate I to [0,d) and let T be a Sidon set in its full preimage. Write k=|T|, and let Y_x count the members with quotient representative in [x,x+h), for x ∈ Z and positive integer h. Then Σ_x Y_x=hk with support of size at most d+h−1. For two distinct members with integer quotient difference j, their ordered pair contributes (h−|j|)_+ to ΣY_x². For j=0 use L−1 from the projection proposition, and for each j≠0 use L. Including the diagonal gives

    Σ Y_x² ≤ hk+(L−1)h+2L Σ_{j=1}^{h−1}(h−j) = hk+Lh²−h.
    k² ≤ (d+h−1)(L+(k−1)/h).

Also k(k−1) ≤ L(2d−1)−1 by the same proposition. Take h=⌈d^(3/4)⌉ to obtain k²≤Ld+O_L(d^(3/4)), giving the upper bound. The preceding theorem with |R∩I|=d proves the lower bound.

**Explicit gain at 4/9.** If L=2 and R itself is an interval of length (4/9+o(1))q, then F_m(D)/√m tends to 2/3. This gives the relative gain κ=1/2 over the density bound for this family in the asymptotic limit. More generally, if R has density at least 2/3 inside some length-(1/2+o(1))q interval with 2(d−1)<q, the theorem gives F_m(D)/√m≥√2/3−o(1), a relative gain of 3√2/4−1 over 4/9. These conclusions hold under any affine change of quotient coordinate with unit slope, since a unit modulo q lifts to a unit modulo Lq (choose the lift to avoid zero modulo the primes dividing L but not q).

## 3. Spread and simultaneous periodicity

**Proposition.** For arbitrary D ⊆ Z_m of density δ, put α_L=|π(D)|/q. If Z_q has a Sidon set of size b, then

    F_m(D) ≥ α_L b.

Translate the Sidon set in Z_q until its intersection with π(D) has size at least α_L b. Lift each point of the intersection to a member of D. These lifts are Sidon by the sum argument in §1. The union π⁻¹(π(D)) of occupied fibres has symmetric difference (α_L−δ)m from D. For L=2 this is the exact distance to the nearest union of fibres, since one must add or delete one point in each singleton fibre. If b~√q, a relative gain κ is certified when α_L exceeds (1+κ)δ√L by a fixed margin. For δ=4/9 and κ≥0 only L=2,3,4,5 can yield a strict constant gain via this bound, because α_L≤1.

For several subgroups H_i, let H_* be the subgroup they generate. There is an H_*-periodic set E with

    |D △ E|/m ≤ 2 Σ_i (α_{|H_i|}−δ).

To see this, write P_i for averaging over H_i and use normalized ℓ¹ norm. Let f=1_D. On a fibre with occupation fraction p, the mean of |f−P_i f| is 2p(1−p), at most 2(1−p) when p>0 and zero when p=0. Thus ‖f−P_i f‖₁≤2(α_{|H_i|}−δ). The operators commute, are ℓ¹ contractions, and their product averages over H_*: each member of H_* occurs equally often as a sum of one member from each H_i. Telescoping gives the same bound with the sum on the right for the product. Round this product on each H_*-fibre to the nearer constant 0 or 1. Its disagreement fraction min(p,1−p) is at most 2p(1−p), which proves the claim. This gives a quantitative stability statement when all occupancy surpluses are small. Failure of the gain test only bounds α_L−δ by approximately δ(√L−1), which does not tend to zero.

**Example separating the tests from a universal dichotomy.** There are sequences of D of density at least 4/9 and at distance (1/9+o(1))m from the nearest H-periodic set for the only nontrivial subgroup of order at most 5. The spread estimate fails to beat 4/9 and the half-width rectangle averaging bound also fails, even after affine changes with unit slope.

Take m=2q with q=t²+t+1 for t=2^(2j+1) and j→∞. Then q is odd and q≡1 mod 3, since t≡2 mod 3. Also t≡2 or 3 mod 5, so 5∤q. Thus the only order among 2 through 5 is 2. The Singer construction in Z_q makes the spread estimate applicable. Independently at each quotient residue, put both points in D with probability 1/3, a singleton with probability 2/9, and neither with probability 4/9. The expected density is 4/9, the occupied fraction is 5/9, and the singleton count is (2/9+o(1))q with high probability. Hence α_2/√2 tends to 5/(9√2)<4/9, and the distance assertion follows from the exact distance formula. The realized density can be raised to 4/9, if necessary, by changing o(q) entries.

For the short-window test, the occupation fraction of the full preimage of any macroscopic affine interval is 4/9+o(1), uniformly. In fact the counts per fibre are independent, lie in [0,2], and have mean 8/9. Hoeffding followed by a union bound over at most q³ choices of length, start and unit slope gives a simultaneous count error O(√(q log q)). For windows of length o(q), the size of any template in Z_{2w} is at most √(2w)+1=o(√m) by counting differences. For macroscopic windows of length at most (q+1)/2, the certified value by translate averaging, divided by √m, is at most (4/9)/√2+o(1); the density adjustment changes this by o(1). The averaging argument for arbitrary D is the same as §2 with |D∩π⁻¹(J)|/(2w) in place of |R∩J|/w. This demonstrates a limitation of the two estimates. It gives no upper bound below 4/9 on the actual normalized maximum.

## 4. Uniform random quotients

**Proposition.** Fix 0<δ<1, and choose R uniformly of size ⌈δq⌉ in Z_q. Put D=π⁻¹(R) and L=2. Along even Ruzsa moduli m=2q=p(p−1), one has F_m(D)≥(δ−o(1))√m for every R. For any predetermined family of e^{o(√m)} Sidon sets in Z_m, with high probability none of their traces on D has size ≥(δ+ε)√m, for any fixed ε>0. This includes affine images of polynomially many templates and all their possible lifts from a polynomially sized family of quotient supports.

The lower bound is ordinary translate averaging of a size-(p−1) Sidon template in Z_m. For the second statement, every ambient Sidon set S projects injectively by §1, so there are |S| independent membership trials in the Bernoulli quotient model with probability θ=⌈δq⌉/q. Conditioning on the total quotient sample size ⌈δq⌉ costs a factor at most q+1: this is a mode of Bin(q,θ), as can be seen by taking ratios of adjacent probabilities. Discard |S|<(δ+ε)√m. For the others, |S|≤√m+1 and so the threshold exceeds θ|S| by at least (ε/2)√m for large m. Hoeffding gives the required e^{−Ω_ε(√m)} probability before conditioning, and the family union bound absorbs both the conditioning and family size factors. For arbitrary lifts of fixed supports, trace sizes depend only on the supports, so count each support once regardless of how many lifts it admits.

The same independent-sampling and conditioning argument over q³ affine windows shows that all macroscopic affine quotient windows have density δ+o(1) with high probability. Thus neither the spread test for H nor the short-window translate-average estimate improves the lower bound for these random R. Whether the actual maximum improves by a fixed factor remains undecided. The parity test gives an exact way to search at order two even when the quotient is not Sidon. The experiment below compares the true maximum with the quotient Sidon maximum at finite q.

## 5. Transfer and scope

Park's affine compression can use any sequence of integer moduli m~3N/4, because the modulus of the affine map is a separate, arbitrarily large prime. The occupancy bound from his proof, applied to every label and then averaged, gives a compressed set D of density at least 4/9−o(1). The lift through the compression preserves Sidon subsets. In particular m=2(t²+t+1) with t prime and t~√(3N/8) is allowed by ordinary PNT. The order-two spread bound is available there via Singer in the quotient. The interval bound itself for L=2 needs no special ambient modulus. As a check of scale, the full-interval family in §2, if it were the compressed output, would give a coefficient tending to (2/3)√(3/4)=1/√3. There is no argument here that affine compression attains this structure or that its output always falls under a gain criterion.

Directly quotienting a spread set in Park's construction gives the very same occupied labels as compression at the smaller modulus when both use the same retained integer interval of length a multiple of m: reducing successively mod m and mod q is reducing mod q. Thus the spread route on its own would need a stronger occupied-label estimate at q~3N/8 than the two-moment bound proved in Park, which yields 4/9−o(1) there. (For lifting via order two the threshold is 4√2/9.) The random-quotient case and a universal dichotomy remain open. The bounds here neither prove an improvement for g(4/9) nor construct sets whose true maxima force equality at 4/9.

Sources read offline: Dohyun Park, *Sidon subsets of finite sets*, integer compression and the prime-indexed template in `paper/main.tex` (Zenodo 10.5281/zenodo.24528338); Alexandre Bailleul and Robin Riblet, arXiv:2605.03181, compression and the Singer covering lemma. A broader literature search for periodic dense-set extraction and for the lifting criterion was unavailable.

## 6. Finite verification

Run from this directory:

```sh
python3 check_lifts.py
gcc -O2 ../dense/maxsidon.c -o /tmp/erdos530-structured-maxsidon
python3 -B random_quotients.py /tmp/erdos530-structured-maxsidon
```

The first check exhaustively compares the parity criterion with explicit lifts for every quotient support with 1≤q≤10 and checks short-box sum preservation on a finite range. The second reuses the accepted branch-and-bound solver, verifies each reported witness, and prints exact maxima on fixed-seed random quotients. The finite samples do not settle a limiting constant.

Observed ranges across four uniform quotients of each size, always with density exactly 4/9:

| q | Maximum in R ⊆ Z_q | Maximum in π⁻¹(R) ⊆ Z_{2q} |
|---:|---:|---:|
| 18 | 4 | 5–6 |
| 27 | 5 | 7 |
| 36 | 6 | 8 |
| 45 | 6 | 9 |
| 54 | 7 | 9 |

All 20 samples gain at least one point over arbitrary lifts of quotient Sidon sets. The observed normalized maxima in the ambient group range from 5/6 to 1, with both endpoints attained at q = 18. The group sizes are too small to distinguish a constant gain over 4/9 from finite-size effects.
