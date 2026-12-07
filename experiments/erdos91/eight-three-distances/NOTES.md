# Eight planar points determine at least four distances

**Theorem.** Every set of eight distinct points in the Euclidean plane determines at least four positive distances. The same conclusion holds for any larger set by taking an eight-point subset.

This is the lower bound needed by the eight- and nine-point variants of Erdős #91. Erdős and Fishburn proved the sharp maximum of seven points for three distances and identified the regular heptagon and the regular hexagon with its center as the two extremizers. Their Theorem 1 appears on p. 116 of *Maximum planar sets that determine k distances*, Discrete Mathematics 160 (1996), 115–125. [Original paper](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Erdos2.pdf#page=2)

The proof here gives a geometric reduction on paper and a computer-assisted exclusion with exact integer polynomial certificates. The accepted six-point lower bound uses a related planar Gram identity. The seven-point witnesses already have Lean proofs. Lean verifies the eight-point bound in `ErdosSwarm.Erdos91.four_le_distinctDistances`. [Two-distance proof](../../../ErdosSwarm/Erdos91TwoDistances.lean) · [Seven-point witnesses](../../../ErdosSwarm/Erdos91Seven.lean) · [Eight-point proof](../../../ErdosSwarm/Erdos91Eight.lean) · [Certificate replay](../../../ErdosSwarm/Erdos91NoFiveProfiles.lean)

## Reduction to five profiles

Suppose eight points have at most three positive distances. Fix a point $O$. Among its seven neighbors, at least three are at the same distance from it. At most one pair among those three can be antipodal about $O$, since the antipode of a point is unique. Choose two distinct, non-antipodal neighbors $U,V$. Translate and rescale so $O=0$ and $|U|=|V|=1$. Their squared separation $s=|U-V|^2$ satisfies $0<s<4$.

The set $L$ of distinct squared distances now contains 1. Write it as $\{1\}$, $\{1,x\}$, or $\{1,x,y\}$, with distinct positive entries in each list. If the original labels satisfy $x=y=1$, the first list applies. If $x=y\ne1$, $y=1\ne x$, or $x=1\ne y$, the second list applies, naming the remaining value $x$. With three distinct entries, swapping $x$ and $y$ when necessary puts the base $s$ at either 1 or $x$.

Use the orthogonal axes $U+V$ and $U-V$. In these coordinates $U=(\alpha,\beta)$ and $V=(\alpha,-\beta)$, where $4\alpha^2=4-s$ and $4\beta^2=s$. For a further point $Q=(a,b)$ record the profile

$$
(r,h,j)=(|Q|^2,|Q-U|^2,|Q-V|^2)\in L^3.
$$

Subtracting squared lengths gives $2Q\cdot U=1+r-h$ and $2Q\cdot V=1+r-j$. Consequently

$$
A=2+2r-h-j=4\alpha a,\qquad B=j-h=4\beta b.
$$

Both coefficients are nonzero, so a profile determines at most one point. Define

$$
\Phi_s(A,B;e)=sA^2+(4-s)B^2-4s(4-s)e.
$$

The equation $|Q|^2=r$ gives $\Phi_s(A,B;r)=0$. For two profiles $i,j$, the equation $|Q_i-Q_j|^2=e$ gives $\Phi_s(A_i-A_j,B_i-B_j;e)=0$. Thus the five remaining points must have distinct profiles satisfying one equation per vertex and one per pair,

$$
N_i=\Phi_s(A_i,B_i;r_i)=0,\qquad
E_{ij}=\prod_{e\in L}\Phi_s(A_i-A_j,B_i-B_j;e)=0.
$$

All inputs lie in $\mathbb Z[x,y]$. The search covers every five-element subset of $L^3$, including the profile of the third neighbor at unit distance.

## The finite exclusion

A profile $(i,j,h)$ of label indices has index $k^2i+kj+h$ for $k=|L|$. The generator tries a set when all its immediate proper subsets have survived. Each cell gives the number tested and the number kept for extension.

| Distinct labels | Base | 1 profile | 2 profiles | 3 profiles | 4 profiles | 5 profiles |
|---|---|---:|---:|---:|---:|---:|
| 1 | 1 | 1 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| 2 | 1 | 8 / 7 | 21 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| 2 | $x$ | 8 / 8 | 28 / 1 | 0 / 0 | 0 / 0 | 0 / 0 |
| 3 | 1 | 27 / 26 | 325 / 93 | 96 / 60 | 8 / 8 | 0 / 0 |
| 3 | $x$ | 27 / 27 | 351 / 100 | 92 / 35 | 3 / 3 | 0 / 0 |

The independent checker enumerates **all** $\binom{27}{5}=80{,}730$ five-profile sets in each three-label case and all $\binom{8}{5}=56$ in each two-label case. Every one contains a certified contradiction on at most three profiles. With one label there is only one profile. This rules out the five distinct profiles supplied by the reduction and proves the theorem.

## Checking the arithmetic

`certificate.json` contains 627 refutations and 17,166 arithmetic steps in 473,513 bytes. Each record specifies the profile indices, the steps and the index of the final constant 1. The inputs occupy consecutive indices starting at zero. They consist of the vertex equations in profile order, followed by the pair products in lexicographic order of the index pairs. Each nonzero polynomial is normalized by dividing its coefficients by their gcd and making its lexicographic leading coefficient positive, with $x$ before $y$. Zero stays zero.

- `["add",i,a,u,v,j,b,w,z]` appends the normalized polynomial $a x^u y^v P_i+b x^w y^z P_j$.
- `["div",i,h]` appends the normalized exact quotient of $P_i$ by allowed factor number $h$, starting at zero. The ordered list starts empty, gains $x,x-1$ for $k\ge2$, gains $y,y-1,x-y$ for $k=3$, and gains $x-4$ when $s=x$.

All allowed factors are nonzero in their parameter case. By induction, every recorded polynomial vanishes at a putative realization. The last equals 1, a contradiction. This reasoning applies to components of every dimension. For example, the two profiles $(x,1,x)$ and $(x,x,1)$ with mutual squared distance 1 pass the pair check for $s=x=(3+\sqrt5)/2$ and arbitrary $y>0$ distinct from 1 and $x$. The verifier checks that their three determinants are divisible by $x^2-3x+1$ as identities in both variables.

`search.py` and `integer_polys.py` generate the traces by integer elimination. The independent `verify.py` reconstructs the inputs from the doubled Gram matrix of $U,V,W$, where $W=Q_i$ for a vertex or $W=Q_i-Q_j$ for a pair. Its rows are $(2,2-s,c)$, $(2-s,2,d)$, and $(c,d,2e)$, where $c=2U\cdot W$, $d=2V\cdot W$ and $e=|W|^2$. Its determinant vanishes in the plane. Multiplying the determinant by $-2$ gives $\Phi_s(c+d,c-d;e)$, so primitive normalization agrees for both constructions. The verifier checks the arithmetic in $\mathbb Z[x,y]$, exact divisibility, the final constant, and coverage of the five-profile sets.

## Seven-point controls

The wheel has squared distances $1,3,4$. With $O$ its center, consecutive vertices on the hexagon give the four remaining profile indices $1,3,5,7$. Vertices two steps apart give $0,2,4,6$ when $s=x=3$. The generator uses triangular-lattice coordinates and the verifier uses cyclic separations on the hexagon.

For the regular heptagon let $\zeta=e^{2\pi i/7}$ and $T=\zeta+\zeta^{-1}$. Its three squared chord lengths, divided by the squared side, are $1,2+T,(1+T)^2$, from the squared moduli of $1,1+\zeta,1+\zeta+\zeta^2$. The geometric-series identity gives $T^3+T^2-2T-1=0$, and $1<T<2$. Anchoring at a vertex and its two neighbors gives $s=x$ and profiles $11,15,23,25$. Both scripts verify the point equations and the specified pair lengths exactly modulo the cubic.

Varying the ordered anchors and the two free labels in these actual configurations realizes all eleven surviving four-profile sets. The wheel realizes eight at $s=1$ and two at $s=x$. The heptagon realizes the remaining one at $s=x$.

## Reproduction

Run the following in this folder with Python 3 and SymPy available for the independent verifier. The generator uses the standard library. Its default command regenerates the certificate and compares every byte to the stored file. The recorded runs used Python 3.12.3 and SymPy 1.12.

```sh
python3 -B search.py
python3 -B verify.py
```

On this machine the search took 15.5 seconds and the replay took 7.6 seconds. To emit a new copy of the certificate use `python3 -B search.py --write`. From the repository root, `scripts/check.sh` runs the existing Lean build and axiom audit. [Search output](search.log) · [Independent replay output](verify.log)
