# The outer-cover certificate at deficit 2/25

For the A1 row of the 24/25 plan, put $m=\sqrt M$, $\tau=2/25$, $s=2400$ and $b=s\tau=192$.
The packed charge table gives a lower bound of **313439.6977** for the normalized seed energy
plus $2b$ times the normalized local score at every centre. The collision argument needs less
than **312236.903**, including the exceptional-triple and finite-host allowances. Lean checks
the nodal inequalities and the strict bound **313000** for all 65 centres. The stored
certificate occupies **36,976 bytes**. [Data](row.json) · [Lean theorem](../../../../ErdosSwarm/Erdos530Gap96/InitialNumbers.lean)

The paper uses five tents, a boundary ramp and a variance bound for this same $(R,s)=(25/2,2400)$.
An exact replay gives its published squared margin **8702.905** on all 3,200 closed cells,
with the minimum in cell 0. The charge table uses the positive-semidefinite inequality of
the accepted $1/32$ row. Both numerical bounds enter the signed-collision argument at the
same half-size $192m$. The analytic port to `exceptional_card_96` is brief A1. [Paper, §§1–5](../../upper-large-deficit/NOTES.md) · [Published-row replay](published.py) · [1/32 proof](../../../../ErdosSwarm/Erdos530Gap103/InitialRow.lean)

## The charge and energy tests

Use host coordinates of width 128. For $T_h(u)=(h-|u|)_+$, form directional weights $w_+$
and $w_-$ by multiplying these tents by the indicated coefficients. Write $W=w_++w_-$.

| $h$ | Forward | Backward |
|---:|---:|---:|
| 128 | 1,024 | 0 |
| 72 | 0 | 832 |
| 16 | 4,096 | 0 |
| 1 | 4,194,304 | 4,194,304 |

Let $D=2^{20}$. Each row holds an integer level $L$ and 130 unsigned 16-bit digits $a_k$,
with physical charges $a_k/D$. The forward and backward tables use 13-bit digits. Digit
zero starts at the least significant bit in all tables. At distance $d$ each score is
$q=\max(0,\lfloor\sqrt{4w_\pm(d)}\rfloor-1)$, with the smaller of the two values used at
zero. For $q>0$, $(q+1)^2\le4w$ implies $q(t+1)\le t(t+1)+w$ for every integer $t\ge0$ by
completing the square. Thus each ordinate is below every line defining the directional
multiplicity score $g(w)=\inf_{t\in\mathbb N}(t+w/(t+1))$.

Write $z_{ij}$ for the forward ordinate at $j-i$ if $j>i$, and the backward ordinate at
$i-j$ otherwise. The integer potential and energy are

$$
P_j=\sum_{k=0}^{129}a_k W(j-k),\qquad E_a=\sum_{j=0}^{129}a_jP_j .
$$

For each $i=0,\ldots,64$, the verifier checks

$$
D L\le P_j+192D z_{ij}\quad(0\le j\le129),\qquad
313000<\frac{46}{25}L-\frac{E_a}{D^2}.
$$

The minimum of the expression on the right is
$33655331274053797/107374182400$, at $i=0$. The generator searches for charges by
integer projected gradient steps at seed mass $23/25$. The verifier recomputes every dot
product directly. Lean reads $P_j$ as digit $j+129$ of a product in base $2^{64}$ and proves
that the digit equals the displayed sum. Every coefficient is at most
$389\cdot65536\cdot8645120<2^{64}$. [Generator](generate.py) · [Verifier](verify.py)

## How A1 uses the margin

Translate the seed and query together by less than one grid unit so that the left-half query
lands at its ceiling $i\le64$. The translated seed lies in $[0,129)$, which explains the
extra endpoint node 129. Between consecutive nodes both the charge potential and each line
$t+w_\pm/(t+1)$ are affine on its side of $i$. The nodal inequality therefore holds on each
entire cell, including both one-sided limits at $i$. This is the interpolation step of the
$1/32$ certificate. [Continuous bridge](../../../../ErdosSwarm/Erdos530Gap103/InitialCertificate.lean)

Give each seed point mass $1/m$ and denote the resulting measure by $\mu$. Write
$E_\mu=\iint W(u-v)\,d\mu(u)\,d\mu(v)$ and let $F_x$ be the unnormalized directional
score at the query. Every $T_h$ is positive semidefinite by the interval-overlap identity.
Expand the energy of the difference between $\mu$ and the grid charges and integrate the
nodal bound. Since $\mu(\mathbb R)\ge23/25$ and $L\ge0$, this gives

$$
E_\mu+2bF_x/m\ \ge\ 2(23/25)L-E_a/D^2\ >\ 313000 .
$$

For the missing positive-difference weight $Q$, the Sidon energy budget gives
$E_\mu+2Q/m^2\le238496+W(0)/m$. Here $238496=\sum_h c_h h^2/128$ with $c_h$ the
sum of the directional coefficients, and $W(0)=8645120$. The seed size is at most $m$
under the host hypothesis. Setting $t=2047$ in the score envelope gives $g_*\le4191<4200$.
For $m\ge10^{14}/\tau^2$, the verifier checks

$$
238496 + W(0)/m + 2b^2 + 2b\cdot4200\tau/10000 < 312236.903 < 313000 .
$$

Subtracting the energy budget yields $bm+Q/(bm)<F_x-4200\tau m/10000$, the pointwise
input to `card_lt_of_collision`. Reflection supplies the other half of the host. These
steps give the paper bridge from the Lean-checked numbers to the desired coefficient
$2s=4800$ for the exceptional set. [Energy budget](../../../../ErdosSwarm/Erdos530Gap103/InitialWeights.lean) · [Phal and Gemini, §§3–4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

## Replay of the published squared margin

`published.py` uses the accepted five-tent row and its rational pointwise functions.
It floors $g_+$, $g_-$ and $p$ at scale $2^{20}$ on the original mesh $1/512$.
Let $n=6400$ and denote the three integer tables by $g_+[k]$, $g_-[k]$ and $p[k]$.
As the centre and the distance each vary over one cell, the witness coordinate ranges
from $v$ to $v+2$ in mesh units. The lower entry for the sum of both boundary ramps is
$B_v=p[v+2]+p[n-v]$ for $0\le v\le n-2$. Thus the lower integer sum for $J$ in cell $i$ is

$$
\sum_{v=i}^{n-2}g_+[v-i+1] B_v + \sum_{v=0}^{i-1}g_-[i-v] B_v .
$$

Two packed polynomial products evaluate these sums for all centres. Each packed digit
has enough bits to hold the largest possible convolution coefficient. Prefix sums give
the lower and upper rectangles for $I$ and the upper rectangles for $I_2$. Substitution
in (6) and (7) checks the positive surplus and squared margin using exact fractions in
each cell. The `--direct` option also compares all 3,200 cross sums with the four original
rectangle products. [Original checker](../../upper-large-deficit/check.py) · [Rational pointwise functions](../../upper-large-deficit/verify_independent.py)

## Reproduction

From the repository root, the Python steps use only the standard library.

```sh
row_dir=experiments/erdos530/plan-96/initial-row
replay_dir=$(mktemp -d)
python3 -IB "$row_dir/generate.py" "$replay_dir/row.json"
cmp "$row_dir/row.json" "$replay_dir/row.json"
python3 -IB "$row_dir/verify.py" "$replay_dir/row.json" --emit-lean "$replay_dir/InitialNumbers.lean"
cmp ErdosSwarm/Erdos530Gap96/InitialNumbers.lean "$replay_dir/InitialNumbers.lean"
python3 -IB "$row_dir/published.py" --direct
scripts/check.sh
lake env lean --profile ErdosSwarm/Erdos530Gap96/InitialNumbers.lean
```

Two generations produced identical bytes, with SHA-256
`d433e4ead42f156f55c659d1a8f5d75365f9198024d5d163fb18559a8f998fde`.
The full Lean source, including literal tables and proofs, occupies 41,289 bytes.
Generation took 1.08 CPU seconds and direct verification of the charge table took 0.20.
The packed replay of the paper took 1.02 CPU seconds, or 4.74 with every direct comparison.
On the supplied Lean toolchain the complete finite module took 4.66 seconds of profiled
type checking and 7.49 seconds wall time with warm imports. The module is imported by
`ErdosSwarm`, so the repository build repeats the kernel check on a fresh build.
