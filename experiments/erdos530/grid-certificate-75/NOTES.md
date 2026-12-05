# A compact certificate for the 74/75 coupled-shift grid

For the published $R=32$ allocation, the 513-node quadratic form in `GridLower` has the following uniform lower bound for every nonnegative mass vector of total at least $31-10^{-5}$, every admissible outsider and every grid isometry.

$$
u^TGu+2Z^Tu \ge
\frac{1718207086456169}{53687091200000}
>32.00410094>32.002.
$$

**Exact computation.** The verifier checked 131,841 pairs $(i,l)$ and the 513 reflected placements at full overlap. The certificate uses 490 witnesses, 7,348 blocks and 265,754 bytes. Three standalone replays took 1.64, 1.63 and 1.64 seconds. The projected Lean kernel time is about 30 minutes using the plan’s calibration, within the one-hour target. [Certificate](row.json) · [Exact verifier](verify.py) · [Allocation table](../upper-smaller-k3/allocations-32.json)

**Lean proof.** The theorem `gridLower_alloc32` gives the strict bound $32+2/1000$ for every admissible placement and real mass vector. Lean checks the compact witnesses at this threshold, applies the seven-box inequality below, and averages the two numberings at full overlap. This supplies the finite grid input to the coupled-shift refinement of the Phal–Gemini container argument. [Grid bound](../../../ErdosSwarm/Erdos530Gap75/GridLower.lean) · [Coupled-shift cover, §§2–3](../upper-smaller-k3/NOTES.md) · [Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

## The witness inequality

Put $J=\{0,\ldots,512\}$, $G_{jk}=W((j-k)/16)$ and $s=6997/1000$. For each $h=1,\ldots,7$ let $B_h(r,j)=1_{j\le r<j+16h}$, with $0\le r<512+16h$. Two columns overlap in $(16h-|j-k|)_+$ rows. The narrow tent in $W$ gives $4$ on the diagonal, so the seven broad tents give the positive semidefinite matrix

$$
M=G-4I=\sum_{h=1}^7\gamma_h B_h^TB_h,\qquad
\gamma_h=\frac{c_h}{1600h^2},\qquad c=(4,2,7,10,5,37,10).
$$

Store one vector $v$ per witness and use $B_hv$ for each of its seven box vectors. For $u\ge0$ of total mass at least $A=3099999/100000$ and $\lambda>0$,

$$
u^TGu+2Z^Tu \ge
2A\lambda-v^TMv-\frac14\sum_{j\in J}
       \bigl(\lambda-(Mv)_j-Z_j\bigr)_+^2. \tag{1}
$$

Indeed, $(u-v)^TM(u-v)\ge0$ gives $u^TMu\ge2u^TMv-v^TMv$. Take out $2\lambda\sum_j u_j\ge2\lambda A$. The remaining term at $j$ is $4u_j^2-2t u_j$ with $t=\lambda-(Mv)_j-Z_j$. For $t\le0$ it is nonnegative. For $t>0$ it equals $(2u_j-t/2)^2-t^2/4$. Summing proves (1). This specialization lets the checker recover all seven box vectors from 65 integers. [One-box predecessor](../grid-certificate-78/NOTES.md)

## File format and integer test

All indices are zero-based. The certificate has two fields.

- `witnesses[w] = [L, bins]`. The positive integer $L$ gives $\lambda=L/U$, with $U=65536$. The 65 integers in `bins` give $v_j=\mathrm{bins}[\lfloor j/8\rfloor]/4096$. The final bin holds only $j=512$.
- `rows[e]` lists the blocks for entry $e$ of the allocation table, in file order. A block `[a,b,c,d,w]` uses witness $w$ on the pairs $a\le i\le b$, $c\le k=l-i\le d$, intersected with the entry’s inclusive overlap interval $l_{\min}\le l\le l_{\max}$. Thus $k$ is the distance to the other end of the overlap. The verifier checks disjointness and complete coverage for each $i$.

Let $D=1600\operatorname{lcm}(1^2,\ldots,7^2)=282240000$ and $K_t=D\,W(t/16)$. Every $K_t$ is integral and $K_t=0$ for $|t|>111$. Compute once for each witness

$$
X_j=(L-\lfloor U(Mv)_j\rfloor)_+,\qquad
Q=\lceil4U^2 v^TMv\rceil.
$$

The generator uses integer convolution. The verifier uses second differences of $F(q)=\sum_j(q-j)_+\,4096v_j$ to recover the same broad potential. For each span $m=16h$, $F(j+m)+F(j-m)-2F(j)$ is the mass vector convolved with $(m-|t|)_+$ in these integer units.

On a block keep the common offsets $T=[-111,111]\cap[-a,512-b]\cap\mathbb Z$ and let $Y_t=\min_{a\le i\le b}X_{i+t}$. The next section computes integers $0\le z_t\le UZ_{i+t}$ for every placement in the block. For $x,z\ge0$, the saving $S(x,z)=x^2-(x-z)_+^2$ increases in both arguments. Its two pieces are $x^2$ for $x\le z$ and $2xz-z^2$ for $x\ge z$. Rounding the potential down enlarges the residual in (1). For each placement the indices $i+t$ are distinct, and all omitted offsets have nonnegative saving because $Z_j\ge0$. Consequently the penalty in (1), before multiplication by $1/4$, is at most

$$
U^{-2}\left(\sum_{j\in J}X_j^2-\sum_{t\in T}S(Y_t,z_t)\right).
$$

The verifier compares the resulting numerator

$$
8\cdot3099999\,U L
 -100000\left(Q+\sum_j X_j^2-\sum_{t\in T}S(Y_t,z_t)\right)
$$

against $32.002$ times $4\cdot100000\,U^2$, using integer arithmetic. All bounds clear even $32.004$. The least occurs in allocation row 37 ($225\le l\le240$), block 140, with $144\le i\le145$, $80\le k\le96$ and witness 223.

## Shares for a whole block

In overlap-end numbering, $H_l(i,j)=1$ for $j>l$. Otherwise, at signed offset $t=j-i$, the exact numerator in units of $1/(2H)$ is
$H+p_l(i,t)-p_l(l-j,t)$, where $H=16384$ and $p_l=H P_l$. Thus $Z_j=s W(t/16) H_l(i,j)$. The bands start at $|t|=0,12,24,40,56,80$. Within each band the first row is for $t\le0$ and the second for $t>0$. Every interpolated height is the floor of the linear interpolation of the **integer** ordinates. [Definition of the shares and table](../upper-smaller-k3/NOTES.md)

For a knot entry the cover takes the minimum first height for coordinates $[a,b]$ and the maximum subtracted height for $[c-t,d-t]$. It clips to the tabulated domain. In a radius entry, write the coordinates of a node as its two distances $x,y$ from the overlap endpoints. Since $l\ge2r$, the first profile applies at $x<r$, the second at $y<r$, and the common ordinate applies when both distances reach $r$. In each band the stored row contains the first profile’s ordinates before $r$, the second profile’s ordinates before $r$, then their common endpoint. The knot spacing is eight.

For the outsider the two distance intervals are $[a,b],[c,d]$. For its partner they are $[c-t,d-t],[a+t,b+t]$. Take extrema over each possible endpoint piece, clipping the arguments to $[0,r]$, and include the common ordinate whenever both intervals can reach $r$. This bounds all feasible heights even if some combinations of endpoints lie outside the block. If $t>d$, every seed node at this offset is exterior and the coefficient is $2H$. Otherwise $H$ plus the minimum first height minus the maximum partner height is a lower numerator $m_t$. It also bounds the exterior cases because $m_t\le2H$. All such numerators are nonnegative. The checker uses

$$
z_t=\left\lfloor\frac{U\,6997\,K_t m_t}{1000D\,2H}\right\rfloor
   =\left\lfloor\frac{2\cdot6997\,K_t m_t}{1000D}\right\rfloor .
$$

For isometries with overlap at the right end, reflecting both indices brings them to the checked numbering. Reflection preserves mass and $G$. At $l=512$ the Lean plan uses the average of the forward and reflected shares. The map $(i,j,u)\mapsto(512-i,512-j,u_{512-\cdot})$ gives the same uniform lower bound for the second orientation. Averaging the two inequalities gives (1)’s certified lower bound for the plan’s actual score. The replay checks that each full-overlap center occurs in both numberings. [Grid and full-overlap convention](../../../ErdosSwarm/Erdos530Gap75/Data.lean)

## Reproduction and kernel estimate

Run from this directory. The exact replay reads only the certificate and the published allocation table and uses the Python standard library. Generation uses NumPy, SciPy and the published projected-gradient solver. It bisects failing rectangles, fits binned mass vectors, then rechecks candidate witnesses across rows and greedily reuses those covering the most blocks. The independent audit uses NumPy and the original verifier. [Generator](generate.py) · [Audit](crosscheck.py) · [Original verifier](../upper-smaller-k3/verify_k3.py)

~~~sh
python3 -IB verify.py
OPENBLAS_NUM_THREADS=1 python3 -IB generate.py /tmp/grid75-row.json
cmp /tmp/grid75-row.json row.json
OPENBLAS_NUM_THREADS=1 python3 -IB crosscheck.py
python3 -IB benchmark.py
~~~

Two generations agreed byte for byte. The certificate’s SHA-256 is `eb8971c100e2150fa58c0afb2360dd8c347df14ff13acd1105df90f3c63c1821`. The existing allocation table contributes another 60,369 bytes, bringing the two replay inputs to 326,123 bytes.

On Python 3.12.3, the audit agreed with `verify_k3.Table.P` on all 1,582,092 combinations of center, overlap and signed band. It checked every band boundary and all 26,165,760 retained score terms against their individual placements, all 263,169 averaged full-overlap shares, and the costs and potentials of all 490 witnesses against the independent dense kernel matrix. The verifier rejected a witness with its positive level changed to one and a certificate with its last block removed.

Five interleaved single-core replays with inputs in memory gave the following measurements. The former 77/78 checker spent 64 kernel CPU seconds on its 113 entries. Applying that ratio to this replay projects 4.45 minutes. The plan’s more conservative calibrations give about 30 minutes. These estimates assume that the Lean checker shares each witness’s broad potential and caches the interval extrema, as the timed replay does. [Timing script](benchmark.py) · [77/78 kernel measurements](../grid-certificate-78/NOTES.md) · [102/103 reference measurements](../grid-certificate-78/run.log)

| Calibration | Python CPU median | Estimated kernel minutes using medians | Using slowest new / fastest reference |
| --- | ---: | ---: | ---: |
| New 74/75 replay | 1.6096 s | | |
| 77/78, measured 64 s | 0.3857 s | 4.45 | 4.53 |
| 77/78, plan estimate 7.208 min | 0.3857 s | 30.08 | 30.58 |
| 102/103, plan reference 40 min | 2.1519 s | 29.92 | 30.31 |

The 265,754-byte certificate fits the 1 MB data budget. The Lean replay is split into separately compiled files as described below.

## Lean data and geometric coverage

The Lean data store each witness once, with the mass at bin zero in the least significant 16 bits. Rectangles sharing a witness and an allocation row form a batch. The 7,348 rectangles occupy 50 shards, each with at most 192 rectangles. After building the library, run the following commands in this directory to reproduce the source files and to compare the compiled data with `row.json`. The readback compares the interval, bounds, level and all 65 mass bins of every rectangle. [Emitter](gen_shards.py) · [Lean readback](DumpShards.lean)

~~~sh
python3 -IB gen_shards.py --verify
python3 -IB gen_shards.py --check-lean
~~~

The kernel checks geometric coverage separately in each of the 48 published allocation rows. Bit $513i+k$ represents centre $i$ at overlap $l=i+k$. Intersecting the union of the rectangle masks with the required diagonal strip gives the strip itself. The theorem `grid_cells75` recovers a containing rectangle and its witness batch for every $0\le i\le l\le512$. At full overlap, `grid_cells75_full` supplies rectangles for both $i$ and $512-i$. [Mask proof](../../../ErdosSwarm/Erdos530Gap75/GridCoverage.lean) · [Coverage theorems](../../../ErdosSwarm/Erdos530Gap75/GridCells.lean)

The checker receives a packed left profile for each allocation row and a packed right profile for each radius row. Within one profile, the ordinate at signed band $s$ and position $x$ is the 16-bit digit at $s(\mathrm{last}+1)+x$. Here $\mathrm{last}$ is the last knot or the radius. The 23 profile files certify all 70,092 ordinates against `Alloc32Row.profile` in the Lean kernel. A knot row passes zero as its unused right profile. The theorem `grid_inputs75` locates each placement in the five-integer block list of a shard, including the local witness index. [Packed profile specification](../../../ErdosSwarm/Erdos530Gap75/GridProfiles.lean) · [Checker input lists](../../../ErdosSwarm/Erdos530Gap75/GridData75/Format.lean)

The numerical proofs in `K00.lean` through `K49.lean` apply `decide +kernel` to each of the 71 parts. To run them from the repository root, use `lake build ErdosSwarm.Erdos530Gap75.GridData75.Passed`. Lake saves each completed file so an interrupted build can resume. On the two-CPU worker, Lake reported 3.2 to 69 seconds of elapsed build time per numerical file, with a median of 20.5 seconds while jobs ran concurrently. The theorem `all_rows_passed` combines the part proofs. The theorem `grid_blocks75` then gives a witness satisfying `BlockOK75` on a rectangle containing each placement. [Numerical test](../../../ErdosSwarm/Erdos530Gap75/GridData75/CheckPart.lean) · [All parts](../../../ErdosSwarm/Erdos530Gap75/GridData75/Passed.lean) · [Witness for each placement](../../../ErdosSwarm/Erdos530Gap75/GridBlocks.lean)

From the repository root, `scripts/check.sh` builds the grid theorem and audits its axioms. The following command checks the public existential and its concrete witness through `import ErdosSwarm`. It also checks both full-overlap numberings and shows that deleting a batch breaks coverage and lowering a witness level breaks its numerical certificate. [Public examples](CheckGridLower.lean)

~~~sh
lake env lean experiments/erdos530/grid-certificate-75/CheckGridLower.lean
~~~
