# A compact certificate for the 77/78 grid

For the §2 grid of the $R=32$ cover, every nonnegative mass vector of mass at least $31-10^{-5}$, every host center and every admissible peak satisfy

$$
u^TGu+2Z^Tu\ \ge\
\frac{1087742016903487319}{33973862400000000}
>32.01702544>32+\frac{15}{1000}.
$$

Here $Z_j=(7999/1000)\,\mathrm{nodeScore}(i,\mathrm{peak},j)$. The rational lower bound is the least of 2,791 **integer-checked interval bounds**. It occurs at centers $121$ through $132$, rightward orientation, inward peak distances $104$ through $113$. The data occupy 92,312 bytes. The Lean proof of `grid_lower` is a later brief. The endpoint score, grid kernel and mass in this computation are those of the accepted rounding proof and the plan. [Rounding.lean](../../../ErdosSwarm/Erdos530Gap78/Rounding.lean) · [Plan.lean](../../../ErdosSwarm/Erdos530Gap78/Plan.lean) · [Cover proof, §2](../upper-smaller-k2/NOTES.md)

## One box witness for many peaks

Write $j=0,\ldots,768$, and put $B_{vj}=1_{j\le v<j+120}$ for $0\le v<888$. Two length-120 boxes overlap in $(120-|j-k|)_+$ rows. Thus

$$
G=\gamma B^TB+dI,\qquad \gamma=7/6000,\quad d=43200/6000.
$$

Fix a real box vector $h$ and a positive level $\ell$. For $u\ge0$ of mass at least $A=31-10^{-5}$,

$$
u^TGu+2Z^Tu\ \ge\
2A\ell-\gamma\|h\|^2-\frac1d\sum_j
       (\ell-\gamma(B^Th)_j-Z_j)_+^2. \tag{1}
$$

Indeed, expand $\gamma\|Bu-h\|^2\ge0$. After taking out $2\ell\sum_j u_j$, the remaining term at $j$ has the form $d u_j^2-2v_j u_j$. For $v_j\le0$ this is nonnegative. For $v_j>0$ it is at least $-v_j^2/d$ by completing the square. This proves (1). The broad term $B^Th$ and its cost are computed once per witness. A peak changes only the positive parts at offsets with nonzero kernel weight.

Formula (1) also gives an ordinary supporting plane in the sense of (3) of the cover proof. Let $F$ be the vertical concatenation of $\sqrt\gamma B$ and $\sqrt d I$, and put

$$
w=\left(\sqrt\gamma h,\;(\ell\mathbf1-\gamma B^Th-Z)_+/\sqrt d\right).
$$

Then $F^Tw+Z\ge\ell\mathbf1$. The matrix $G=F^TF$ is invertible since $d>0$. For $a=G^{-1}F^Tw$ we have $Ga+Z\ge\ell\mathbf1$ and $\|w\|^2-a^TGa=\|w-Fa\|^2\ge0$. These are precisely the level and energy inequalities needed in (3). A Lean bridge can apply (1) directly using the two squared-norm inequalities. [Original supporting plane and box factorization](../upper-smaller-k2/VERIFY.md)

## Integer test

The 111 stored integers $H_v$ define $h_k=H_{\lfloor k/8\rfloor}/C$, with $C=1024$. Put $T=6000C$ and $\ell=L/T$ for the stored positive integer $L$. Define

$$
X_j=\left(L-7\sum_{k=j}^{j+119}H_{\lfloor k/8\rfloor}\right)_+,\qquad
E=8\sum_{v=0}^{110} H_v^2.
$$

All scores are nonnegative. Thus the positive part in (1) is $(X_j-TZ_j)_+/T$. For a center interval $[a,b]$ keep only the offsets

$$
\mathcal T=[-119,119]\cap[-a,768-b]\cap\mathbb Z,\qquad
Y_t=\min_{a\le i\le b}X_{i+t}.
$$

Suppose a block of peaks gives a nonnegative lower bound $z_t\le T Z_{i+t}$ throughout the block. The saving $S(x,z)=x^2-(x-z)_+^2$ is increasing in both nonnegative arguments. For $x\le z$ it equals $x^2$, and for $x\ge z$ it equals $2xz-z^2$. For each center the nodes $i+t$ are distinct and in the host. At all other nodes the saving is nonnegative. Consequently

$$
\sum_j(X_j-TZ_j)_+^2\ \le\
P=\sum_j X_j^2-\sum_{t\in\mathcal T}\bigl(Y_t^2-(Y_t-z_t)_+^2\bigr). \tag{2}
$$

This accounts for the host boundary even when some centers in a group have additional offsets. With $A_n=3099999$, $A_d=100000$ and $D=A_d\,6000\cdot43200 C^2$, the certified lower bound in (1) is

$$
\frac{2A_n L\cdot43200 C-A_d(7\cdot43200 E+P)}{D}. \tag{3}
$$

In particular, the strict comparison with $32015/1000$ can use natural numbers by moving the subtracted term to the other side.

### Peak intervals, far peaks and reflection

Let $\sigma=1$ for a rightward peak and $-1$ for a leftward peak. For an admissible peak at $k$, write $p=\sigma(i-k)\ge0$. At $j=i+t$ the inward coordinate is $r=p+\sigma t$. Write $e(r)$ for 12000 times the left profile at $\max(0,r-2)/24$. Its values decrease from 12000 to zero, with $e(r)=0$ for $r\ge98$. Let $f$ be 12000 times the minimum of `fLow` over the center interval.

For $p\in[l,h]$, if $h+\sigma t<0$, every image is exterior and we use $c_t=24000$. Otherwise we use $c_t=12000+f-e(\max(0,l+\sigma t))$. Monotonicity of the profile makes this a lower coefficient at every interior node, and $c_t\le24000$ also bounds any exterior choice. With $K_t=7(120-|t|)_++43200\,1_{t=0}$ the replay uses the exact floors

$$
s_t=\left\lfloor\frac{2^{24}\,7999\,K_t\,c_t}{1000\cdot6000\cdot24000}\right\rfloor,\qquad
z_t=\left\lfloor\frac{T s_t}{2^{24}}\right\rfloor .
$$

They give $0\le z_t\le T Z_{i+t}$ as required in (2). Both orientations partition $p=0,\ldots,217$. For $p\ge217$, all nodes with positive weight have $|t|\le119$, hence $r\ge98$. This is exactly the zero-profile row, including `peak = none`. Finally $j\mapsto768-j$ sends $(i,k,\sigma)$ to $(768-i,768-k,-\sigma)$, preserving $p,r$, `fLow`, distances and mass. The 385 centers in the table therefore cover all 769.

## Reproduction

Run in this directory. Generation uses NumPy and the accepted projected-gradient solver. Near the left endpoint it usually fits a rightward peak based at zero. In the interior it can average the box sums for the two orientations. These choices only propose $H,L$. The generator tests (3) in integers, bisects a failing center interval and stores the furthest peak endpoint each witness can certify. Each `[end, witness]` in `row.json` closes the interval beginning just after the previous endpoint, starting at zero. Witness indices start at zero within each center group. [Generator](generate.py) · [Accepted solver](../upper-smaller-k2/verify.py) · [Certificate](row.json)

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -IB generate.py /tmp/grid78-row.json
cmp /tmp/grid78-row.json row.json
python3 -IB verify.py /tmp/grid78-row.json
OPENBLAS_NUM_THREADS=1 python3 -IB check_planes.py
python3 -IB benchmark.py
~~~

The independent standard-library replay reads only `row.json`. At $j=8k+r$, the length-120 sum is $(8-r)\sum_{v=k}^{k+14}H_v+r\sum_{v=k+1}^{k+15}H_v$, with the second term zero at $j=768$. The replay uses this interpolation, evaluates the rational score floors, and checks coverage and (3). There are 113 center intervals, 115 box witnesses, 167,860 represented half-grid placements and 553,882 scalar offset terms. Two generations here agreed byte for byte. [Integer replay](verify.py) · [Recorded run](run.log)

As a separate check, `check_planes.py` expands the groups to individual centers. A banded floating-point solve proposes ordinary 769-node charges $a$ from $Ga=F^Tw$. After rounding to $2^{-24}$ it checks $2A\min_j((Ga)_j+Z_j)-a^TGa$ in integers, using the original center-specific floored scores and the accepted integer tent product. All 16,943 ordinary planes pass. Their least bound is $28165946368476449605749/879609302220800000000>32.02097374$. This check uses SciPy. [Ordinary-plane cross-check](check_planes.py) · [Underlying score and product](../upper-smaller-k2/verify.py)

## Single-core estimate

The benchmark times the complete integer replay against the 385 accepted 102/103 cells on the same Python interpreter. For those cells it expands the actual hex charges, computes the packed tent product, the four guard tests and the energy dot product in `gridCheck`. Inputs are loaded before timing. The five interleaved runs use process CPU time in one thread. With the plan's 2,400-second reference, the median ratio gives **7.21 minutes**. Pairing the slowest new replay with the fastest old replay gives **11.43 minutes rounded up**. These are estimates for the arithmetic in a future checker. [Timing code](benchmark.py) · [Reference predicate](../../../ErdosSwarm/Erdos530Gap103/GridCheck.lean) · [Plan and 60-minute criterion](../../../ErdosSwarm/Erdos530Gap78/PLAN.md)

I also ran `lake env lean -j1` on each of the 13 accepted data shards in sequence. Their combined user and system CPU time was 193.52 seconds, including imports and process startup. Applying the same slowest/fastest ratio to this local calibration gives 0.93 minutes rounded up. The larger estimate above uses the plan's reference time. Both estimates assume that the Lean evaluator shares the box sums, squared norm and $Y_t$ across a witness's peak intervals, as the timed replay does. The log includes each shard and all Python timings. [Recorded measurements](run.log)

## The Lean checker (brief A3b-1)

`gridCheck78` in `ErdosSwarm/Erdos530Gap78/GridCheck.lean` is the test of `verify.py` for one entry of `row.json`, on natural numbers: heights packed into one number with 16-bit digits, the block inequality (3) as `20000000·Σ(Y−z)₊² < budget`. `emit_lean.py --check` replays every entry with the checker's arithmetic and compares all 2,791 block margins with the formulas of `verify.py`, recomputed there without packing; they agree, and the least margin is 11009946797971040000 in units of `1/(200·BOUND_DEN)`, the excess 0.0020254 above. `emit_lean.py --emit k …` prints the Lean terms. Measured here on one core with `lake env lean`: the kernel evaluates all 113 entries in one file in 64 s of CPU time including imports, and the largest entry (centres 373–384, 52 blocks) in about one second. [Checker](../../../ErdosSwarm/Erdos530Gap78/GridCheck.lean) · [Two entries](../../../ErdosSwarm/Erdos530Gap78/GridCheckSample.lean) · [Mirror and emitter](emit_lean.py)

## The Lean data (brief A3b-3)

`gen_shards.py` writes `row.json` to `ErdosSwarm/Erdos530Gap78/GridData78/C00.lean, …, C03.lean`: one theorem `group<k> : gridCheck78 … = true := by decide +kernel` per entry, and per shard a theorem `shard<s>` saying that every centre of its range lies in one of its intervals. Before writing, it replays every entry with the mirror of `gridCheck78` in `emit_lean.py` and checks that the centre intervals are consecutive from 0 to 384. It first refuses, with a message naming the entry and before any file is touched, a certificate whose numbers are not natural numbers of the expected shape: in particular a block whose end or witness index is negative or not an integer, or whose index is not below the number of witnesses (a negative index used to pick a witness from the end of the Python list and produce a shard that Lean rejects). When writing, it also removes the `C*.lean` files of the output directory that the run does not produce, for instance those left by an earlier run with more shards, and prints their names, so that writing followed by `--verify` with the same options passes. The four shards hold entries 0–57, 58–91, 92–101 and 102–112 (centres 0–57, 58–132, 133–252, 253–384), cut so that the inner-loop work (blocks × offsets) is about equal. `GridCells.lean` joins them into `grid_cells78`: every centre $i\le384$ lies in a stored interval on which `gridCheck78` is true. Its three cut points 57, 132, 252 are those of the default `--shards 4`. Measured here with `lake build` on four cores under load: 58 s to 76 s per shard, 87 s of wall time for the four. The shards are Lean-checked for the test `gridCheck78` only. That the test implies inequality (3) for real mass vectors is `grid_lower_of_check78` (`GridBridge.lean`, brief A3b-2), and `grid_lower` (`GridLower.lean`, brief A3b-4) combines the two with the reflection $j\mapsto768-j$: inequality (3) is Lean-checked at all 769 centres, and with it `seed_lower` and the stage-1 bound `visible_gap_89` ($\ell(N)<\tfrac{88}{89}\sqrt N$ for $N\ge2^{720}$) in `Main89.lean`. [Generator](gen_shards.py) · [Shards](../../../ErdosSwarm/Erdos530Gap78/GridData78) · [`grid_cells78`](../../../ErdosSwarm/Erdos530Gap78/GridCells.lean)

~~~sh
python3 -IB gen_shards.py --verify   # the shards in the repository equal the generator's output
~~~

This grid belongs to the unsigned-distance refinement of the Phal–Gemini one-step container argument. The computation concerns the finite input to that refinement. [Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Complementary endpoint weights, §§1–2](../upper-smaller-k2/NOTES.md)
