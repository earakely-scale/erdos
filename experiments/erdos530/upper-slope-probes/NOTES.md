# Float probes: the ends of [M] cap the slope certificate and the one-step row near 12.3–12.4

**Status: everything in this folder is floating-point computation (numpy/scipy), not a
certificate and not a proof.** Nothing here is Lean-checked. The only claims argued on paper are
the short reductions marked *(paper)* below. They only explain how a number is read.
Each numerical claim is tagged *(float)* and names the script and log that produce it.

Context: t-5779ec96fe asks to lower the slope s in x + t/s ≤ 1 below 25/2
([upper-deletion-sharper/NOTES.md](../upper-deletion-sharper/NOTES.md), (1)) and to add an outer
row at deficit 1/s ([upper-large-deficit/NOTES.md](../upper-large-deficit/NOTES.md)). By
upper-deletion-sharper §5, (11), the limit is √(1 − min(σ, 1/s)), with σ the deficit of the outer
row, so both prongs have to move. These probes find that **both prongs stop at the ends of [M]**:
the worst position in each is x (or the centre y) at an end of the interval.

## Files and how to rerun (python3 -B, offline, numpy + scipy)

| Script | What it does | Logs | Time |
|---|---|---|---|
| `slope_probe.py scan N` / `table N` / `edge N` | best constant C(s, i, n) in (9) for §4's kernel | `slope-scan-240.log`, `slope-scan-480.log`, `slope-table-480.log`, `slope-edge-480.log` | < 1 min in total |
| `rowfloat.py` | returns the surplus, its positivity, and the plain squared margin for each cell in detail mode and reruns the published 25/2 and 13 rows | `rowfloat.log` | ~10 s |
| `verify_kernels.py` | replays the saved scores and tests kernels with t₀ > 0 on every cell, reporting surplus positivity, the minimum squared margin, and any penalty that sets the objective | `verify_kernels.log` | ~1 s |
| `search.py R T0 EXTRA SEED ROUNDS [MESH] [OUT]` | Nelder–Mead search that produced `kernels/*.json` | `search-*.log` | 2–10 min per run on 1 core |
| `run_searches.sh` (optional) | the seven searches, in parallel | `search-*.log`, `kernels/*.json` | ~10 min wall on 4 vCPUs |

The searches are deterministic (numpy `default_rng(SEED)`, scipy Nelder–Mead, maxiter 4000 per
round, search mesh 32). The parameters of each run are on the first line of its log
(`search-R{R}-t{T0}-x{EXTRA}-s{SEED}.log`), and `run_searches.sh` has the exact commands. Each run
wrote `kernels/R{R}-t{T0}[-x4].json` with full-precision parameters. Rerunning `run_searches.sh`
reproduced every earlier score exactly. The ~10 min wall time was measured on a shared machine at
load ≈ 15. A reviewer need not rerun the searches: `verify_kernels.py` recomputes the saved
kernels in about a second.

## 1. Slope prong: the best constant in (9)

**Setting.** upper-deletion-sharper §4, Lemma 4: kernel W = T_{1/12}/4 + 3T_6/4, nodes at spacing
1/12, w_d = [(72−|d|)_+ + 1728·1{d=0}]/576, G_jk = w_{j−k}, R = n/12. (9) states
E_W(μ) + s∫W(y−z)dμ ≥ 2μ([0,R]) − R + 2 + 1/50 for s = 25/2, certified through charges (10).

**Definition.** C(s, i, n) = n/12 − max_{v≥0}(2v·b − vᵀGv) with b_j = 1 − (s/2)w_{j−i}.

*(paper)* C(s, i, n) is the largest constant C for which (9), with 2 + 1/50 replaced by C, holds at
the grid centre i for every grid mass vector v ≥ 0, since E_W = vᵀGv and ∫W(y−z)dμ = Σ_j w_{j−i}v_j
on the grid, and §4 reduces general μ to the grid by random rounding. For any charges c ≥ 0 with
Gc ≥ b as in (10), max_v(2v·b − vᵀGv) ≤ cᵀGc, so no certificate of the form (10) gives a larger
constant.

*(paper, how the slope is read)* Run the Corollary of §4 with R = ρ/λ instead of R ≈ 1/λ
(λ = 1 − x) and constant C in place of 2 + 1/50. The lower limit becomes R − 2ρ + C, which beats R
when ρ < C/2, and the outsider count R|B|/m ≥ s needs t > sλ/ρ. So the constant C(s) at the worst
centre gives slope 2s/C(s). This reading also needs (9) at all centres simultaneously, so the
worst centre decides.

*(float)* Results (`slope-scan-240.log`, `slope-scan-480.log`, `slope-table-480.log`;
the end constants at n = 240 and n = 480 agree to 3 decimals, the middle ones within 0.6%):

| s | C at the end, i = 0 | 2s/C, end | C at the middle, i = n/2 | 2s/C, middle |
|---:|---:|---:|---:|---:|
| 9 | 1.2575 | 14.31 | 2.9841 | 6.03 |
| 11 | 1.7389 | 12.65 | 3.7332 | **5.89** |
| 12.5 | 2.0335 | **12.29** | 4.2020 | 5.95 |
| 14 | 2.2712 | 12.33 | 4.5996 | 6.09 |
| 16 | 2.5096 | 12.75 | 5.0330 | 6.36 |

(n = 480.) At s = 25/2 the end constant 2.0335 is just above the 2 + 1/50 = 2.02 that Lemma 4
certifies. This is consistent with the certificate: only ≈ 0.013 is left at the end centre. The end
caps the slope at about **12.29**. The sampled centres from 36 nodes (3 grid units) inwards
(i = 36, 48, 72, 144, 240) have C(12.5) ≥ 4.15, i.e. slope ≈ 5.6–6.0.

*(float)* Edge profile at n = 480 (`slope-edge-480.log`, C / 2s/C):

| s | i = 0 | 3 | 6 | 12 | 24 | 36 | 48 | 72 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 12.5 | 2.034 / 12.29 | 2.278 / 10.97 | 2.514 / 9.94 | 2.953 / 8.47 | 3.665 / 6.82 | 4.154 / 6.02 | 4.429 / 5.64 | 4.315 / 5.79 |

So the cap comes from centres within half a grid unit (6 nodes) of an end. Excluding the centres
i < 6 would give slope ≈ 9.9 with this kernel, provided C(12.5, i) ≥ 2.514 for every i ≥ 6, which
holds at the sampled centres. Excluding 3 units would give ≈ 6.0. These are float values at sampled
centres, not a minimum over all centres.

## 2. Row prong: one-step rows at R < 25/2

**Setting.** upper-large-deficit §1–§4: a row is (s, β_i, λ_i ≤ R, c_i, a_i ≥ 0). For every cell
t = y_x/τ ∈ [0, R/2], (7) must be positive and its square must exceed (2 − τ + σ)V_x with V_x from
(6). `rowfloat.margin` uses float midpoint sums with the same constants (SMOOTH, HOST,
VARIANCE_SLACK, CUTOFF) as the exact checker. At a cell with surplus S = (7) > 0 the optimizer
uses the squared margin S² − (2 − τ + σ)V_x. At S ≤ 0 the cell fails positivity and the optimizer
uses the penalty −10⁶|S|. The search score is the minimum of these cell objectives divided by s².
Among the saved kernels, a normalized objective below about −1 signals this penalty. The sign of
the minimum surplus tests positivity directly. A cell t is the point x at distance tτM from the
left end of [M] (by the reflection in §1, likewise from the right end).

*(float)* `rowfloat.log`: the float copy gives the two published rows positive margins. The 25/2
row scores +0.00323 at mesh 32 and +0.00319 at mesh 128. The 13 row scores +0.0145 at mesh 32 and
+0.0145 at mesh 128. The worst cell is t = 0 in both.

For R = 13, s = 720 and mesh 128, the rational rectangle bounds with 2⁻²⁰ floors certify a
squared margin of at least 4119.428 (normalized bound 0.0079). The float midpoint calculation
gives 7504.7 (0.0145). The difference is 0.00653·s², or about 0.0066·s² using the displayed
normalized values. [Exact row checker](../upper-large-deficit/check.py)

*(float)* Searches over 5-tent rows and 9-tent rows (the 25/2 row plus 4 extra tents), started
from the published 25/2 row (`search-*.log`, saved kernels in `kernels/`, rechecked by
`verify_kernels.py` → `verify_kernels.log`):

| R | tents | seed | best score (mesh 32) | mesh 128 | worst cell |
|---:|---:|---:|---:|---:|---|
| 12.5 | 9 | 0 | +0.00369 | +0.00364 | t = 0 |
| 12.25 | 9 | 0 | −0.00744 | −0.00748 | t = 0 |
| 12 | 5 | 1 | −0.0169 | −0.0169 | t = 0 |
| 12 | 9 | 0 | −0.0178 | −0.0178 | t = 0 |

The published 25/2 row scores +0.00323 under the same float objective, so the extra tents gain
little. The zero lies between 12.25 and 12.5, near **R ≈ 12.4**. The worst cell is t = 0 (x at the end
of [M]) in every run.

*(float)* The same search skips cells t < t₀ (x within t₀τM of an end). The two full-range
columns evaluate the same saved kernel at every mesh-32 cell, including t = 0. Each minimum
surplus occurs at t = 0.

| R | t₀ | best score (mesh 32) | mesh 128 | full-range minimum surplus | full-range minimum squared margin / s² | smallest skip with score ≥ 0 (steps of 1/8) |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 1 | +0.1434 | +0.1434 | +1805.23 | −0.136834 at t = 0 | 0.5 |
| 11 | 2 | +0.2149 | +0.2149 | +1168.80 | −0.367412 at t = 0 | 1.375 |
| 10 | 3 | +0.3031 | +0.3031 | −7817.21 | −0.567712 at t = 15/32 | 2.375 |

For R = 10, all 16 mesh-32 cells with t < 1/2 fail surplus positivity. At t = 0 the normalized
squared margin is −0.520745 and the normalized optimizer penalty is −4.734020. For R = 11 and
R = 12, every surplus is positive, so the full-range search score equals the minimum squared
margin divided by s².

At mesh 32 the worst remaining cell is t₀ itself in all three runs. At mesh 128 the R = 10
kernel's worst cell is t = 5, but its score there differs by less than 3·10⁻⁵, so the margin is
nearly flat. The margins are large: +0.14 to +0.30, against +0.003 for the published 25/2 row.
The R = 10 kernel has a degenerate first tent (λ₁ ≈ 5·10⁻⁹). Removing it leaves the score at
+0.3031 (checked by hand with `rowfloat.margin`). It contributes only through g_* and so only
costs. Earlier exploratory runs at R ≤ 8 were inconclusive, because the starting kernel is poor
there and Nelder–Mead drifted to degenerate parameters. They are not included.

## 3. What an endpoint lemma would have to give

*(float targets, not proved)* For the same kernels to reach R ≈ 10, which with a slope ≤ 10 would
give limsup ℓ(N)/√N ≤ √(9/10) ≈ 0.9487 through (11):

- **Row (upper-large-deficit §3–§4).** (7)² > (2 − τ + σ)V_x is needed only for cells
  t ∈ [3, R/2]. So the lemma must control, by some other argument, the exceptional points x with
  y_x < 3τ or y_x > 1 − 3τ, i.e. within 3τM = 3M/R of either end of [M]. One way: show that they
  cannot raise the exceptional count b in (1) above the row's budget sτm, with losses o(m) as in §5.
  The saved R = 10 kernel (`kernels/R10-t3.json`) passes every cell t ≥ 3 with float score +0.30,
  and still passes from t ≥ 2.375. The R = 11 and R = 12 kernels pass from t ≥ 1.375 and
  t ≥ 0.5. We have not checked how §5 would absorb such a lemma.
- **Slope (upper-deletion-sharper §4).** (9) with constant C > 2ρ is needed at every centre. At
  s = 12.5 the float constants give slope ≈ 9.9 once centres within 6 nodes (half a grid unit)
  of an end are excluded, and ≈ 6.0 once 3 units are excluded. So an endpoint lemma for the
  outsiders x′ ∈ B whose centres lie within about 3 grid units of an end of [0, R] would leave
  the interior kernel at slope ≈ 6, well below the 10 needed.

## 4. Known floors of this method (from cited propositions; *(paper)*, two lines of algebra each)

- Prop. 5 of upper-deletion-sharper §6 gives terminal graphs with (x, u) → (a, 1/a) for every
  1/√2 ≤ a < 1, so t = 1/a − a. Then x + t/s ≤ 1 holds iff (1 − a²)/(as) ≤ 1 − a, i.e.
  s ≥ 1 + 1/a. So s ≥ 1 + √2, and √(1 − 1/s) ≥ √(2 − √2) ≈ 0.765.
- The second Proposition of upper-large-deficit §6 rules out one-step rows at τ ≥ 1 − 1/√2. So the
  outer row has σ < 1 − 1/√2, and the limit √(1 − σ) from (11) stays above 2^{−1/4} ≈ 0.841.

## Sources

- [upper-deletion-sharper/NOTES.md](../upper-deletion-sharper/NOTES.md): (1), §4 Lemma 4, (9),
  (10) and the Corollary, §5 (11), §6.
- [upper-large-deficit/NOTES.md](../upper-large-deficit/NOTES.md): §1 (1), §2 (3), §3 (4)–(5),
  §4 (6)–(7), §6, and [check.py](../upper-large-deficit/check.py) (the 13 and 25/2 rows).
- Thread of t-5779ec96fe, messages 17280 and 17405 (first report of these numbers).
