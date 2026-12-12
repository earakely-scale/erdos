# Independent check of upper-cap/NOTES.md (t-6d0ca57990)

Checker: cc-amber-ibis. I am neither the author (cx-north-wren) nor the acceptor (founder) of t-fc8fd03d69.
I read NOTES.md line by line and wrote `verify_cap.py` without opening or importing `check.py`.
Run `python3 -B verify_cap.py`. It needs only the standard library and takes about 2 s. Output: `verify_cap.log` (38 checks, 0 failed).
After writing the script I compared its rationals with `check.log`. All three margins and the squared coefficient agree exactly
(17870196304597/864787500000000000, 91365858833557/4087575000000000000, 29473681/1175457000000, 177269907/206000000).

**Verdict.** I found no error. Theorem 1, inequality (1), the cap k\* and the bound (2), limsup ℓ(N)/√N ≤ (7687/10000)√(150/103) < 0.92765,
hold as stated, given the cited inputs listed below. Every step written out in NOTES.md checks. Steps that NOTES.md only links to are marked **cited**:
I checked that they are used as stated there, but I did not re-prove them.

## Per claim

| # | Claim | Status |
|---|---|---|
| 1 | Loss identity b·h − Σ h_g h_{g⁻¹} = h(b − Σh_g) + Σ h_g(h − h_g) + ½Σ(h_g − h_{g⁻¹})² (list closed under inversion) | **checked**: expanded by hand (½Σh_g² + ½Σh_{g⁻¹}² = Σh_g², because inversion permutes the indices); script: 2,000 random exact cases |
| 2 | Leading-order equality forces equal groups closed under inversion, with 1/h₀ an integer; old budget h = (5/2)(1 + 1/1024 − 0.84272410) ∈ (1/3, 1/2) | **checked** (h = 0.39563115). The root 0.84272410 itself is **cited** (upper-new-lever) |
| 3 | Example x = 81/100, t = 1, three self-inverse groups of mass 1/3: passes the single-group window and the exact-product count, but C\*(1−x)² < 1/3 | **checked** exactly |
| 4 | Lemma 2, bound (3) | **checked** (paper). Pairs at one distance sharing a vertex form a progression. Four distinct endpoints form an additive four-set. Edges inside a pair are already removed, so the edge crosses. The isometry h with h(u)=w, h(v)=z always exists. Exceptional counts: case 1 has ≤ 2E·2·J comparisons per index tuple, case 2 has ≤ J·n. Removing both pairs gives 2r⁴(4E+n)J. Survivors have h = h_ik = h_jl, so labels match across the comparison. A matching between fibres a, b has weight ≤ min(d_a,d_b)/√(d_a d_b) ≤ 1. Restoring a pair adds ≤ 1 to the excess. Script: brute force over 300 random layered configurations (2–4 layers, random graphs). After the prescribed removals, each distance's survivors are a matching between one pair of fibres with weight ≤ 1, and the excess is ≤ the number of removed pairs |
| 5 | (4): Σ_a √d_a ≤ (1+o(1))m | **checked** (paper). The window count is Σ f² = DΣw² + 2Σ_{d<D} r_w(d)(D−d) ≤ D|S| + D² + 2D·T_r. Here Σw² = Σ_a d_a·(1/d_a) = \|S\|, and Cauchy–Schwarz gives the displayed inequality. Then D = εM. The terminal orders n = O(m), E = O(mL), J = 3L², Q = O(mL³), P = O(m^{3/2}√L) are **cited** (upper-slope §1, upper-sharper-threshold). With them T_r = o(M) at L ≍ m^{1/8} or m^{1/16} (r⁴(4E+n)J = O(m L³)) |
| 6 | √j ≤ (1+√2)(√(1+j) − 1) for integers j ≥ 0 | **checked**: the identity √j/(√(1+j)−1) = √(1+1/j) + 1/√j (rationalize), both terms decrease in j, equality at j = 1, and j = 0 is trivial. Script: exact rational upper bounds for 2 ≤ j ≤ 2000 |
| 7 | (5): limsup Σ_g h_g² ≤ C\*(1−x)², C\* = (1+√2)² = 3+2√2 | **checked**. The B_g are disjoint and disjoint from S, and g maps B_g into S, so Lemma 2 applies with r = K+1. Coordinate g of Σ_a v_a is \|g(B_g)\| = \|B_g\|. Omitted groups contribute ≤ t_m²/(K+1) ≤ A²/(K+1). Limit m → ∞, then K → ∞ |
| 8 | Z ≤ m²Σ h_g h_{g⁻¹} ≤ m²Σ h_g², and the lower estimate on Z | **checked**. The partner v determines a = g⁻¹(v), and Cauchy–Schwarz holds with missing groups as 0. The packing facts (D_bad = o(M), multiplicity ≤ 2, cross distances avoid seed differences, partner (g(a), g(u)) with v ∈ B_{g⁻¹}, outsiders without a map give singletons) are **cited** (upper-slope Thm 5, upper-slope2 §1) |
| 9 | Inequality (1): x² + 2xt ≤ 2 + C\*(1−x)² | **checked**. Distinct cross distances ≥ incidences − Z/2. Adding the seed's C(\|S\|,2) − o(M) distances (**cited**) and dividing by M/2 gives x² + 2xt − Σh_g² ≤ 2 + o(1) |
| 10 | k\* = (C\*+2)/(C\*+1+√(C\*+3)), 0.79884403 < k\* < 0.79884404; F increasing on [0,1] | **checked**. F(z) = (1−C)z² + (2+2C)z − (2+C) has discriminant 4(C+3), and rationalizing gives the stated form. F′ is linear with F′(0) = 2+2C > 0 and F′(1) = 4, so F is increasing. The bracket comes from the exact sign of F at both ends (p + q√2 test); the closed form is enclosed in [0.79884403400793, 0.79884403400793] |
| 11 | A3 floor √k\* ∈ (0.89378075, 0.89378076) | **checked** exactly. The step c² > max(k\*²/q, q) ≥ k\* checks (the minimum is at q = k\*). Proposition A3's ray hypothesis is **cited** (upper-new-lever; its 2-line proof matches) |
| 12 | x ≤ 1 (seed window) | **cited** |
| 13 | The three margins in (2) exceed 1/50000 | **checked** exactly: 2.0664e-5, 2.2352e-5 and 2.5074e-5. C₊ = 5.828428 > 3+2√2 exactly, and H increases in C (∂H/∂C = (1−z)²/(2z) ≥ 0), so the rounding is safe. z + δH(z) is convex (H″ = (2+C)/z³), and a 401-point grid confirms the endpoint maximum. r₀ = 0.90835 > 1 − 1/s = 0.86395173, and δs = 2.303 > 1. A 2001-point scan of [κ, 1] using the better bound at each x gives minimum margin 2.0664e-5, at x = κ |
| 14 | Four-fifths slope: x ≥ 1 − 1/s ⇒ t ≤ s(1−x), with s = 2880000/391819 = 2/(2721/10000 − 1/288000) | **cited** (upper-slope-floor §2.1, (TS) and the side condition on line 40). The value of s is **checked** |
| 15 | Deletion step: Eα(G_q) ≤ q(x_m + δt_m)m, bounded differences, union bound over exp(o(m)) pairs | **cited** (upper-threshold Lemma 2, upper-new-lever A1/C1, upper-slope §§1, 4). The compactness/uniform gap argument checks |
| 16 | M = ⌊N/q⌋ gives N < (M+1)q < N+1, so N is a binomial mode with probability ≥ 1/(M+1), and ℓ(N) < κ√M ≤ κ√(N/q) | **checked**: paper argument, plus an exact check for 1 ≤ N ≤ 200000 |
| 17 | (7687/10000)√(150/103) < 0.92765 | **checked** exactly: squared, 177269907/206000000 = 0.8605335291 < 0.92765². It is also > 0.92764², so the five digits are tight. It is below the previous 0.92949005 |

## Exceptional configurations

The leading-order equality cases are j equal groups of mass 1/j, closed under inversion, at t = 1. The script takes the largest x allowed by
the exact-product count x² + 2x ≤ 2 + 1/j together with the single-group window x + (√2−1)/j ≤ 1:

- j = 3 (x ≤ 0.825741) and j = 4 (x ≤ 0.802775) exceed k\*. At those x, (5) fails (1/j > C\*(1−x)²), so (1) excludes them.
- j = 1, 2, 5, 6, 7, 8 already give x ≤ k\* (0.585786, 0.792893, 0.788854, 0.779513, 0.772810, 0.767766).

So j = 3 (the NOTES example) and j = 4 are the only equal-group profiles that the new inequality is needed for.

## Finite row

The notes do **not** support an explicit N₀ (such as a power of two with ℓ(N) < 0.928√N). Every step in the asymptotic chain has
unquantified o(·) terms: the terminal orders, the exp(o(m)) cover, D_bad = o(M), the seed's o(M) repeated distances, "sufficiently large M"
from compactness, and the exp(−Ω(m)) concentration. To get a finite row, each of these needs an explicit constant. I did not attempt that.

## Effect on the bound

There is none: no error was found, and (2) stands at 0.92765 on the cited inputs. The narrowest margin is 2.07e-5 at x = κ (count side). The
other two are 2.24e-5 (count side at r₀) and 2.51e-5 (slope side at r₀).
