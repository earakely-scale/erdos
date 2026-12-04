# Independent verification of differences.md (t-fab2549a46)

Task t-9451c3a3b5. Verifier: cc-slate-heron. I did not write or accept t-fab2549a46. I read `differences.md` (as of head c993bde) line by line. I compared it with `NOTES.md` in this folder (t-a8fbc2ca9a), with Park's paper (offline copy of Zenodo 10.5281/zenodo.24528338, `paper/main.tex`: Theorem 1 = `th:optimal`, Theorem 3 = `th:param`, Lemma 4 = `lem:template`), and with the notes that differences.md cites (`../NOTES.md`, `../dichotomy/NOTES.md` (0.2), `../lower-small-doubling/NOTES.md` §5). I wrote my own checker, `verify_differences.py`. It uses only the standard library, works in exact `Fraction` arithmetic and in exact ℚ(√3), and does not import `check_differences.py`. Its output is in `verify_differences.log` (exit 0, about 15 s).

**Literature update (4 December 2026).** Proposition 9.1 of the October report gives the fixed-compression fibre-matching bound used in step 4 below. The uniform averaging in steps 5, 7 and 8 gives the gain for every fixed $C$. [October report, Proposition 9.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1275-L1335) · [Comparison with its alteration bound](differences.md#comparing-the-two-energy-bounds)

## Verdict

**Theorem 1 holds as stated, with the stated constant.** For each fixed C > 0, s(A) ≥ (2/(3√3) + 1/(9√3+6C) − o_C(1))√N, uniformly over N-sets A ⊂ ℝ with E(A) ≤ C N^{5/2}. Every step below checks out. The finite numbers (395 at C = 14, 387 at C = 100, Park's 385, all at N = 10⁶) and the two example families are also correct. I found no error and no gap that needs a fix. I have two small remarks on wording (R1, R2 below); neither changes any claim.

Status of the result: proved on paper. I checked it on paper, and the computation reproduces the constant and tests the selection step. Nothing in it is Lean-checked. As in Park's Theorem 1, the asymptotic statement uses the prime number theorem (a prime in [x, (1+η)x]). The finite bound (2) does not.

## Step-by-step check

1. **Compression (§ "A finite bound", ¶ Compression).** A ℚ-linear map on the span of A, with rational coefficients close to a real basis, preserves every ℚ-linear equality. It also keeps every strict comparison in the finite set A ∪ (A+A) ∪ (A−A) ∪ {0}, so it reflects pair-sum equalities. Because x − y = u − v ⇔ x + v = u + y, positive differences go to positive differences bijectively, with the same multiplicities r_d. A Sidon set in the model therefore pulls back with the same size. This is the same argument as Park's §2 last paragraph, which asks for injectivity on A ∪ (A+A). Here the stronger order-preserving version is used so that the gaps keep their sign. Checked.

2. **Torus labels.** z_x = xθ + φ is uniform. For x ≠ y, (z_x, z_y) is uniform on 𝕋², so the probability of a fixed label is h for one point and h² for a given pair. Take an equal-sum quadruple of retained inputs. Then mz = j + e with e ∈ [0, 1/2), so the error sums differ by less than 1, and that difference is an integer, hence 0. This gives j_x + j_y ≡ j_u + j_v (mod m). Checked.

3. **Lifting two points is Sidon.** Equal sums give equal multisets of labels, because S + t is Sidon in ℤ/m with repeated summands allowed. If all four labels are the same, that label holds at most two points, and their three pair sums are distinct. With two different labels, matching summands by label gives x − u = v − y. A nontrivial solution would make two doubled fibres share a gap, which the rule excludes. Conversely, two doubled fibres {a, a+d} and {c, c+d} give a + (c+d) = (a+d) + c. Checked, and in step 9 I tested it on every lift of the enumerations. The P = 43 example ({0,1,3,7,17} is Sidon, and 0+8 = 1+7) is also correct.

4. **Averaging over translates (3).** E_t X = bn/m. If two distinct labels j ≠ j′ lay in two translates t₁ ≠ t₂, then (j−t₁) − (j′−t₁) = (j−t₂) − (j′−t₂) would be two representations of j − j′ ≠ 0 in S − S, which Sidon excludes. So E_t X² ≤ (bn + n(n−1))/m. Cauchy–Schwarz then gives Pr(X>0) ≥ (EX)²/EX² = (bn/m)·b/(b+n−1). The comparison with (b/m) n_d w_b(r_d) uses n_d ≤ r_d, which holds because the size-two fibres with gap d are distinct pairs with gap d. Checked, and verified exactly for every compression and every gap in step 9.

5. **Occupancy identity and Γ.** 1 = k − C(k,2) + C(k−1,2) for k ≥ 1. With E Σk_j = mNh and E Σ C(k_j,2) = mRh², this gives E H = m(Nh − Rh²) + EΓ, the same as (0.2) of dichotomy/NOTES.md with h = 1/(2m). For k ≥ 3, C(k−1,2) ≥ C(k,2)/3 ⇔ 3(k−2) ≥ k. Since w_b ≤ 1/3, Γ ≥ Σ_d w_b(r_d)(c_d − n_d) pointwise. Adding (3) gives Σ_d w_b(r_d) c_d, and E c_d = m h² r_d. The total is b(Nh − Rh² + h² Σ r_d w_b(r_d)), which is (2) at h = 1/(2m). Checked, with both the identity and the pointwise inequality verified exactly in step 9.

6. **Park's prime-field version.** For L = ⌊P/(2m)⌋, each label (a residue class mod m in [0, mL)) has L residues, and pairs have uniform joint law, including u = 0. Sums of representatives are < 2mL ≤ P, so equal input sums give equal label sums. This is exactly Park's Lemma 4 (`lem:template`) setting, with his windows W_t = {t + mj}. Checked. My enumeration uses this model.

7. **Energy and (4).** Σ r_d = R and E = N² + 2Σ r_d² hold. So does w_b(r) ≥ 1/(3 + (r−1)/b), since 1/3 ≥ 1/(3+x) and 1/(1+x) ≥ 1/(3+x). Jensen/Cauchy–Schwarz gives the middle term, and Σ r(r−1)/(bR) = (E − 2N² + N)/(bN(N−1)). Checked by algebra, and exactly on 300 random sets × 5 values of b.

8. **The constant.** With b/√N → z = √3/2, m/N → z² = 3/4 and R/N² → 1/2, the three terms of (2)/√N tend to 1/√3, −1/(3√3), and (1/(3√3))/(3 + 2C/√3) = 1/(9√3 + 6C). `verify_differences.py` §1 derives the limit in exact ℚ(√3) and gets equality with 2/(3√3) + 1/(9√3+6C) for C ∈ {1/10, 1, 2, 14, 100, 355/113}. At C = 14 the value is 0.3949415038… (matches). With the least prime q ≥ √(3N)/2, the exact finite bound divided by √N approaches the limit (C = 14: 0.39198 at N = 10⁴, 0.39437 at 10⁶, 0.394941 at 10¹²). Uniformity: q depends only on N, and the C-dependent term depends on A only through E(A) ≤ CN^{5/2}. Checked.

9. **Selection step on explicit low-energy sets (exact enumeration).** For each test set A, the script enumerates every (u, v) ∈ 𝔽_P² and every translate t of Ruzsa's set (q = 3: m = 6, b = 2; q = 5: m = 20, b = 4). It builds the lift by the doubling rule and checks the following:
   - every lift is Sidon;
   - (3) holds for every compression and every gap;
   - Γ ≥ Σ w_b(r_d)(c_d − n_d) holds pointwise;
   - E H = m(Nh − Rh²) + EΓ holds exactly;
   - the exact mean lift size is ≥ bound (2).

   The test sets are random subsets, unions of a greedy Sidon set with a translate, and random subsets of a 2-dimensional progression {a + Mb}. There are 17 sets, with N between 6 and 14, P ∈ {13, 29, 41, 61, 83, 127} and L ∈ {1, 2, 3, 5}. All checks pass. With L = 1 a label holds at most one point (for u ≠ 0), so the doubling only runs at L ≥ 2. There it runs in 358 to 39,315 lifts per set, and fibres of size ≥ 3 occur at L ≥ 3. Example: a random 14-subset of [0,127) at L = 3 has mean lift 1.3054 ≥ bound 1.1874. Ruzsa's set was checked to be Sidon in ℤ/q(q−1) for q ≤ 13.

10. **Finite numbers.** At N = 10⁶, q = 863, m = 743906, b = 862, and E = 14·10¹⁵ resp. 10¹⁷, the exact values are 394.788069… and 386.303747… (395 and 387). Park's term alone is 384.667654… (385), which agrees with Park's own text ("taking the prime q = 863 … 384.6676…").

11. **Corollary 3.** w_b(r) ≥ min{1/3, b/(b + K√N − 1)} → min{1/3, 1/(1 + 2K/√3)}. Multiplied by (b/(4m²))·ρR/√N → ρ/(3√3), this gives the result. Checked.

12. **2-adic example.** Mixed differences have a nonzero residue mod 3ℓ and are > ℓ − 1. Isolated-isolated differences determine (i, j) by valuation and odd part. E ~ N² + (2/3)ℓ³ with ℓ ~ N^{0.9}, so E/N^{5/2} → ∞ and E/N³ → 0. Checked, and the simplicity of every difference involving an isolated point was verified for n ≤ 30.

13. **Remaining regime (6).** Anchor gaps are distinct by the Sidon property: e − a = e′ − a′ gives e + a′ = e′ + a, which forces e = e′. The probabilities are 1/m (torus, ‖dθ‖ < 1/(2m)) and (2L−1)/P ≤ 1/m (field). The expected number of selected colliding pairs is br_d/(4m²). The light/heavy split gives E J = o(√N). Checked. The section claims no gain there, and it says so plainly ("A uniform gain for all low-energy sets remains open").

14. **Family A_k.** E(A_k) = (2k² − k)(2L³ + L)/3 and |(A_k − A_k)₊| = L − 1 + C(k,2)(2L − 1) were verified by brute force for k = 2…6. The map 2L·2^i + j ↦ iL + j preserves equal pair sums (verified for k ≤ 4). That direction is the one needed to pull a Sidon set back. The count of signed differences, (2L−1)(k²−k+1), agrees with NOTES.md §4.

15. **Consistency with NOTES.md (t-a8fbc2ca9a).** NOTES.md Theorem 3 rules out raw Bonferroni bounds on Pr(K > 0). differences.md uses no such bound: its gain comes from a second-moment bound over translates, conditioned on the compression (step 4), so there is no conflict. The comparison value 25/64 is lower-small-doubling/NOTES.md line 178 (C = 14), and 25/64 = 0.390625 < 0.394941.

## Remarks (no change to any claim)

- **R1.** §"Energy and a positive proportion of pairs" defines q as the least prime ≥ √(3N)/2 and then says "at N = 10⁶ one may use q = 863". But √(3·10⁶)/2 = 866.03, so the least such prime is 877. The finite bound (2) holds for every prime q, so 863 is a legitimate choice, and it is Park's own choice. With q = 877 the values are 394.374 and 384.599, which round to the same 395 and 385. One phrase, e.g. "(2) holds for any prime; following Park we use q = 863", would remove the apparent mismatch.
- **R2.** "Discard points outside these windows" together with "the expected size of the lift is at least …" implicitly uses the fact that one point is taken from every *occupied selected* label, whatever the choice. The Sidon argument covers any choice, so this is a matter of wording only.

## Reproduce

~~~sh
python3 -B experiments/erdos530/lower-low-energy/verify_differences.py
~~~

The last line printed is `ALL CHECKS PASSED`, and the exit code is 0.
