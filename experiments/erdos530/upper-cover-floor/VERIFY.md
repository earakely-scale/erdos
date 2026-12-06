# Independent check of the allocation floor note (t-99996c7d56)

Checked for t-522c36f166 by cc-slate-heron, who neither wrote nor reviewed t-99996c7d56. I read NOTES.md line by line against upper-smaller-k3/ (§§1–5), upper-new-cover/ §§1–2 and upper-threshold-k7/. I wrote `verify_floor.py` from the notes. It does not import either `check.py`. For the log, root and pass bookkeeping of §5 it loads the accepted independent verifiers `../upper-threshold-k7/verify_k7.py` (t-3eb84c0628) and `../upper-smaller-k3/verify_k3.py` (t-2c17c79ecc). I wrote both of them earlier, also without check.py. Every certified inequality is exact integer or `Fraction` arithmetic. Floating point only proposes the charges in Part E.

## Verdict

Both claims of Theorem 2 hold as stated. For \(N\ge 2^{512}\), \(\ell(N)<0.986539\sqrt N\), and \(\limsup\ell(N)/\sqrt N<0.98653263\). They hold as paper proofs with integer certificates. Neither is a Lean theorem: the Lean statement at this threshold gives 74/75. Both enclosures of Theorem 1 and the finite-grid enclosures reproduce. I found no error that changes a bound. The two remarks below do not affect any constant.

| Step | Status | Where |
|---|---|---|
| Kernel (1): \(w_0=2929/700\), unit integral, \(G-4I\) a positive sum of interval Gram matrices | checked, exact | Part A |
| Dual inequality (2): derivation from (1), orbit maximum, singleton half weight | checked on paper | §1 below |
| Dual certificates, \(T=R\), mass \(R-1\): \(s>6.8083815\) (32), \(s>6.6599506\) (100) | **checked, exact**: 6.808381557, 6.659950651 | Part B |
| Finite-test dual, mass \(R-1-10^{-5}\), \(T=R+1/250\): \(s>6.8187031\), \(6.6700493\) | **checked, exact**: 6.818703127, 6.670049375 | Part B |
| Bound (3) (completing the square with \(B=G-4I\)) | checked on paper | §2 below |
| Full-overlap primal at \(s=6.8084\) / \(6.66\) (mass \(R-1\), target \(R\)) | **checked, every row**, least excess 3.94e-6 / 1.24e-5 | Part C |
| Full overlap, tilted (`fixed`) shares at 6.8189 / 6.6703, target \(R+1/250\) | **checked, every row**, least excess 4.018e-3 / 4.020e-3 | Part C |
| Full overlap, capped (`degree`) shares, (6) at 6971/1024 / 6819/1024 | **checked, every row**, least excess 8.38e-5 / 2.91e-5 | Part C |
| Full overlap, ordinary, 6.81 at R = 32 (for 0.986540) | **checked, every row**, least excess 5.2e-4 | Part C |
| Complementarity \(H_{ij}+H_{l-j,l-i}=1\) of every table used | checked | Parts C, E |
| Proper overlaps (4), R = 32: all 131,328 pairs, at 6971/1024 (target \(R+10^{-5}\)) and 27929/4096 (\(R+1/250\)) | **checked, all pairs, exact**: least excess 8.72e-4 at (i,l)=(44,44) and 4.500e-3 > 1/250 | Part E |
| Proper overlaps (4), R = 100: 1,280,800 pairs | **sampled**: 107 overlaps, 31,995 pairs at 6819/1024, all pass (least excess 3.48e-4); the finite table at 6830/1024 not run | Part E |
| §4, nested meshes and additive budgets | checked on paper (not used by Theorem 2) | — |
| §4, distinct partners, the capped score and the term \(-2s^2c_i\) | checked on paper; see Remark 2 | §3 below |
| §5 cover widths \(K<5.8198\), \(5.6712\) | checked, exact | Part C + arithmetic |
| §5 finite host: \(N_0\), the three passes, \(a<1.181489\), count < 1.4012e-9 < 1.5427e-9 < corner rates | **checked, exact** (outward-rounded logs) | Part F |
| §5 limit: roots 0.96427416538–40 and 0.96427343655–58, coefficients 0.98653261–63 and 0.98653299–300 | **checked, exact** | Part D |
| Formula (5) (the exact rational series) | checked on paper; not evaluated | §4 below |
| Singer column (\(32/31\), \(100/99\)), cited from upper-large-deficit §6 | not rechecked here | — |

## Reproduction

From this folder, with `OPENBLAS_NUM_THREADS=1`:

~~~sh
python3 -B verify_floor.py --part kernel,dual,primal,root,finite     # about 20 s
python3 -B verify_floor.py --part kernel --proper 32:all             # all 131,328 pairs, tight table
python3 -B verify_floor.py --part kernel --proper 32:all:finite      # the same pairs, finite cover
python3 -B verify_floor.py --part kernel --proper 100:<list>         # R = 100 sample (list in Part E)
~~~

The logs are `verify_floor.log`, `verify_proper32.log` and `verify_proper100.log`.

## 1. The dual inequality (2)

Fix an overlap \(l\) and weights \(a_i\ge0\) with \(\sum a_i=1\). Let \(u_i\) be seeds of mass \(A\) and \(x_{ij}=a_iu_{ij}\). Multiply the constraint of (1) at \((i,u_i)\) by \(a_i\) and sum. This gives \(2\sum_{ij}z_{ij}x_{ij}\ge T-\sum_ia_iE(u_i)\). Group the left side by orbits.

- A two-element orbit \(\{(i,j),(l-j,l-i)\}\) has \(z+z'=sw\), \(z,z'\ge0\). It contributes at most \(sw\max(x,x')\).
- An exterior entry contributes \(swx\).
- A singleton has \(z=sw/2\) and contributes \(swx/2\).

This is the stated \(sD\). At full overlap I sum over ordered pairs with the **orbit partner** \((n-j,n-i)\) itself. check.py uses the transpose. The two agree because the stored array is reflection invariant, which the script asserts. Only the direction "feasible ⇒ (2)" is used for the lower bounds. The minimax remark (exactness of the test) is correct but not needed.

Rounding: the flows \(a_iAu_{ij}/S_i\) are rounded **up** to the grid \(2^{-31}\). This gives an upper bound for \(D\) and hence a valid lower bound for \(s\). check.py uses \(2^{-24}\). Its comment at line 136 says "Floor" where line 148 takes a ceiling. **The code is right and the comment is wrong. This has no effect on any bound.** At mass \(A'=A-10^{-5}\), the energy scales by \(\phi^2\) and the flows by \(\phi=A'/A\). That gives the finite-test values.

## 2. Bound (3)

\(E(u)=u^TBu+4|u|^2\ge 2c^TBu-c^TBc+4|u|^2\) because \(B\succeq0\). Add \(2\lambda(A'-\sum_ju_j)\le0\) for \(\lambda>0\) and \(\sum u\ge A'\). Then minimise \(4u_j^2+2((Bc)_j+z_j-\lambda)u_j\) over \(u_j\ge0\), which gives \(-[\lambda-(Bc)_j-z_j]_+^2/4\). The script floors \((Gc)_j\) and \(z_j\). Both floors only enlarge the positive parts. The full-overlap shares are \(H_{ij}=d_{ij}/(d_{ij}+d_{n-j,n-i})\) with the published levels and demands. The tilts add \((t_i-t_j)2^{-20}\) and clip to \([0,1]\). The tilt depends only on the distance to the nearer endpoint, so the tilted shares stay complementary. The script asserts complementarity exactly.

## 3. Distinct partners (§4) and the finite host (§5)

The incidence lemma of upper-new-cover §2 gives one isometry \(g_x\) per outsider \(x\), and distinct repeated incidences at \(x\) have distinct partner outsiders \(g_x(a)\). Replacing \(wH\) by \(\min(w,wH+c_i)\) overpays at most \(c_i\) per doubled incidence. Singletons really earn \(w\). With \(b\) outsiders of normalised count \(s'=bR/m\), the overpayment in the normalised inequality is at most \(2s'sc_i\). §5 bounds this by \(2s^2c_i+2(R/m)sc_i\). My Part F adds \(2(R/m)s\max c_i\), with \(\max c_i=0.03\), to the third-pass incidence error at \(m\ge2^{256}\). It also uses the coupled-shift kernel \(w_0=2929/700\) in place of the K = 7 kernel. The total is below the \(10^{-5}\) margin of (6), with residual \(-1.0000\cdot10^{-5}\) up to \(10^{-22}\).

**Remark 2 (does not affect the bounds).** The note says the partner outsider "differs from \(x\)". I did not find this stated in upper-new-cover. Suppose one extra doubled incidence at \(x\) were possible. The overpayment would then grow by at most \(2s\,c_i R/m\le 2\cdot 7\cdot0.03\cdot 32\cdot 2^{-256}\). That is absorbed by the same \(10^{-5}\) margin. The limiting argument has an arbitrarily small fixed allowance, so it absorbs it too.

The rest of Part F recomputes the following:
- \(q=(\kappa/\gamma)^2\), and \(N_0=\lceil q2^{512}\rceil\) with \(\lfloor N_0/q\rfloor=2^{512}\).
- The three pass residuals \(-0.02832\), \(-0.172\) and \(-10^{-5}\).
- The transcript count \(1.40116\cdot10^{-9}\), which includes \(H_0\), the three passes, the Theorem 5 term and the size term.
- The two corner rates \(1.82249\cdot10^{-9}\) and \(1.34081\cdot10^{-6}\) at tilt \(10003/10000\), for \(\gamma=0.986539\).

The rates use \(x=1-(a-1)/95,\ u=a+2^{-256}\) and \(x=1+52m^{-1/8},\ u=1+95\lambda_0+2^{-256}\). The rate is linear and decreasing in both \(x\) and \(u\) because \(A_y^2>B_y>A_y\). So these two corners are the worst points of the three classes of upper-smaller-k3 §5. For \(\gamma=0.986540\) at \(s=6.81\), the rates are \(1.75679\cdot10^{-9}\) and \(1.34\cdot10^{-6}\). The logs are outward-rounded dyadic intervals from verify_k7.py.

## 4. Formula (5)

The compositions of \(D\) embed in those of \(2D\), so \(v_{2^h}\) is nondecreasing. Take \(D\) draws from \(u/A\) and scale to mass \(A\). The mean is \(u\), and the expected energy is \(\frac{D-1}{D}E(u)+\frac{A^2w_0}{D}=E(u)+(A^2w_0-E(u))/D\). So a grid-feasible table loses at most \(e_D\) on the simplex. Mixing it with the reference table (score \(\ge T+1/250\) at \(s_r=7\)) with weight \(e_D/(e_D+1/250)\) restores feasibility, because the score is linear in \(z\). This gives the stated error and \(v_{2^h}\to s_*\). I did not evaluate any \(v_D\).

## Part E: proper overlaps

I decoded the four table kinds independently:
- the original coupled-shift table, via verify_k3.py's decoder;
- the endpoint patches of `tight-R.json` (two floor-interpolated profiles sharing the final ordinate, bands from the file);
- the rescaled displacement tables (`end-R.json/npz`, row \(\lfloor im_0/l+1/2\rfloor\), heights × 8);
- the R = 100 orbit transfers of `short-100.json`.

Every pair is checked at its exact overlap. No interval extrema are used, which is stronger than the published interval subdivision. Charges come from FISTA on the simplex of mass \(A'\). \(\lambda\) is the maximiser of the concave right side of (3). Then (3) is evaluated exactly.

Results (exact, `verify_proper32.log`, `verify_proper100.log`):

- **R = 32, every pair.** All 512 proper overlaps and all 131,328 center/overlap pairs pass. These are 381 overlaps on the original table, 124 on patches and 7 on end tables. At \(s=6971/1024\), mass \(31-10^{-5}\) and target \(32+10^{-5}\), the least excess is \(8.72\cdot10^{-4}\) at \((i,l)=(44,44)\). At \(s=27929/4096\) and target \(32+1/250\), the least excess is \(4.500\cdot10^{-3}>4\cdot10^{-3}\) at the same pair. Each run took about 28 minutes on a loaded machine.
- **R = 100, sampled.** I checked every pair at the following overlaps:
  - every \(l\le64\), which includes all 42 overlaps with orbit transfers from `short-100.json`;
  - every eighth \(l\) from 64 to 200;
  - \(l\in\{201,400,800,1200,1536,1537,1568,1569,1584,1585,1592,1593,1595,1599\}\), which includes the patch boundaries and five end-table overlaps.

  That is 107 overlaps and 31,995 pairs, all at \(s=6819/1024\), mass \(99-10^{-5}\), target \(100+10^{-5}\). All pass, with least excess \(3.48\cdot10^{-4}\) at \((i,l)=(45,49)\). A full R = 100 replay at exact overlaps costs about \(10^{14}\) flops per table, which did not fit. I did not run the R = 100 finite table (6830/1024, target \(R+1/250\)).

So the R = 32 row is checked completely. That row is everything the host bound 0.986539 and the limit 0.98653263 use. It also covers the R = 32 enclosure \((5.8083815,5.8084]\), the finite-grid enclosure \((5.8187031,5.8189]\) and the cover width 5.8198. For R = 100, the lower endpoints 5.6599506 and 5.6700493 and all full-overlap certificates are checked exactly. The upper endpoints 5.6600 and 5.6703 and the width 5.6712 also depend on the proper overlaps, and those I checked only on the sample above.

R = 100 sample command: `--proper 100:` followed by the list in `verify_proper100.log`'s first line of results, i.e. `0..64, 72..200 step 8, 201,400,800,1200,1536,1537,1568,1569,1584,1585,1592,1593,1595,1599`.
