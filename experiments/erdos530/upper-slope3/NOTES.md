# Every radius certified: a slope below 7.3802 for Erdős #530

Let \(\ell(N)\) be the minimum, over \(N\)-element sets of reals, of the largest size of a Sidon subset. Put
\[
 s=\frac{13824000}{1873127}<7.38018,\qquad \delta=1/s,\qquad q=1-\delta=\frac{11950873}{13824000}.
\]

**Theorem 1.** One has
\[
 \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}\le\sqrt q<0.92978590 .
\]
In every row below, each integer \(N\ge\lceil q 2^j\rceil\) admits an \(N\)-element subset of \([2N]\) whose Sidon subsets all have size strictly less than \(c\sqrt N\).

| \(j\) | \(c\) |
|---:|---:|
| 214 | 0.94 |
| 232 | 0.935 |
| 272 | 0.931 |
| 332 | 0.93 |
| 344 | 0.9299 |
| 360 | 0.92985 |
| 408 | **0.9298** |

The preceding result has slope \(216000/29243\approx7.38638\) and limit below \(0.92984716\). [Preceding slope](../upper-slope2/NOTES.md)

**What is new.** Only one input changes: the set of radii at which the energy inequality (Lemma 4 of the preceding note) is certified. There the integer certificate checks lengths \(n\ge288\) with \(n\equiv0\pmod 8\). The radius \(R=n/240\) then lies on the progression \((1/30)\mathbb Z\), and Theorem 5 pays the rounding loss \(\rho^2/R_{\min}\) with \(\rho=1/60\). The certificate here runs the same integer checks at **every** length \(n\ge288\). So \(R\) can be any multiple of \(1/240\) with \(R\ge6/5\), and \(\rho=1/480\). The kernel, the transfer table, \(\beta=271/1000\) and the checking code are unchanged. The only code edits are `STRIDE = 1` and a process pool over lengths. Everything else in the preceding note holds word for word with the new \(\delta\): Lemmas 2–4 and 6, both refinements, and §6. The statements that use \(\rho\) or \(\delta\) are restated below.

The gain is small. It removes almost all of the rounding loss but leaves \(\beta\) alone. §4 explains why further progress has to raise \(\beta\).

## 1. The certificate at every length

**Lemma 4′.** Inequality (5) of the preceding note,
\[
 E_W(\nu)+\int L_{y,g}\,d\nu\ \ge\ 2\nu([0,R])-R+\beta,\qquad \beta=271/1000,
\]
holds for \(R=n/240\) and **every** integer \(n\ge288\), with the same kernel \(W\), the same transfer table, and all \(\nu,y,g\) as stated there.

*Proof.* The proof of Lemma 4 of the preceding note is unchanged. Only the finite set of base lengths grows. [certificate.py](certificate.py) runs `check_centers` at every \(n\in[288,1536]\). It covers all reflected centers \(i\in[\max(0,n-768),\lfloor n/2\rfloor]\), and at \(n\ge768\) the capped center with its cut or cuts. For a length \(n'>1536\), or any length with an arm longer than \(C_*=768\), clipping both arms to \(C_*\) gives a pair whose length is in \([288,1536]\). If neither arm was clipped, the pair is a base case at its own length, which is now checked for every residue mod 8. If an arm was clipped, it is the capped-center check at the clipped length. The preceding run already did those checks at every length from 768 to 1536. The stretch argument then applies verbatim, since it never used the residue of \(n\). \(\square\)

The run covers 1,249 lengths and 275,185 reflected arm pairs, eight times the 34,501 of the preceding run, plus the 769 extensible centers. It checks 166,438,947 center/shift cases in 4,035,699 certified shift intervals, with no uncertified block. Every assertion passed, including the arm-pair count \(\#\{0\le i\le j\le768:\ i+j\ge288\}=275{,}185\).

## 2. The slope

**Theorem 5′.** For the terminal graphs of Theorem 5 of the preceding note, \(x\le1\), and \(x+\delta t\le1\) whenever \(x\ge q\), with the \(\delta\) above.

*Proof.* Follow the proof of Theorem 5 of the preceding note with one change. For \(0<b\le5/6\), take \(R\) nearest to \(1/b\) among the multiples of \(1/240\). Since \(1/b\ge6/5=288/240\), we have \(R\ge R_{\min}=6/5\) and \(|R-1/b|\le\rho=1/480\). Lemma 4′ applies at this \(R\). As before, with \(v=Rb\),
\[
 \frac{(v-1)^2}{vb}=\frac{(R-1/b)^2}{R}\le\frac{\rho^2}{R_{\min}}=\frac{1}{276480},
\]
and (4) with \(e_0=o(1)\) gives \(2(1-x)\ge(\beta-\rho^2/R_{\min})b=2\delta b\). Exactly,
\[
 \delta=\frac12\Big(\frac{271}{1000}-\frac1{276480}\Big)=\frac{1873127}{13824000}.
\]
The range \(5/6\le b\le1\) uses the counting inequality (2) unchanged. [check.py](check.py) re-verifies (2) with the new \(\delta\), namely \(T(43/50,1)>2+\xi^2\) and \(T(1-\delta b,b)>2+\xi^2\) at \(b=5/6,1\), together with \(\delta^2-9\delta/2<0\). The case analysis that ends the proof is unchanged. \(\square\)

For the limit, Theorem 1 follows exactly as in §4 of the preceding note: the fixed-density outer cover, Theorem 5′, the graph moment bound and the exact-size step give \(\limsup\ell(N)/\sqrt N\le\kappa/\sqrt q\) for every \(\kappa>q\).

## 3. Finite rows

§5 and §6 of the preceding note apply verbatim with the new \(\delta,q,\rho\). Lemma 7 now chooses "the certified radius nearest \(1/b''\)" among the multiples of \(1/240\), so \(R\le R_*=2\delta/\eta+\rho\) with \(\rho=1/480\). The width condition \(W_0(U_0/\sqrt{6/5}+U_1+U_2R_*)<2(1-\rho)\eta\), the deletion rate, the log count, and \(\kappa^2\le c^2q\) are rechecked for each row by `check.py` with exact rational arithmetic. It uses the same logarithm and root bounds as before.

| \(b\) (\(m_0=2^b\)) | \(L_1\) | \(L\) | \(\eta\) | \(\gamma\) | \(c\) | width/allowance | log count/rate |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 107 | \(17\cdot2^{24}\) | \(2^{17}\) | .00107 | .0094 | .94 | <.982 | <.978 |
| 116 | \(17\cdot2^{27}\) | \(31\cdot2^{14}\) | .00071 | .0047 | .935 | <.981 | <.897 |
| 136 | \(27\cdot2^{33}\) | \(17\cdot2^{19}\) | .000213 | .001065 | .931 | <.982 | <.969 |
| 166 | \(27\cdot2^{43}\) | \(9\cdot2^{26}\) | .0000298 | .000141 | .93 | <.984 | <.964 |
| 172 | \(27\cdot2^{45}\) | \(2^{30}\) | .000012 | .0001 | .9299 | <.965 | <.918 |
| 180 | \(17\cdot2^{48}\) | \(2^{32}\) | .0000125 | .000057 | .92985 | <.927 | <.918 |
| 204 | \(17\cdot2^{56}\) | \(2^{37}\) | .00000312 | .000013 | .9298 | <.928 | <.661 |

The first four rows are those of the preceding note and still pass with the new \(q\). The last three are new parameter choices, found by a small scan and verified exactly. With the larger \(\delta\), the rows at 0.9299 and 0.92985 now start at \(j=344\) and \(360\) instead of \(364\) and \(452\).

## 4. How far this kernel goes, and the method's floor

*Ceiling of this certificate.* With \(\rho\to0\), Theorem 5′ gives at best \(\delta=\beta/2\), so the slope is at least \(2000/271\approx7.38007\) for \(\beta=271/1000\). The slope here exceeds that by less than \(10^{-4}\). \(\beta\) is already tight for this kernel and table: in the independent replay of the preceding certificate, with its own near-optimal trial charges, the tightest block uses \(0.99999983\) of its budget at \(n=632,\ i=1\). [Independent replay](../upper-slope2/VERIFY.md) A float profile of \(\min_i\beta_{\rm eff}(n,i)\) is exploration only, not a proof. It solves the quadratic program per center and image shift, and its minima are near \(0.2719\) (for example \(n=288,\ i=20\)). So this kernel and transfer table cannot certify much above \(\beta\approx0.272\), that is \(s\approx7.35\). Further progress in part (1) needs a re-optimized kernel and transfer, or a new ingredient such as a sharper difference count.

*Floor of the method.* No new floor is proved here. The known floor is the lifted Singer construction cited in the preceding note: the optimal slope in Theorem 5 is at least \((3+\sqrt5)/2\). [Lifted terminal pairs, Proposition 6](../upper-slope/NOTES.md) A deletion inequality \(x+t/s\le1\) with \(s=(3+\sqrt5)/2\) would give the coefficient \(\sqrt{1-2/(3+\sqrt5)}=\sqrt{(\sqrt5-1)/2}\approx0.786\). So the known floor does not rule out 0.9, 0.85 or 0.8 for this container-plus-deletion route. The gap \([2.618,7.380]\) for the optimal slope remains open.

## Status of claims

- Lemma 4′ is proved on paper from the preceding Lemma 4, with an exhaustive integer certificate over all lengths 288–1536 (`certificate.py`).
- Theorem 5′, Theorem 1 and the seven rows are proved on paper from the preceding note, with exact rational checks (`check.py`).
- The float \(\beta_{\rm eff}\) profile in §4 is exploration only.
- Nothing here is Lean-checked. The root-imported Lean theorem is still \(24/25\) for \(N\ge2^{1024}\).

## Reproduction

Run from the repository root with Python 3.10+ and NumPy.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-slope3/certificate.py   # all cores; set WORKERS=k to change
python3 -B experiments/erdos530/upper-slope3/check.py
~~~

`certificate.py` is `../upper-slope2/certificate.py` with `STRIDE = 1` and a `multiprocessing.Pool` over lengths. `diff` shows only these lines and the per-length wrapper. Its output:

~~~
1,249 lengths, 275,185 reflected arm pairs at the certified radii, 769 extensible centers
166,438,947 center/shift cases, 4,035,699 certified shift intervals, gain >= 271/1000
~~~

The command above, run end to end on a shared 4-core machine, printed exactly these two lines and exited with status 0 in 15m13s wall time (37m user CPU). A separate run of `check_length` over every length through a resumable per-length driver gave the same totals.

`check.py` is `../upper-slope2/check.py` with the new constant asserts and the three re-tuned rows. It prints the seven rows above. It imports `../upper-slope-threshold/check.py` for logarithm and root bounds.
