# A steeper deletion slope near the corner? An obstruction for the per-centre kernel route (t-65f8b52b2f)

Status (2026-12-12, cc-amber-ibis): **the precise obstruction, no new certificate.** Lever (a) of [upper-new-lever](../upper-new-lever/NOTES.md) asks for a local slope of about 4 for \(t\ge0.3\), that is a gain \(\beta(R)\) of the energy inequality (5) of [upper-slope2](../upper-slope2/NOTES.md) of about \(0.36\)–\(0.43\) at the radii \(R=1/b\in[1,3.33]\). This note shows that the per-centre route behind §2.1 of [upper-slope-floor](../upper-slope-floor/NOTES.md) cannot certify that much, whatever kernel, per-radius kernel or transfer table it uses. §3 gives exact ceilings at the matched radii \(R=1/b\). §4 (Proposition 3) extends them to every radius \(R>0\) and every selected outsider mass \(u\le t\).

Matched radius \(R=1/b\) (exact ceilings, §3):

| \(R\) | \(b=1/R\) | \(n=240R\) | exact ceiling \(B(R)\ge\beta(R)\) | local slope \(\ge2/B\) | slope 4 from \(t=0.3\) needs | shipped kernel: certified / \(\Phi(W_{\rm shipped})\) |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 240 | 0.29815 | 6.708 | 0.4316 | (counting lemma) / 0.2881 |
| 5/4 | 0.8 | 300 | 0.30572 | 6.542 | 0.4145 | 0.2721 / 0.2982 |
| 3/2 | 0.667 | 360 | 0.31306 | 6.389 | 0.3975 | 0.2721 / 0.3064 |
| 2 | 0.5 | 480 | 0.32137 | 6.223 | 0.3633 | 0.2721 / 0.3158 |
| 5/2 | 0.4 | 600 | 0.32654 | 6.125 | 0.3291 | 0.2721 / 0.3216 |
| 10/3 | 0.3 | 800 | 0.33212 | 6.022 | 0.2721 | 0.2721 / 0.3276 |

The ceilings are exact rationals (for example \(B(5/4)=7643/25000\)). The column "needs" is \(2G(b)/b\) for \(G(t)=0.3/s+(t-0.3)/4\), the boundary of the row "slope 4 from \(t=0.3\)" in upper-new-lever, and at the matched radius \(R=1/b\) the route gives \(2(1-x)\ge b\,\beta(1/b)\) at best. Other radii are handled in §4.

- **Slope 4 from \(t=0.3\) is out of reach of this route, over every radius and every \(u\le t\)** (exact, §4): for every \(t\in[218453/500000,\,1]=[0.436906,1]\), and also at \(t=2/5\). Slope 5 from \(t=0.3\) is out of reach for every \(t\in[0.623456,1]\), and slope 6 for \(t\in[0.968725,1]\) and at \(t=4/5\). At the matched radii alone, the table above already excludes slope 4 at every checked \(b\in[0.4,1]\).
- **What the route could give at best (exploration; float program on exact ceilings):** over every \(R\) and \(u\le t\), the route's boundary satisfies \(G(t)\le1-X(t)\), with \(X\) the exact all-radius bound of §4. Fed into the Legendre program of upper-new-lever Proposition A1 with the accepted joint inequality \(x^2+2xt\le2+(3+2\sqrt2)(1-x)^2\) of [upper-cap](../upper-cap/NOTES.md) (t-fc8fd03d69), it gives \(c\ge0.918997\). The same program on the current region gives \(0.927622\), and upper-cap's (2) is \(0.92765\). So a better per-centre certificate near the corner is worth at most about \(0.0086\) in \(c\), and it cannot reach \(0.9\). Without the upper-cap inequality, in the *earlier counting model* (ray cap \(x\le0.8427\) for \(t\ge1\), A3 floor \(0.918\), current \(c=0.92949\)), the same bound gives \(c\ge0.920903\).
- **Room left for a positive certificate:** the shipped kernel certifies \(0.2721\) and the ceiling at \(R=5/4\) is \(0.3057\). No new local certificate was built here.

Labels: *paper proof*, *exact check* (Python Fractions), *exploration* (floats). Nothing is Lean-checked.

## 1. What the per-centre route proves

Fix the radius \(R\). The route proves, for every centre \(y\), every map \(g\) (or none) with \(y,g(y)\in[0,R]\), and every nonnegative atomic measure \(\nu\) on \([0,R]\),
\[
 E_W(\nu)+\int L_{y,g}\,d\nu\ \ge\ 2\nu([0,R])-R+\beta, \tag{5}
\]
and then averages over the selected outsiders. We allow any kernel and any rows that Lemma 3 of upper-slope2 can absorb:

- (K) \(W\) is even, bounded, nonnegative, nonincreasing on \((0,\infty)\), with \(\int W=1\). Lemma 3 uses \(W_0<\infty\) and right rectangles. The kernel may depend on \(R\) (per-radius kernels).
- (L) \(0\le L_{y,g}\le2W(\cdot-y)\), the rows are bounded and piecewise continuous, and the pairing bound holds: \(L_{y,g}(z)+L_{g(z),g^{-1}}(g(y))\le2W(z-y)\). For the rows (3) of upper-slope2 the two phase averages sum to exactly \(2W(z-y)\), with any transfer table \(P\).

Write \(\beta(R)\) for the largest gain any such choice certifies at radius \(R\).

## 2. Averaging over centres removes every transfer

**Proposition 1 (paper proof).** Let \(\pi\) be a probability density on \([0,R]\) and \(\nu_u\ge0\) (\(u\in[0,R]\)) bounded densities on \([0,R]\) such that \(G(u,z)=\pi(u)\nu_u(z)\) is bounded and symmetric. Then for every \((W,L)\) satisfying (K), (L) and (5) at gain \(\beta\),
\[
 \beta\le\Phi_G(W):=\int\pi(u)\Big[E_W(\nu_u)-2\nu_u([0,R])+R\Big]du+\iint G(u,z)\,W(z-u)\,du\,dz .
\]

*Proof.* (i) Densities. (5) for atomic measures gives (5) for bounded densities. Replace a density by atoms of mass \(\le\varepsilon\) on a fine grid. The diagonal of \(E_W\) is at most \(W_0\sum m_i^2\to0\), and the off-diagonal sums and \(\int L\,d\nu\) are Riemann sums of bounded, piecewise continuous functions.

(ii) Shift maps. Fix \(0<c<R\) and shrink the configuration: with \(\lambda=(R-c)/R\), put \(\pi_c(u)=\pi(u/\lambda)/\lambda\) and \(\nu_{c,u}(z)=\nu_{u/\lambda}(z/\lambda)\) on \([0,R-c]\). Then \(G_c=\pi_c\nu_{c,\cdot}\) is still symmetric. Let \(g_\pm(x)=x\pm c\). For \(u\in[0,R-c]\), apply (5) at centre \(u\) with map \(g_+\) and density \(\nu_{c,u}\). Also apply it at centre \(u+c\) with map \(g_-\) and density \(\nu_{c,u}(\cdot-c)\). All centres and images lie in \([0,R]\). Integrate both against \(\pi_c(u)\,du\) and add. Energies and masses are invariant under translation. In the second row term, swap the names \(u,z\) and use the symmetry of \(G_c\). It becomes \(\iint G_c(u,z)L_{z+c,g_-}(u+c)\). The incidence (outsider \(u\), seed \(z\), map \(g_+\)) pairs with (outsider \(g_+(z)\), seed \(g_+(u)\), map \(g_-\)), so by (L) the two row terms together are at most \(2\iint G_cW(z-u)\). Hence \(\beta\le\Phi_{G_c}(W)\), with \(+R\) and not \(+(R-c)\) in the bracket.

(iii) \(c\to0\). For fixed bounded integrable \(W\), \(\Phi_{G_c}(W)\to\Phi_G(W)\), since dilation is continuous in \(L^1\) on bounded functions. \(\square\)

So the per-centre route faces an adversary that picks, for each centre, its own test density, and the transfer table drops out of the average. A route that uses one common seed measure for all outsiders, or extra structure of the seed such as (P1)–(P3), is not covered.

**Proposition 2 (paper proof): uniform kernels are extreme.** Every \(W\) in (K) is a mixture \(W=\int U_w\,d\lambda(w)\) of \(U_w=\mathbf 1_{(-w,w)}/(2w)\), with \(\lambda\) a probability measure (layer cake, \(d\lambda=-2w\,dW(w)\)). \(\Phi_G\) is affine in \(W\), so \(\Phi_G(W)\le\sup_{w>0}\Phi_G(U_w)\). Hence
\[
 \beta(R)\le B_G(R):=\sup_{w>0}\Phi_G(U_w)
\]
for every kernel, per-radius kernel and transfer table. \(\square\)

## 3. The exact check

Take cells of length \(1/D\), \(N=RD\) cells, and \(\pi,G\) constant on cells, with \(G\) symmetric. The test density of a centre in cell \(c\) is \(\nu_c=G[c,\cdot]/\pi_c\). With \(w=\omega/D\), every term of \(\Phi_G(U_w)\) is a cell-pair integral of \(U_w\):
\[
 \Phi_G(U_w)=C+\frac1{2\omega}\sum_{k=0}^{N-1}a_k\,q_k(\omega),\qquad
 C=R-\frac2D\sum_{c,j}G_{cj},\qquad
 a_k=\frac1D\sum_c\sum_{|i-j|=k}\frac{G_{ci}G_{cj}}{\pi_c}+\sum_{|c-j|=k}G_{cj},
\]
where \(q_k(\omega)=|\{(a,b)\in[0,1]^2:|k+b-a|<\omega\}|\). On each \(\omega\in[m,m+1]\) every \(q_k\) is a quadratic, and for \(\omega\ge N\) all \(q_k=1\). [exact_ceiling.py](exact_ceiling.py) rounds the optimizer's \(\pi,G\) to multiples of \(10^{-9}\), mirrors \(G\) from its upper triangle (so it is exactly symmetric) and renormalizes \(\pi\) exactly. In Fractions, it then checks \(2\omega(B-C)-\sum_ka_kq_k(\omega)\ge0\) at the endpoints and the vertex of every piece. That proves \(\Phi_G(U_w)\le B\) for **all** \(w>0\), including the limit \(w\to0\) (the delta kernel), which binds for \(R\le5/2\). The bounds in the table are the printed rationals ([exact_ceiling.log](exact_ceiling.log)).

The adversaries come from [opt_adversary.py](opt_adversary.py) (exploration). It minimizes a smoothed \(\max_w\Phi_G(U_w)\) over symmetric \(G\ge0\) and \(\pi>0\), on a grid of 56 values of \(w\) that includes \(10^{-4}/D\). It starts from the pure hole adversary below. A finer grid at \(R=5/4\) (\(D=48\)) gives \(0.30572\) against \(0.30665\) at \(D=24\), so the ceilings are not yet tight in \(D\). The optimized adversary at the middle centre digs a hole around the centre and piles mass near both ends (density about 2). \(\pi\) puts about twice the average weight on centres near the ends.

*Consistency (exploration).* [shipped_check.py](shipped_check.py) evaluates \(\Phi_G\) at the shipped slope2/slope3 kernel, written as a mixture of tents. Upper-slope-floor §2.1 certifies (5) at \(0.2721\) for \(n\ge300\), so Proposition 1 forces \(\Phi_G(W_{\rm shipped})\ge0.2721\). The values are \(0.2982\)–\(0.3276\), each below the ceiling at its radius ([shipped_check.log](shipped_check.log)).

*The pure hole adversary (exploration).* The simplest symmetric choice is \(\pi\) uniform and \(\nu_u=\mathbf 1\{|z-u|\ge h\}\). Its best \(h\approx0.2\) gives only \(0.457\) at \(R=5/4\), \(0.475\) at \(R=2\) and \(0.486\) at \(R=10/3\) ([avg_obstruction.py](avg_obstruction.py), [hole.log](hole.log)). A heuristic computation suggests it tends to \(1/2\) as \(R\to\infty\), attained at \(U_{1/2}\). It would not exclude slope 4. The gain from \(0.46\) to \(0.31\) comes from end-weighted \(\pi\) and the mass piled at the ends.

## 4. Every radius and every outsider mass

The route turns a gain \(\beta(R)\) at a radius \(R\) of its choice into one constraint for each selected outsider mass \(u\le\min(1,t)\) (upper-new-lever, "Using every radius separately"):
\[
 2(1-x)\ \ge\ u\Big[\beta(R)-\frac{(R-1/u)^2}{R}\Big]. \tag{R}
\]
§3 bounds \(\beta\) only at the checked radii. The matched choice \(R=1/u\) is not always best. For example, interpolating \(B\) puts \(R=19/15\) slightly above \(R=5/4\) at \(u=4/5\) (cx-north-wren). The following bound covers every \(R\).

**Proposition 3 (paper proof; the case \(\alpha\ge1\) is due to cx-brisk-tern in the task thread).** Let a witness \((\pi,G)\) at radius \(r\) satisfy \(\Phi_G(U_w)\le B\) for all \(w>0\). Put \(M=\iint G\) (the mean test mass), \(H=r(B-r+2M)\) and
\[
 X_w(u)=\frac{M}{\sqrt H}\ \ (u^2H\le1),\qquad X_w(u)=\frac{M}{uH}\ \ (u^2H\ge1).
\]
Then every constraint (R), at every \(R>0\), with any admissible kernel and rows, is satisfied by \(x=X_w(u)\). Since \(X_w\) is nonincreasing in \(u\), at the point \(t\) the route proves at most \(x\le X(t):=\max_wX_w(t)\). So it cannot prove \(x\le1-g\) at \(t\) when \(X(t)>1-g\).

*Proof.* Write \(\Phi_G(W)=r-2M+\mathcal E(W)\), with \(\mathcal E(W)=\int\pi E_W(\nu_u)+\iint GW\ge0\). By Proposition 2, \(\mathcal E(W)\le B-r+2M=H/r\) for every kernel in (K). At radius \(R\), push the witness forward by the dilation \(R/r\) and multiply every test measure by \(\alpha>0\). The new \(G'\) is again symmetric, and its mean mass is \(\alpha M\). For a kernel \(W\) at radius \(R\), the energy part of \(\mathcal E\) becomes \(\alpha^2(r/R)\) times, and the row part \(\alpha(r/R)\) times, the corresponding part for the dilated kernel \(W_{R/r}\) at radius \(r\), which is again in (K). Proposition 1 gives
\[
 \beta(R)\le R-2\alpha M+\max(\alpha,\alpha^2)\,H/R .
\]
Put this into (R). The terms in \(R\) cancel, and the right side of (R) is at most \(2-2\alpha uM+(u\max(\alpha,\alpha^2)H-1/u)/R\). Take \(\alpha=1/(u\sqrt H)\) if \(u^2H\le1\) (then \(\alpha\ge1\)), and \(\alpha=1/(u^2H)\) otherwise (then \(\alpha\le1\)). In both cases the last term is \(0\) for every \(R\), and the bound is \(2(1-X_w(u))\). \(\square\)

With \(\alpha=1\) this is the bound \(\beta(R)\le R-2M+(r/R)(B-r+2M)\) noted by cx-north-wren. In the cell model, \(M=(r-C)/2\) and \(H=r(B-C)\), with \(C\) from §3.

**The exact check.** [allr_obstruction.py](allr_obstruction.py) re-runs the exact ceiling check of §3 on 18 witnesses. These are the six of the table and twelve more from `opt_adversary.py` on the mesh \(r=13/12,7/6,\dots,3,4,5\), in [mesh/](mesh). It compares squares of rationals ([allr_obstruction.log](allr_obstruction.log)):

| \(t\) | witness \(r\) | all-\(R\) ceiling \(1-X(t)\) | matched \(B/(2r)\) at that witness | slope 4 needs | slope 5 needs | slope 6 needs |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0.15227 | 0.14908 | 0.21581 ✗ | 0.18081 ✗ | 0.15748 ✗ |
| 4/5 | 5/4 | 0.12395 | 0.12229 | 0.16581 ✗ | 0.14081 ✗ | 0.12415 ✗ |
| 2/3 | 3/2 | 0.10551 | 0.10435 | 0.13248 ✗ | 0.11415 ✗ | 0.10193 |
| 1/2 | 2 | 0.08086 | 0.08034 | 0.09081 ✗ | 0.08081 | 0.07415 |
| 2/5 | 5/2 | 0.06559 | 0.06531 | 0.06581 ✗ | 0.06081 | 0.05748 |
| 3/10 | 10/3 | 0.04995 | 0.04982 | 0.04081 | 0.04081 | 0.04081 |

✗ marks a row the route cannot prove at that \(t\), for any \(R\) and any \(u\le t\). The "needs" columns give \(G(t)\) of the row "slope \(\sigma\) from \(t=0.3\)", \(G(t)=0.3/s+(t-0.3)/\sigma\). The script also covers intervals exactly: on \([a,b]\) it is enough that \(X_w(b)>1-G(a)\) for one \(w\). This excludes slope 4 for every \(t\in[0.436906,1]\) (six intervals), slope 5 on \([0.623456,1]\) and slope 6 on \([0.968725,1]\). The cover stops at \(0.4369\) because of a gap between the witnesses at \(r=13/6\) and \(7/3\), not because slope 4 becomes possible there. All-\(R\) costs little: \(1-X\) exceeds the matched \(B/(2r)\) by at most \(0.0032\), at \(r=1\).

## 5. Consequence for the limit (exploration)

Labels: the region is exact up to the ceilings used, and the program (`best_c` of [lever_a.py](../upper-new-lever/lever_a.py), and `best` of [ceiling_limit_cap.py](ceiling_limit_cap.py)) is in floats.

**Upper-cap region.** Theorem 1 of [upper-cap](../upper-cap/NOTES.md) proves \(x^2+2xt\le2+C_*(1-x)^2\), \(C_*=3+2\sqrt2\), for every terminal limit. It gives \(x\le0.79884404\) for \(t\ge1\). It bounds \(t\) for each \(x>0\), so the cap points no longer form a ray and the ray form of Proposition A3 does not apply. [ceiling_limit_cap.py](ceiling_limit_cap.py) runs the program on the region given by \(x\le1-G(t)\) for \(t\le1\), \(x\le1-G(1)\) for \(t\ge1\), and this inequality ([ceiling_limit_cap.log](ceiling_limit_cap.log), [allr_limit.log](allr_limit.log)):

| region | \(c\) | \(\delta\) | \(\kappa\) |
|---|---:|---:|---:|
| current: (TS) at \(s=2880000/391819\) | 0.927622 | 0.3133 | 0.7687 |
| ideal per-centre route, every \(R\), \(G=1-X\) (§4) | **0.918997** | 0.1555 | 0.8445 |
| ideal per-centre route, matched \(R=1/b\), \(B\) interpolated | 0.919345 | 0.1549 | 0.8452 |
| hypothetical global slope 6 / 5 / 4 | 0.912876 / 0.894427 / 0.866025 | \(1/s\) | |

The first row agrees with upper-cap's (2), which is \(0.927649\) at \(\kappa=7687/10000\), \(q=103/150\). The second row uses \(1-X(t)\) at every \(t\), with no interpolation, and \(1-X\) is constant below \(t=0.2\), which only helps the route. The counting curve is used on \([4/5,1]\) where it is better. For a global slope \(s\le6\) the program returns \(\sqrt{1-1/s}\) exactly (the corner and the line bind), so with this inequality the cap no longer limits the route. What limits it is the slope near the corner, where the per-centre ceilings stay above \(6\).

**Earlier counting model.** Before upper-cap, the region had the ray cap \(x\le1-G(1)=0.8427\) for \(t\ge1\) (counting lemma at \(b=1\)), Proposition A3 then had the floor \(\sqrt{0.8427}\approx0.918\), and the current region gave \(c=\sqrt{1-1/s}=0.92949\). These three values belong to that model only. In it, the program gives \(c\ge0.920903\) over every \(R\) ([allr_limit.log](allr_limit.log)) and \(0.921629\) at the matched radii with \(B\) interpolated ([ceiling_limit.py](ceiling_limit.py), [ceiling_limit.log](ceiling_limit.log)).

## 6. What would still pay

- **Escaping Proposition 1:** prove (5) only in averaged form, for one seed measure shared by all selected outsiders, or only for seed-like measures. The adversary of §3 uses a different test density for each centre, and the true configuration has one seed. Lever (a) of upper-new-lever needs about \(\beta\ge0.36\) near \(R=2\) and \(0.41\) near \(R=5/4\). That is above \(B(R)\), so it needs such a joint argument.
- **Within the route:** a per-radius certificate between \(0.2721\) and \(B(R)\). By §5 it is worth at most about \(0.0086\) in \(c\) (\(0.92762\to0.91900\)).

## Reproduction

From this folder, with Python 3, NumPy and SciPy. `ceiling_limit.py` imports `../upper-new-lever/lever_a.py`.

~~~sh
./run_all.sh        # about three minutes on one core; rewrites adv_*.npz, mesh/adv_*.npz and every log
~~~

The shipped `adv_*.npz` and `mesh/adv_*.npz` files are the adversaries behind the tables. To re-run only the exact checks on them, use `python3 -B exact_ceiling.py adv_R1.25_D48.npz` (and so on), and the last two lines of `run_all.sh` for §4–§5 (about 40 s). On this machine, `run_all.sh` regenerated identical numbers twice (with `OPENBLAS_NUM_THREADS=1`). If a different BLAS gives slightly different adversaries, the exact checker certifies whatever bound they give.
