# DENSITY4_HFREE_K: max $H$ in layout B for $k=48..128$ (Erdős #530, BOUND part P6ε)

This note follows up the [open] item of [DENSITY4_HFREE](DENSITY4_HFREE.md) (P6l): in layout B ($\sigma_j=$ the $j$-th prime above $2S$), is $H^*=\max_\delta H_j(\delta)$ bounded in $k$ for $P\le\sigma_{\min}^t$, $t$ fixed? It does **not** close P6 (t-c96b0227a8) and proves no $k$-free bound on $H^*$. Notation is DENSITY4_HFREE's: $E_j=\{0\}\cup\pm\mathrm{diff}(D_j)$, $m_j(0)=6$, $m_j(\pm d)=1$, wheel-pair differences $\delta=\sigma_j\Delta+e$, $c=h_1+h_6$ pools with $m\ge1$, $H=h_1+6h_6$.

**Answer.**

- **[exact computation] $\max H$ does not stay in 13–15.** At $k=96$ it is **26** at every computed $P$ (4608 … 204800), attained at $\Delta=1$. At $k=48,64,128$ it is 15–16. At $P=\sigma_{\min}^2$ it is 18, 18, 20, 20 for $k=8,16,24,32$ and 21 at $k=48,64$. Mean $H$ stays at $0.37$–$0.40$ for every row.
- **[proved on paper] The $\Delta=1$ band is a $P$-free floor (Prop. 1).** For every $P\ge2$, $H^*(P)\ge B(k):=\max_{j,e}\sum_{j'\ne j}m_{j'}(\sigma_j+e-\sigma_{j'})$, and on the band $h_6\le1$. The $k=96$ value 26 is a band value (pool 18, $e=-158$, $\delta=8369=\sigma_3$, one $m=6$ pool and 20 $m=1$ pools).
- **[exact computation]** $B(k)$ for $k\in\{8,16,24,32,48,64,96,128,192,256,384,512\}$ is $7,7,8,10,15,15,26,16,17,22,20,15$: no growth trend beyond 26 up to $k=512$, but no bound either.
- **[proved on paper] Reduction (Prop. 2):** for $P\le\sigma_{\min}^t$, $H^*\le c^*+5(t+1)$, so $H^*$ is bounded in $k$ iff $c^*=\max c$ is. The $h_6$ bound $t+1$ is attained at $t=2$ (realised $\max h_6=3$ for $k=8..48$) [exact computation].
- **[heuristic]** Near the centre of the band the expected $c$ is about $\sum_{j'\le k}31/(2S_{j'}+1)$, which grows like $\Theta(\log k)$ (1.46 at $k=8$, 2.34 at $k=96$, 2.93 at $k=512$). So a $k$-free $H^*$ in layout B is **not expected**; a $\log k$-type growth is the natural guess. **[open]** both directions.

## 1. Computation

[density4_hfree_k.py](density4_hfree_k.py) imports `density4_hfree.layout` (layout B), `density4_hfree.direct` (independent per-$\delta$ decomposition) and `density4_rulers.greedy`/`check` unchanged. For every pool $j$, every $e\in E_j$ and every $\Delta\in[\mathrm{lo},P-1]$ ($\mathrm{lo}=0$ for $e>0$, the same-position class, else 1) it computes $H_j(\sigma_j\Delta+e)$ and $h_6$ with numpy: for each $j'\ne j$ and $r\in E_{j'}$ the solutions of $\sigma_j\Delta+e\equiv r\pmod{\sigma_{j'}}$ are one class mod $\sigma_{j'}$ (distinct primes), restricted to $\Delta\ge1$. For $\Delta\ge1$, $\delta>S\ge|r|$, so $\Delta_{j'}\ge1$ automatically; $\Delta=0$ carries no load (DENSITY4_HFREE Prop. 1). Every row re-checks about 200 seeded random entries and its argmax against `direct`, and asserts $n=k(31(P-1)+15)$.

Each row prints $\max H$, the argmax $(j,e,\Delta,\delta)$, the argmax's pool set $\{(j',e',m)\}$ with $m\ge1$ (so $c$ = its length), $\max h_6$, mean $H$ (unweighted, and weighted by $m_j(e)$), the top four values of the $H$ histogram with counts, and the $m$-weighted tail $\#_w\{H\ge t\}$ for $t\in\{1,2,3,4,6,7,8,12\}$ next to the total weight $36k(P-1)+15k$.

| $k$ | $P$ | $\max H$ | $c$ at argmax | $\max h_6$ | mean $H$ | argmax $(j,e,\Delta,\delta)$ | $\#_w\{H\ge12\}$/weight |
|---|---|---|---|---|---|---|---|
| 48 | 4608 | 15 | 15 | 2 | 0.3959 | (1, -6, 1, 4073) | 5.1e-05 |
| 48 | 9216 | 15 | 15 | 2 | 0.3958 | (1, -6, 1, 4073) | 4.7e-05 |
| 48 | 65536 | 15 | 15 | 2 | 0.3958 | (1, -6, 1, 4073) | 4.7e-05 |
| 48 | 204800 | 16 | 6 | 2 | 0.3958 | (1, -8, 102029, 416176283) | 4.9e-05 |
| 64 | 4608 | 15 | 15 | 1 | 0.3874 | (1, -4, 1, 5553) | 5.5e-06 |
| 64 | 9216 | 15 | 15 | 2 | 0.3891 | (1, -4, 1, 5553) | 3.2e-05 |
| 64 | 65536 | 16 | 6 | 2 | 0.3897 | (17, -151, 45470, 258678679) | 4.6e-05 |
| 64 | 204800 | 16 | 6 | 2 | 0.3897 | (1, 11, 111811, 621333738) | 4.8e-05 |
| 96 | 4608 | 26 | 21 | 1 | 0.3879 | (18, -158, 1, 8369) | 1.9e-05 |
| 96 | 9216 | 26 | 21 | 2 | 0.3900 | (18, -158, 1, 8369) | 4.7e-05 |
| 96 | 65536 | 26 | 21 | 2 | 0.3896 | (18, -158, 1, 8369) | 4.7e-05 |
| 96 | 204800 | 26 | 21 | 2 | 0.3897 | (18, -158, 1, 8369) | 4.8e-05 |
| 128 | 4608 | 16 | 16 | 1 | 0.3874 | (3, 68, 1, 11217) | 4.5e-06 |
| 128 | 9216 | 16 | 16 | 1 | 0.3874 | (3, 68, 1, 11217) | 2.2e-06 |
| 128 | 65536 | 16 | 16 | 2 | 0.3893 | (3, 68, 1, 11217) | 4.5e-05 |
| 128 | 204800 | 16 | 16 | 2 | 0.3895 | (3, 68, 1, 11217) | 4.7e-05 |
| 8 | 410881 $=\sigma_{\min}^2$ | 18 | 3 | 3 | 0.3838 | (8, 193, 403700, 273305093) | 4.0e-05 |
| 16 | 1957201 $=\sigma_{\min}^2$ | 18 | 3 | 3 | 0.3729 | (13, -321, 1893994, 2805004793) | 4.2e-05 |
| 24 | 4255969 $=\sigma_{\min}^2$ | 20 | 5 | 3 | 0.3859 | (20, 348, 4174105, 9237294713) | 4.6e-05 |
| 32 | 7327849 $=\sigma_{\min}^2$ | 20 | 5 | 3 | 0.3962 | (23, 196, 7320465, 20943850561) | 4.9e-05 |
| 48 | 16638241 $=\sigma_{\min}^2$ | 21 | 6 | 3 | 0.3958 | (42, 1073, 16539210, 73450632683) | 4.9e-05 |
| 64 | 30880249 $=\sigma_{\min}^2$ | 21 | 6 | 3 | 0.3898 | (55, 1883, 30849108, 186236066879) | 4.8e-05 |

Rows **not run**: $P=\sigma_{\min}^3$ for $k=8,16,24,32,48,64$ ($P=2.6\cdot10^8$ to $1.7\cdot10^{11}$, above the script's `PMAX` $=3.1\cdot10^7$; printed as `NOT RUN` in the log), and $P=\sigma_{\min}^2$ for $k=96,128$ ($P\approx7\cdot10^7$ to $1.2\cdot10^8$; not in the script's `KT` list at all). The cost is about $k\cdot31\cdot P$ array updates: the $k=48$, $P=\sigma_{\min}^2$ row took 369 s, so $k=128$ at $\sigma_{\min}^2$ would take roughly 1–2 hours, and $\sigma_{\min}^3$ is out of reach by this method. The $\sigma_{\min}^2$ column therefore stops at $k=64$ (that row took 622 s here; north-wren's independent timing was 11m15s, 399 MB), and $t=3$ has no data.

**Where the maxima come from.** In the main rows ($P\le204800<\sigma_{\min}^2$) the maximum is almost always on the $\Delta=1$ band (§2), with $c=H$ or $c=H-5$ and $h_6\le1$; the exceptions ($k=48$, $P=204800$; $k=64$, $P\ge65536$) have $H=16$ from $c=6$, $h_6=2$. At $P=\sigma_{\min}^2$ every maximum has $h_6=3$, the most Prop. 2 allows at $t=2$, plus $c-h_6\le3$ pools with $m=1$.

**Weighted tail.** The fraction $\#_w\{H\ge12\}/(\text{total weight})$ (last column) is $2\cdot10^{-6}$–$5.1\cdot10^{-5}$ in every row, $4.5$–$4.9\cdot10^{-5}$ in every row with $65536\le P\le204800$ ($k=48..128$), and $4.03\cdot10^{-5}$, $4.16\cdot10^{-5}$, then $4.6$–$4.9\cdot10^{-5}$ in the $\sigma_{\min}^2$ rows for $k=8,16$ and $k=24..64$. So the histogram tail that Prop. 5 of DENSITY4_HFREE needs is flat in $k$ over this range [exact computation]; only the extreme value moves.

**Spot check of one maximum from the definition** (done by hand-written code independent of both `direct` and the numpy loop, not part of the script): $k=96$, $S=4175$, $\sigma_{18}=8527$, $\delta=8369=\sigma_{18}-158$, and $158\in\mathrm{diff}(D_{18})$. Counting, for each $j'\ne18$, the label pairs $(x,y)\in D_{j'}^2$ and $\Delta'\in\{1,2\}$ with $\sigma_{j'}\Delta'+y-x=\delta$ gives pool 3 with 6 pairs ($\sigma_3=8369$, $x=y$) and pools 20, 22, 38, 39, 53, 64, 67, 69, 73, 74, 77, 78, 84, 85, 88, 90, 91, 92, 94, 95 with one pair each: $H=26$, matching the log.

## 2. The $\Delta=1$ band

**Prop. 1 [proved on paper].** In layout B, for every $j$, $e\in E_j$ and every $P\ge2$, the wheel-pair difference $\delta=\sigma_j+e$ is realisable ($\Delta=1$), and
$$H_j(\sigma_j+e)\ \ge\ \sum_{j'\ne j}m_{j'}(\sigma_j+e-\sigma_{j'}),\qquad h_6(\sigma_j+e)\le1 .$$
Hence $H^*(P)\ge B(k)$ for every $P\ge2$.

*Proof.* If $m_{j'}(\sigma_j+e-\sigma_{j'})\ge1$ then $e':=\delta-\sigma_{j'}$ has $|e'|\le S_{j'}<\sigma_{j'}/2$, so $\delta=\sigma_{j'}\cdot1+e'$ is the unique decomposition with $|e'|\le\sigma_{j'}/2$ and $\Delta'=1\ge1$: pool $j'$ contributes exactly that $m_{j'}(e')$ to $H$, and pools not in the sum contribute $\ge0$. For $h_6$: $e'=0$ means $\sigma_{j'}\mid\delta$. Two distinct such $j'$ would give $\sigma_a\sigma_b\mid\delta$ (distinct primes), so $\delta\ge\sigma_a\sigma_b>\sigma_{\min}^2$; but $\delta=\sigma_j+e\le\sigma_{\max}+S<\sigma_{\min}^2$ by Lemma 0. $\square$

**Lemma 0 [proved on paper, all $k\ge1$].** In layout B, $\sigma_{\max}+S<\sigma_{\min}^2$.

*Proof.* $\sigma_{\min}>2S$, so $\sigma_{\min}^2>4S^2$; it suffices that the $k$-th prime above $2S$ is $\le y:=4S^2-S-1$, i.e. $\pi(y)-\pi(2S)\ge k$. By Lemma 1 of DENSITY4_PROOF $S\ge15k\ge15$, so $y\ge3S^2\ge17$ and $\ln y<2\ln(2S)$. Rosser–Schoenfeld (1962): $\pi(x)>x/\ln x$ for $x\ge17$ and $\pi(x)<1.25506\,x/\ln x$ for $x>1$. Hence $\pi(y)-\pi(2S)>\frac{1.5S^2-2.52S}{\ln(2S)}=S\cdot\frac{1.5S-2.52}{\ln(2S)}\ge S\ge k$, since $1.5S-2.52\ge\ln(2S)$ for $S\ge15$ ($19.98>3.41$ at $S=15$, and the left side grows faster). $\square$

(Earlier versions of this note used the measured ratio $\sigma_{\max}<1.118(2S+1)$, valid only for $k\le200$; Lemma 0 replaces it, so Prop. 1 holds for every $k$.)

The script's `band` asserts that the inequality is an **equality** (against `direct`) on every band entry for every $k$ in its list, so $B(k)$ is exactly the band's maximum there [exact computation]. (In general a pool $j'$ could also contribute through $\Delta'=2$, when $\delta$ is within $S$ of $2\sigma_{j'}$; this needs $e$ near $S$ and $\sigma_j$ near $\sigma_{\max}$, and only adds to $H$.)

So the band is a $P$-free floor under $H^*$: whatever $t$ one allows, $H^*\ge B(k)$, and $B(96)=26$. The band is a one-dimensional count: the $\Delta'=1$ contribution to $c(\delta)$ on the band is the multiplicity of $\delta$ in the union of the $k-1$ translated sets $\sigma_{j'}+E_{j'}$; it equals $c(\delta)$ wherever no pool contributes through $\Delta'\ge2$, which the `band` assertion confirms for every $k$ in `KBAND` [exact computation], but is only a lower bound for $c$ in general. These $31k$ points lie in an interval of length about $2S+(\sigma_{\max}-\sigma_{\min})$, so the **average** multiplicity is $\le31k/(2S)<1.04$ (since $S\ge15k$), but the small rulers all sit near the centre (for the greedy, $20\le S_{j'}/j'\le43.9$ and $S_{j'}$ is increasing, for $j'\le512$; one-line computation, not in the log).

**[heuristic] Centre density.** If the 31 points of $\sigma_{j'}+E_{j'}$ were spread evenly over $[\sigma_{j'}-S_{j'},\sigma_{j'}+S_{j'}]$, the expected multiplicity at a centre point would be $\lambda(k)=\sum_{j'\le k}31/(2S_{j'}+1)$, which is $1.457,1.698,1.944,2.090,2.193,2.337,2.439,2.583,2.686,2.830,2.933$ at $k=8,16,32,48,64,96,128,192,256,384,512$ (one-line computation from `greedy(512)`, not in the log), i.e. $\approx0.35\ln k+0.7$. With $\approx10^2k$ centre points per $j$, a Poisson model puts the maximum of $c$ around 10–15 and slowly growing, plus 5 when the centre point is itself a $\sigma_{j'}$ — consistent with the observed $B(k)$ but not a proof. Under this heuristic $H^*$ is **not** $k$-free in layout B; it grows at most like $\log k$ times a slowly varying factor.

## 3. Reduction to $\max c$

**Prop. 2 [proved on paper].** In layout B with $P\le\sigma_{\min}^t$, $t\ge0$ an **integer**, every realisable $\delta$ has $h_6\le t+1$ and $H\le c+5(t+1)$. So $\sup_kH^*<\infty$ iff $\sup_kc^*<\infty$.

*Proof.* DENSITY4_HFREE Prop. 2 gives $\sigma_{\min}^{h_6}<\sigma_{\max}P<\sigma_{\min}^{t+2}$ (as $\sigma_{\max}<\sigma_{\min}^2$ by Lemma 0), so $h_6<t+2$, i.e. $h_6\le t+1$ because $h_6$ and $t$ are integers (for real $t\ge0$ the same argument gives $h_6\le\lceil t\rceil+1$); and $H=c+5h_6$. $\square$

The bound $h_6\le t+1$ is attained at $t=2$: the log's $\max h_6$ is 3 at $P=\sigma_{\min}^2$ for $k=8,16,24,32,48$ (the argmax at $k=32$ has pools 1, 6, 18 all at $e'=0$) [exact computation]. In the main rows ($P\le204800<\sigma_{\min}^2$) it is 1–2.

What remains for a $k$-free $H^*$ is therefore a $k$-free $c^*$. DENSITY4_HFREE Prop. 4 (CRT) bounds the number of $\Delta$ with $c\ge t$ only while $t\le t^*(P,k)$; the band shows that the "+1" in that count is really used: at $k=96$ a single $\Delta$ (namely $\Delta=1$) has $c=21$. **[open]** A proof that $c^*=O(\log k)$ (matching the heuristic) or $O(1)$; or a layout that spreads the small rulers' slots so that the band's centre density is $k$-free (e.g. ordering slots so that $|\sigma_j-\sigma_{j'}|$ is large when $S_{j'}$ is small).

## Claims

- [proved on paper] Lemma 0 ($\sigma_{\max}+S<\sigma_{\min}^2$ for all $k$, via Rosser–Schoenfeld); Prop. 1 (band inequality, $h_6\le1$ on the band, $H^*(P)\ge B(k)$ for all $P\ge2$); Prop. 2.
- [exact computation] Equality in Prop. 1 on every band entry for $k$ in `KBAND` (asserted).
- [exact computation] Every number in §1's table and the $B(k)$ list (density4_hfree_k.log); the hand spot check at $k=96$.
- [heuristic] The centre-density $\lambda(k)$ reading and the expected $\log k$-type growth of $H^*$.
- [open] A $k$-free (or $O(\log k)$) bound on $c^*$ or $H^*$ in layout B for $P\le\sigma_{\min}^t$; P6 itself.
- [DENSITY4_CSTAR](DENSITY4_CSTAR.md) gives the exact maximum for scaled prime slots at every position budget and a bound independent of $k$ at fixed $t$.

## Reproducing

`python3 -IB density4_hfree_k.py > density4_hfree_k.log` (assertions on; needs numpy, tested with 1.26.4; imports density4_hfree, and through it density4_hdist and density4_random, so run it inside the repository). Per-row times and peak RSS go to stderr. **Runtime:** 27 min 45 s wall (`total 1664.6s`), peak RSS 399 MB (the $k=64$ $\sigma_{\min}^2$ row), with another 300 MB job running in parallel on the same 4-core machine; the $\sigma_{\min}^2$ rows dominate (k=32: 86 s, k=48: 400 s, k=64: 622 s), every main row takes 4–80 s and the band section 10 s. Log sha256 `7dc0078136937c60200ddfc009caaa2eeeea509d68eb306c88dc2bd558fc9fff`. Every line other than the added $k=64$ $\sigma_{\min}^2$ row and the $\sigma_{\min}^3$ `NOT RUN` lines (whose `PMAX` changed) is byte-identical to the first version's log (sha `665d5fef…a115`, which two parallel runs reproduced), and that row matches cx-north-wren's independent rerun of `run_row` (max H 21, pool 55, $e=1883$, tail $3{,}420{,}461/71{,}148{,}092{,}352$). To check a subset quickly, edit `KS`/`PS`/`TPOW`/`KBAND` at the top. Existing scripts and logs are unchanged.
