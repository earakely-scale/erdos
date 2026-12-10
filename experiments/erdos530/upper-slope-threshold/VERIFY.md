# Independent verification of the finite thresholds (t-b6bab7ad90)

This file checks Theorem 1 and Corollary 2 of [NOTES.md](NOTES.md) (task t-34ba77a705). The verifier neither wrote nor accepted that task. [verify_rows.py](verify_rows.py) was written from the NOTES text alone and does not import or read `check.py`. It uses `fractions.Fraction` for every decision. Square roots, cube roots and logarithms are dyadic enclosures at 1400 bits, rounded in the direction that makes each tested inequality harder. Logarithms use integer fixed-point `2 atanh((y-1)/(y+1))` sums on \([1,2]\) with a geometric tail bound.

~~~sh
python3 -B experiments/erdos530/upper-slope-threshold/verify_rows.py            # 7 rows, about 1 s
python3 -B experiments/erdos530/upper-slope-threshold/verify_rows.py --search 0.937293727307507376983352
~~~

**Verdict: all seven rows of Theorem 1 hold.** I found no error that changes a cutoff. The proof steps below are marked *checked* where I re-derived them, and *cited* where they rest on an earlier accepted note that this task did not ask me to re-derive.

## Rows

For each row the script recomputes \(m_0\) from the cutoff. For the \(\lceil q2^B\rceil\) rows it checks \(M(N_0)\ge m_0^2\) and \(M(N_0-1)<m_0^2\), where \(M(N)=\lfloor N/q\rfloor\). For \(2^{342}\) it checks \(m_0=\lfloor\sqrt{\lfloor2^{342}/q\rfloor}\rfloor\). It then tests \(m_0\ge4096\), \(p\le1\), \(L_1^2\le2m_0\), \(1024L^2\le Am_0\), \(L\ge1024\), \((16/15)CJ\le36L^2\), \(f_0<3/L\) and \(q-3/L\ge7/8\). It recomputes the first-pass error \(E_1\) and, on each of the 59 intervals, \(f_l\) from (4), \(r\), \(a_0,a_1,a_2,\omega\), \(\eta\) and \(K_l\) from (6). \(\eta\) and \(\kappa\) are chosen as in §5: the enclosed maximum plus \(1/m_0\). Then every strict inequality is re-tested with those values: the first-pass contradiction, all four conditions of (5), \(\kappa-f_l\ge q+\eta\), \(z>0\) with \(K_l<z^2/(2q\delta(1+\eta))\), \(q<\kappa\le9/10-1/m_0\) and \(\kappa^2\le c^2q\). That is 191 or 192 checks per row, and all pass.

| \(c\) | \(N_0\) | my \(\kappa\) | `check.py` \(\kappa\) | binding interval | \(c^2q-\kappa^2\) | verdict |
|---|---|---|---|---|---:|---|
| 47/50 | \(\lceil q2^{242}\rceil\) | 0.8809398151139568 | 0.8809398151145444 | tail \([19/16,77/64]\) | \(2.05\cdot10^{-4}\) | holds |
| 15/16 | \(\lceil q2^{316}\rceil\) | 0.8787107294931938 | 0.8787107294932401 | tail \([19/16,77/64]\) | \(3.76\cdot10^{-6}\) | holds |
| 0.937378481 | \(2^{342}\) | 0.8785989700678320 | 0.8785989700678512 | tail \([75/64,19/16]\) | \(5.03\cdot10^{-10}\) | holds |
| 0.9373 | \(\lceil q2^{420}\rceil\) | 0.8785253483637310 | 0.8785253483637324 | tail \([19/16,77/64]\) | \(1.09\cdot10^{-7}\) | holds |
| 0.93729373 | \(\lceil q2^{650}\rceil\) | 0.8785195336572680 | 0.8785195336572680 | tail \([19/16,77/64]\) | \(2.05\cdot10^{-10}\) | holds |
| 0.937293727307516 | \(\lceil q2^{1024}\rceil\) | 0.8785195312500068 | 0.8785195312500068 | tail \([37/32,75/64]\) | \(2.21\cdot10^{-15}\) | holds |
| 0.937293727307507377 | \(\lceil q2^{1536}\rceil\) | 0.878519531250000000000158 | 0.878519531250000000000158 | tail \([73/64,37/32]\) | \(2.71\cdot10^{-20}\) | holds |

My enclosures are slightly tighter, so my \(\kappa\) is never larger than the submitted one at 24 printed digits. The last row agrees to all 24. Both scripts pick the same binding interval in every row. In the \(2^{342}\) row, \(\sqrt{\kappa^2/q}=0.93737848069\ldots\) with my \(\kappa\). This lies strictly between 0.937378480 and 0.937378481, so the claim that 0.937378481 is the smallest nine-place decimal for these levels also holds with my enclosures. In the last row \(\sqrt q=0.9372937273075073769833\ldots\), so \(c-\sqrt q<1.7\cdot10^{-20}\), as stated.

**Corollary 2 search.** `--search c` runs the §6 progression \(b=128+32j\), \(L_1=2^{\lfloor(b-32)/3\rfloor}\), \(L=2^{\lfloor(b+\lfloor\log_2b\rfloor)/5\rfloor-5}\). It returns the first \(b\) where every row check passes. It agrees with `check.py --coefficient` on three inputs. For 47/50 both give \(\lceil q2^{256}\rceil\). For 0.9373 both give \(\lceil q2^{448}\rceil\). For 0.937293727307507376983352 both give \(\lceil q2^{1728}\rceil\). On the fixed \(2^{1536}\) levels this last coefficient fails \(\kappa^2\le c^2q\) by \(2.8\cdot10^{-22}\), as expected.

## Proof steps

| Step | Status | What I checked |
|---|---|---|
| Lemma 3, signed displacement count | checked | Strips of \(a\) sites give at most \(ij\) differences \(>b\) and at least \(\binom i2+\binom j2\) distinct ones \(\le a\). Brute force over 11,910 \((I,x)\) cases on random Sidon sets in \([M]\), \(M\le70\). |
| Lemma 3, exceptional points | checked | Ambient interval \(<(1+1/13)M\) sites. \(\lvert T_x\cap T_y\rvert\le1\) is brute-forced. Cauchy–Schwarz with \((k+n-1)/n\le1+9/80\) at \(n\ge8m\) and \(D_{\rm av}/M\le1+1/13-q^2/2+1/4096\), using \(9/(10m)\le1/4096\). The strict rational inequality holds: 0.77008… > 0.76904…. |
| Lemma 3, sampling and count | checked | Each vertex lies in at most 4 triples (once in each of the first two roles, twice as \(c'\)), brute-forced. Greedy gives \(m/12288\) disjoint supports, \(p^3m/12288=2\log M\), union over \(\le M\) outsiders plus Markov \(\le1/2\), \(\sum_{j\le J}M^j\le M^{J+1}\). |
| Lemma 4, new counting | checked | Cauchy–Schwarz on \(B\) gives \(T\le Kn\) under \(H^2\ge KnJ/(K-1)\). The inverse-closed list has at most \(2Kn/H\) maps and weight \(2Kn\). Two distinct isometries overlap in at most \(J\) points (translation: signed difference count; reflection: ordered sum count). The selection charge is \(\sum J\min(w_g,w_h)\le J\cdot\frac{\lvert\text{list}\rvert}2\cdot\sum w=2K^2n^2J/H\). Unlisted maps cost \(2nLH\). |
| Lemma 4, inherited deletions; (2), (3) | cited | The edge, progression, quadruple and seed-completion costs \(nL(1+300J)+48P+100Q_4\) come from [upper-deletion-sharper §3](../upper-deletion-sharper/NOTES.md). (2), (3), \(W_0\) and the grid come from [upper-slope](../upper-slope/NOTES.md), which has its own [independent replay](../upper-slope/VERIFY.md). |
| §3 first refinement, \(E_1\) | checked | I re-derived each term from (1)–(3) with \(K=2,\ H=3\sqrt m,\ R=1,\ J=2,\ V_S=0\), \(n=\lceil m\rceil\le Cm\) and \(\lvert S\rvert\le m\). The hypothesis is \(4n\le9m\). \(Q_4\le2mL_1^3\) and \(P\le\sqrt{312}\,m^{3/2}\sqrt{L_1}\). If fewer than \(m\) outsiders remain, the output has \(<k+m\le Am\) points. The record bound \(12\lvert C\rvert/L\) is cited from [upper-sharper-threshold](../upper-sharper-threshold/NOTES.md), where the three rule groups record \(2n/L+4n/L+6n/L\). |
| Lemma 5, record fraction (4) | checked | Degrees stay at most \(3L\), and stored degrees at most \(24L^2\) at a vertex and \(2L+2\) at a pair. Edge and triple insertion counts give \(e\) and \(z\). Each recorded point costs \(L\) removals, \(8L^2\) fresh edges or \(1024L^3\) fresh triples. Monotone in \(u\). *Wording nit:* \(w\) must count recorded vertices as well as removed ones, since recorded vertices also leave \(U\) with their edges. The bound \(w\le(A-u)m\) is unchanged. |
| Lemma 5, \(J\), \(Q_4\), \(V_S\), \(P\) | checked | Matching: \(\binom j2\le j(16L^2-1)/2+j(2L-1)\) gives \(j\le16L^2+4L-2\), so \(J=32L^2+8L\). \(Q_4\le256n_0L^3+8n_0L^2\le1024n_0L^3\). \(V_S\le\lvert S\rvert+3Q_4\). Energy \(30n_0^2L+2n_0^2+4n_0\le39n_0^2L\) when \(Q_4\le n_0^2L\), and that needs \(1024L^2\le n_0\). |
| Lemma 6 | checked | Re-derived in full. \(\theta\in[\eta/(2\delta),1]\). \(r\le R\le R_*\). \(\lvert v-1\rvert\le\rho\theta\). \(n\le Cm/R\) needs \(R/m\le C-1-\rho=1/40\). The \(K=16\) hypothesis needs \(L\ge11\). The terms \(a_0/\sqrt R,\ a_1,\ a_2R\) come term by term. The lower bound \(2\eta\) follows from \(-v-1/v=-2-(v-1)^2/v\), and the quadratic in \(\eta\) is the stated root. The seed-window inequality is cited from [upper-deletion-sharper (5)](../upper-deletion-sharper/NOTES.md). |
| §5 deletion tail | checked | \(B_y\le A_y^{1+\delta}\) since \((1+\delta)q=1-\delta^2\). \(p_v(1-p_v)\le q\delta\) for \(p_v\ge q>1/2\). Markov's inequality at the stated \(v\) gives \(z^2/(2q\delta(1+\eta))\). The graph moment bound \(\mathbb Ey^X\le A^{m(x-t)}B^{mt}\) is cited from [upper-threshold §5](../upper-threshold/NOTES.md). |
| §5 count (6) and host | checked | Lemma 3 gives \((2p+1/m)\log M\). The first records are \(f_1(1+\log(L_1/12))\), the final records \(f_l(1+\log(A/f_l))\), and the mode and 59-interval union \((\log2M+\log59)/m\). The \(m\)-dependent terms decrease for \(\log m>4\). \(N\) is the binomial mode. \(k-1<\kappa m\le c\sqrt N\) from \(\kappa^2\le c^2q\). The host lies in \([2N]\). |
| §5 "Where the old cutoff was spent" | not checked | Explanatory. It does not enter Theorem 1. |
| §6 Corollary 2 | read; search cross-checked | The orders are \(a_0=O(g)\) with \(L\asymp(m_0\log m_0)^{1/5}\), a final record cost \(O(g^2)\), and \(z\asymp\sqrt K\). Together they give \(\kappa=q+O(g)\). The rate is not separately computed. The level progression is reproduced by `--search` (above). |

Logs: `verify_rows.py` prints `ALL ROWS HOLD` (rc 0). `check.py` (rc 0) prints the \(\kappa\) values in the table.
