# A compact certificate for the two-tent inequality (10) of the 24/25 plan (W5c)

Brief W5c of [PLAN.md](../../../ErdosSwarm/Erdos530Gap96/PLAN.md) ("The two-tent certificate"): the published checker of Lemma 4 ([upper-deletion-sharper §4](../upper-deletion-sharper/NOTES.md), [check.py](../upper-deletion-sharper/check.py)) stores 23,035 charge vectors (17,023,621 entries, about 119 MB, about 38 kernel-hours). The certificate here proves the same case inequalities. It has **826 integers (`row.json`, 5,712 bytes)**, **4,833 integer-checked cases (948,527 nodes)**, an estimated **10.4–11.0 kernel-minutes** by the plan's reference, and **0.9 minutes** by the local Lean calibration. It needs two small lemmas for W5b/W5e, stated and proved below. Status: computation (exact integers) plus paper proofs here; nothing is Lean-checked yet.

## 1. The box form of (10)

Put \(w_d=W(d/12)=[(72-|d|)_++1728\,\mathbf 1_{d=0}]/576\) and \(G_{jk}=w_{j-k}\) on the nodes \(0\le j,k\le n\). Let \(B\) be the window matrix with one row per window \(v=-71,\dots,n\): \(B_{vj}=1\) iff \(v\le j\le v+71\). Then \((B^TB)_{jk}=(72-|j-k|)_+\), so

\[ G=\gamma B^TB+dI,\qquad \gamma=1/576,\quad d=3 . \]

**Lemma A (box witness).** For every real \(h\) on the windows, every \(Z\) and every \(u\ge0\) on the nodes,
\[ u^TGu+2Z^Tu\ \ge\ 2\sum_ju_j-\gamma\|h\|^2-\frac1d\sum_j\bigl(1-\gamma(B^Th)_j-Z_j\bigr)_+^2 . \]
*Proof.* Expand \(\gamma\|Bu-h\|^2\ge0\): \(\gamma u^TB^TBu\ge2\gamma(B^Th)^Tu-\gamma\|h\|^2\). Add \(d\|u\|^2+2Z^Tu\) and take out \(2\sum u_j\). The remaining term at node \(j\) is \(du_j^2-2r_ju_j\) with \(r_j=1-\gamma(B^Th)_j-Z_j\). Over \(u_j\ge0\) it is at least \(-(r_j)_+^2/d\). \(\square\)

This is (1) of [grid-certificate-78](../grid-certificate-78/NOTES.md) with level 1. With \(Z=(25/4)w_{\cdot-i}\), so that \(2Z^Tu=s\sum_jw_{j-i}u_j\) for \(s=25/2\), the grid form of (9) at centre \(i\) holds as soon as
\[ \mathrm{cost}_{n,i}(h)=\gamma\|h\|^2+\tfrac1d\sum_j(r_j)_+^2\ \le\ n/12-2-1/50 . \tag{B} \]
With \(h=Bc\) one gets \(\mathrm{cost}\le c^TGc\) whenever \(c\) satisfies (10) (since then \(r_j\le dc_j\)). So (B) is never weaker than (10), and W5b can use Lemma A in place of the expansion of \((v'-c)^TG(v'-c)\). In the bulk, \(h\equiv6\) gives \(r_j=1/4\) and cost \(1/16\) per window \(+1/48\) per node \(=1/12\) per node.

**Integers.** Heights are \(h=H/C\) with \(C=2^{12}\) and integers \(H_v\). Put \(S_j=\sum_{v=j-71}^{j}H_v\), \(k_t=(72-|t|)_++1728\,\mathbf 1_{t=0}\) and \(R_j=2304C-4S_j-25Ck_{j-i}\), so that \(r_j=R_j/(2304C)\). Then (B) is equivalent to
\[ \mathrm{LHS}=600\Bigl(27648\sum_vH_v^2+\sum_j(R_j)_+^2\Bigr)\ \le\ \mathrm{RHS}=(50n-1212)\cdot15925248\cdot C^2 . \]
The slack in the units of (10) is \((\mathrm{RHS}-\mathrm{LHS})/(600\cdot15925248\,C^2)\).

## 2. Witnesses by superposition

Write \(a=i\) and \(b=n-i\) for the two arms. Reflection \(j\mapsto n-j\), \(v\mapsto n-71-v\) maps a witness for \((n,i)\) to one for \((n,n-i)\) with the same LHS and RHS, since \(w\) is even. So only \(a\le b\) is needed. `row.json` stores integer deviations from the bulk height \(6C\):

* `dE`: the end profile on windows \(-71..0\). The right end uses its mirror.
* `dC`: the centre profile on windows \(i-71..i\).
* `LC[a]`, for \(a<8\): a merged end-and-centre profile on windows \(-71..a+K_a\). Here \(K_a=72,6,0,\dots,0\).

Generic witness (\(a\ge8\)): \(H=6C+\)`dE`\(+\)mirror(`dE`)\(+\)`dC` shifted by \(i\), with the deviations added where they overlap. Short arms (\(a<8\)): \(H=6C+\)`LC[a]`\(+\)mirror(`dE`). Without the merged profiles, the generic witness fails only at \(a\le5\). There the centre sits within a few nodes of the end; the float optimum of (B) at \(a=0\) has slack only 0.010–0.022 for \(n\in[150,400]\).

The profiles are float optima, rounded (L-BFGS-B in `generate.py`):
* `dE` and `dC` come from the long case \((1440,720)\) with the deviations confined to those windows;
* `LC[a]` comes from the case \((a,T+K_a)\) with `dE` fixed at the right end.

Nothing in the floats is trusted; `verify.py` checks the integers. Probes: confining the deviations to \(-71..K_E\) and \(i-35-K_C..i-36+K_C\) gives slack 1.877 at \((K_E,K_C)=(36,36)\), 2.156 at \((54,54)\), and 2.1817 unconstrained (`support_probe.log`). A centre-agnostic witness fails by 1.59 (`agnostic_probe_k144.log`). The end costs 1.12 above \(n/12\) and an unadapted centre saves only 2.68, so the centre needs its own profile.

## 3. Stretching (for W5e)

**Lemma S.** Let \(H\) be a witness for \((n,i)\) and \(p\) a node with \(H_v=6C\) for \(v\in[p-71,p-1]\) and \(i\ge p+71\). Insert at \(p\) one window of height \(6C\) and one node. Windows \(v\ge p\) and nodes \(j\ge p\) move up by one, and the centre becomes \(i+1\). Then the new witness satisfies the same two conditions at \(p\). Its LHS grows by exactly \(600\cdot1327104\,C^2=50\cdot15925248\,C^2\), the growth of RHS. Hence the slack is unchanged, for any number of insertions.

*Proof.*
* \(\|H\|^2\) grows by \(36C^2\).
* A node \(j<p\) keeps its windows \([j-71,j]\), all below \(p\). Its distance to the centre stays at least 72, since \(i-j\ge72\) before and after. So \(R_j\) is unchanged.
* An old node \(j\ge p+71\) has new windows \([j-70,j+1]\). These are the old windows \([j-71,j]\), moved, and its distance to the centre is unchanged.
* An old node \(j\in[p,p+70]\) has new windows: old \([j-70,p-1]\), the new window, and old \([p,j]\). Compared with old \([j-71,j]\), the old window \(j-71\in[p-71,p-1]\) (height \(6C\)) is replaced by the new one (height \(6C\)). So \(S_j\) and \(R_j\) are unchanged.
* The new node \(p\) has windows old \([p-71,p-1]\) and the new one, so \(S=432C\). Its distance to the centre \(i+1\) is at least 72, so \(R=576C\).

The growth is \(600(27648\cdot36+576^2)C^2=600\cdot1327104\,C^2\). The windows \([p-71,p-1]\) do not move, and \(i+1\ge p+71\). \(\square\)

The right side is the same after reflection. With the profiles above, the generic witness has such a cut on the left once \(a\ge T=143\), at \(p=72\): `dE` ends at window 0 and `dC` starts at window \(i-71\). It has one on the right once \(b\ge143\). A merged profile `LC[a]` has a right cut once \(b\ge T+K_a\). Stretching the left of \((T,T)\) and the right of \((a,T)\) gives exactly the superposition witness of the larger case. `verify.py --replay 700` confirms this: all 117,501 cases with \(150\le n\le700\) pass, and every stretched case has exactly its base case's slack.

This replaces the paper's cut rule (plateaus of unit charge at arm length 720). The finite checks no longer need the clipping at 720.

## 4. Coverage and the exact check

The finite checks (`verify.cases`), for \(a\le b\) and \(a+b\ge150\):

| arms | covered by | checks |
|---|---|---|
| \(a,b\ge143\) | \((143,143)\), both cuts | 1 |
| \(8\le a<143\le b\) | \((a,143)\), right cut | 135 |
| \(8\le a\le b<143\) | direct | 4,624 |
| \(a<8\), \(b<143+K_a\) | direct | 65 |
| \(a<8\), \(b\ge143+K_a\) | \((a,143+K_a)\), right cut | 8 |

`verify.py` (standard library, Python integers) builds each witness from `row.json` and checks LHS ≤ RHS. At the cut cases it also checks the conditions of Lemma S, and at the start it asserts the three identities used in Lemma S and the row sum. Result (`verify.log`):

* 4,833 cases, 948,527 nodes, all pass.
* Least slack **0.000495**, at arms \((0,176)\) (direct, merged profile `LC[0]`). Least slack at a stretching base: 0.001928. Generic stretched slack: 1.855997.
* The margin \(1/50\) of (10) is inside the bound. These slacks are strict margins on top of it.

`tamper_test.py` checks that six damaged certificates are rejected. They change a centre height by 40 or an `LC[0]` height by 2, swap `LC[1]`, drop the end profile, lengthen it by one window (so the cuts fail), or lower \(T\) to 120. Small changes away from the arm-0 cases are absorbed by the generic slack, as they should be.

The tightest cases are all at \(a=0\), where even the float optimum leaves only about 0.01. If W5d wants more room, split arm 0's direct range \(b\in[150,214]\) into a few profiles.

## 5. Size and kernel-time estimate

* Data: 72 + 72 + 682 integers, 5,712 bytes of JSON (`row.json`). The paper's certificate needs about 119 MB.
* Replay: `verify.py` takes 0.85 s of CPU time.
* `benchmark.py` follows grid-certificate-78's method: five interleaved single-core runs against the integer replay of the 385 accepted 102/103 cells. The median ratio is 0.2603, and slowest-new over fastest-old is 0.2739. With the plan's 2,400-second reference that gives **10.41 (10.96) kernel-minutes**. With the local `lake env lean -j1` calibration (193.52 s, grid-certificate-78/run.log) it gives **0.84 (0.88) minutes** (`benchmark.log`). A second run (load 9) gave 9.76 (11.00) and 0.79 (0.89) minutes.
* This assumes a Lean checker that makes one pass per case with a running window sum, as `verify.py` does. The 4,624 direct cases dominate. A checker could also share each profile's own terms across cases, since only the overlap region changes.

## 6. What the later briefs need

* **W5b**: Lemma A (box form) instead of, or besides, the charge expansion. It is one squared norm plus a per-node completion of the square, like `grid_lower_of_check78` in `Erdos530Gap78/GridBridge.lean`.
* **W5d**: a `Nat`/`Int` test of LHS ≤ RHS for one case, built from the stored profiles, plus the cut test. `verify.lhs_rhs`, `generic`, `special` and `left_cut` are the specification.
  Done in `ErdosSwarm/Erdos530Gap96/Box*.lean`: `BoxSpec` (spec), `BoxCheck`/`BoxSound` (checker, `caseOK_spec`), `BoxReplay` (`box_replay`, `box_right_cut`, `box_left_cut`). `emit_lean.py` writes `BoxData.lean` and the replay modules from `row.json`.
* **W5e**: Lemma S, reflection, and the coverage table of §4 (finitely many bases, then induction on the arms).

## Reproduction

From this directory, offline. `generate.py` and the probes use numpy and scipy; `verify.py` uses the standard library only.

```
python3 -B generate.py              # writes row.json (~1 s); generate.log
python3 -B verify.py                # exact check (~1 s); verify.log
python3 -B verify.py --replay 700   # optional cross-check, ~50 s; replay.log
python3 -B benchmark.py             # kernel-time estimate (~30 s); benchmark.log
python3 -B tamper_test.py           # damaged certificates are rejected; tamper_test.log
python3 -B emit_lean.py --check     # W5d Lean data and replay modules (~2 s); emit.log
python3 -B support_probe.py; python3 -B agnostic_probe.py 144; python3 -B superpose_probe.py 0 36 400
```
