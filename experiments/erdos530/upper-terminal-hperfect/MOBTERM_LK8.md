# MOBTERM_LK8: at L = 10 the padded host's rule-4 No phase removes a core site (rule 1)

Erdős #530, BOUND P9as (t-976820e09b). This note answers [MOBTERM_LK6 §3](MOBTERM_LK6.md) [open] item 3: does the padded host of MOBTERM_LK §1, built at $L=10$ for the eleven-row Möbius core $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` ($n=2473$, $D=191$, $G[X]$ with 2,583 edges), terminate with $X\subseteq U$ as it does at $L=11$? Notation is that of MOBTERM_LK3–6. [Script](mobterm_lk8.py) · [Run log](mobterm_lk8.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (b).** No. The host builds at $L=10$, and its four Yes queries behave exactly as at $L=11$. The rule-4 No phase on $X$ then starts. At **No query 387**, which adds the edge $P=\{13842,17280\}$ (live load 1,679 ≥ $T_4(10)=1600$), site **13842 reaches degree 10 = $T_1(10)$**. Its degree is made up of 2 edges of $G[X]$ and 8 `4no` edges, at partners 12123, 13269, 13460, 14224, 14415, 14606, 15561 and 17280. Every other site still has degree < 10 at that point. `refine` tests rule 1 before rule 4, and $13842\notin I$, so rule 1 removes 13842 before query 388. So **$X\not\subseteq U$** for this host at $L=10$. This is the "vertex reaching degree ≥ $T_1$ and getting removed" failure of the task. **[exact computation + paper proof]**

## 1. Host and Yes phase at L = 10 (Part C) [exact computation]

The script rebuilds the padded host with `mobterm_lk3.host_indices` and `mobterm_lk.separated_host` at $L=10$ and reruns MOBTERM_LK6 Part C's host checks:

- The host has 3,817 pad pairs and $|C|=10116$, with $4H=2.69\cdot10^{13}<A=8.3\cdot10^{14}$.
- `check_pad_quads`: of 136,470,825 four-sets of $U$, none that touches a pad is edge-free.
- `check_queries`: the four recorded pairs are, in turn, the lexicographically least eligible pairs, and each inserts its class of 1,600 edges. Together, the inserted edges inside $X$ are exactly $G[X]$ (asserted against `mobterm_lk4.induced_edges`).
- $X\cap I=\emptyset$. Every site of $X$ lies in at most 420,057 four-sets on $X$, below $T_5(10)=1{,}024{,}000$, so rule 5 never fires on $X$.

So after the fourth Yes the situation is the one in MOBTERM_LK6 §1: no triples are stored, degrees on $X$ are at most 4, and the active four-sets are exactly the $G[X]$-edge-free four-sets on $X$.

## 2. The rule-4 replay (Part R) [exact computation + paper proof]

The replay is MOBTERM_LK6 Part B's argument, unchanged. Only pairs of $X$ that lie in ≥ $T_4$ four-sets on $X$ can ever be eligible. Loads only decrease. `refine` queries the lexicographically least eligible pair (`s4[i4]`; the shift preserves order). Each such query is a No, since $X\cap I=\emptyset$. It adds that one `4no` edge, which kills every live four-set through it. Rules 2 and 3 have no triples and rule 5 is ineligible (§1). Rule 1 is the only rule that can interrupt, and it does so as soon as some degree reaches $T_1$ (Part A, `mobterm_lk6.part_a`, on the source of `reach_fastrefine.refine`).

**Implementation and validation.** At $L=10$ there are 5,490 candidate pairs instead of 395. So the replay is vectorised (`mobterm_lk8.replay`): four-sets are numpy index 4-tuples, edge-freeness is tested against an adjacency matrix, and loads are updated with `np.subtract.at`. The candidates are `mobterm_lk3.heavy_pairs`. Two checks tie this to the earlier code:

- At $L=11$ the vectorised replay reproduces `mobterm_lk6_S_L11.txt` exactly: 187 queries, SHA-256 `8c569961…`, asserted.
- At $L=10$, the initial loads of 41 evenly spaced candidates are recounted with `mobterm_lk3.edge_free_pair_load`.

**Numbers at L = 10.**

- There are 5,490 candidates. Their pool holds 6,226,269 edge-free four-sets on $X$.
- 4,639 candidates are eligible after the Yes phase, and the largest load is $T_4+660$. The pool four-sets through an eligible pair number 5,942,627. All three figures agree with MOBTERM_LK4 §2, whose "excess 661" is load $-(T_4-1)$.
- The first degree-$T_1$ event comes at query 387 (above).

**Counterfactual, rule 1 ignored (for scale only, not a run of `refine`).** If rule 1 is suppressed, the replay needs 1,688 No queries before no pair is eligible (max live load 1,598). The degree in $G[X]+S$ then reaches 30, and 167 sites have degree ≥ 10. The differences of $S$ are mostly $9D$ (472), $2D$ (259), $3D$ (169), $18D$ (157), $4D$ (151) and $5D$ (107). So the failure is not marginal: about nine times as many No edges are needed as at $L=11$ (1,688 vs 187), or about 4.4 times as many as the 387 queries at which rule 1 first fires, and the load spreads over many sites (167 reach degree ≥ 10 = T1). **[exact computation]**

## 3. What this leaves [open]

- **This host at L = 10 is excluded.** What happens after 13842 is removed (further removals, and whether the run still yields some terminal graph useful for $c$) is not followed. Once a core site is removed, the core argument of MOBTERM_LK2 / MOBTERM_TAU6 no longer applies as stated, because it needs all of $X$ in $U$. **[open]** → Followed in [MOBTERM_LK16](MOBTERM_LK16.md): the run stops after 1,194 No queries and 70 removals; the final graph on $U\cap X$ (2,403 sites, max degree 9) is not h-perfect (42 certified atoms). **[exact computation]**
- **Other hosts.** Hosts at $L=10$ with other pads or record sums, or with extra designated edges spreading the degree, are not studied. The counterfactual above, with max degree 30 against $T_1=10$, suggests the rule-4 route at $L=10$ needs a substantially different final graph on $X$. **[open]** The host-independent necessary condition is settled in [MOBTERM_LK15](MOBTERM_LK15.md): a graph $H\supseteq G[X]$ with $\Delta(H)\le9$ (even $\le6$) and every pair load $<T_4(10)$ exists, so the degree cap alone does not exclude $L=10$. Whether a host can realise such an $H$ is still open.
- $L\le9$ was not run: $T_4$ and $T_1$ only decrease.

No Lean changes. Imported modules (`ep2`, `mobterm`, `mobterm_lk`, `mobterm_lk2`, `mobterm_lk3`, `mobterm_lk4`, `mobterm_lk6`, `reach_fastrefine`) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed (needed by `ep2`):

```sh
python3 -IB mobterm_lk8.py > /tmp/mobterm_lk8.log
cmp /tmp/mobterm_lk8.log mobterm_lk8.log
```

The run takes about 2.8 min (166 s measured) at 1.6 GB peak RSS. Time and RSS go to stderr, so the log has no timing lines. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
