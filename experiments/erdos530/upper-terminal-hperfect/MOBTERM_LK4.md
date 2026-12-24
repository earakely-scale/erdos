# MOBTERM_LK4: stored triples and levels $L\le11$ for the k = 11 Möbius core

Erdős #530, BOUND P9ai (t-2d01c2baff). This note answers the [open] line of [MOBTERM_LK3 §3](MOBTERM_LK3.md): could stored rule-2/3 triples rescue a level $L\le11$ for EP2's eleven-row core while $G[X]$ stays the induced four-relation graph? Notation is that of MOBTERM_LK3. [Script](mobterm_lk4.py) · [Run log](mobterm_lk4.log) · [Triple set, L=11](mobterm_lk4_triples_L11.txt)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (b) on $X$, with a sharp reduction (c) for the rest.** The triple budget does **not** exclude $L=11$. An explicit set $T_{11}$ of 14,503 triples on $X$ meets every terminal condition that the final table imposes on $X$ at $L=11$ **[exact computation]**:

- every triple of $T_{11}$ is edge-free in $G[X]$. A stored triple never contains an edge: `add_triple` takes it from an active four-set, and `add_edge` drops every stored triple containing the new edge;
- every vertex of $X$ lies in at most 395 triples, below $T_3(11)=968$, so rule 3 is ineligible on $X$;
- every pair of $X$ lies in at most 21 triples, below $T_2(11)=22$, so rule 2 is ineligible on $X$;
- every pair of $X$ lies in at most 1,935 edge-free four-sets on $X$ that contain no triple of $T_{11}$, below $T_4(11)=1936$. So rule 4 is ineligible on four-sets inside $X$.

Rules 1 and 5 are already ineligible on $X$ without any triples: the degree in $G[X]$ is at most $4<11$, and every site of $X$ lies in at most 420,057 four-sets on $X$ (MOBTERM_LK3 §2), below $T_5(11)=1{,}362{,}944$. So the §3 obstruction of MOBTERM_LK3 cannot be extended to stored triples by counting against the rule-2/3 budgets. The pair budget $T_2-1=21$ is reached, and the vertex budget is far from being reached. Levels $L\le10$ stay open (§2).

What is still missing is stated in §3 [open]: no run is shown to *produce* $T_{11}$ (each stored triple needs a rule-5 Yes at a recorded site $v\in I$ completing it to an active four-set), and four-sets that meet the rest of the host are not counted.

## 1. The construction at L = 11 [exact computation]

$X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` ($n=2473$, $D=191$), and $G[X]$ has the 2,583 induced four-relation edges (sum $0$, sum $5$, length $1$, length $D$). The script asserts this edge set against `mobterm.relation`. Pairs outside `mobterm_lk3.heavy_pairs(…, T4)` lie in fewer than $T_4$ four-sets on $X$ in total, so they are never eligible on $X$. Of the 395 heavy pairs at $L=11$, 347 lie in at least $T_4=1936$ edge-free four-sets. Their excess $\#\text{edge-free}-(T_4-1)$ is at most 325 (at $\{18808,20527\}$, as in MOBTERM_LK3) and sums to 32,731. The edge-free four-sets through them form a pool of 657,345 four-sets. For each pair, the script checks that its own enumeration agrees with `mobterm_lk3.edge_free_pair_load`.

**Greedy.** The pairs are taken in decreasing excess. While a pair has positive excess, the script picks a live pool four-set through it that meets the most pairs with positive excess, and inside it the first 3-subset that keeps every vertex below $T_3-1$ and every pair below $T_2-1$ stored triples. That triple is stored, and the (at most three) pool four-sets containing it are killed. Loads only decrease, so no pair becomes newly eligible.

**Checker.** `check` recounts everything from the triple set alone, independently of the greedy's bookkeeping: triples are distinct 3-subsets of $X$ with no edge of $G[X]$; per-vertex and per-pair triple counts; and for every heavy pair, a fresh enumeration of its four-sets on $X$ that contain no edge and no triple of $T$. The asserted maxima are those listed above. The triple set is committed as `mobterm_lk4_triples_L11.txt` (sorted, one triple per line), and its SHA-256 is printed in the log.

## 2. L = 10

At $L=10$ ($T_2=20$, $T_3=800$, $T_4=1600$, $T_5=1{,}024{,}000>420{,}057$) a run with `LEVELS=(11,10)` (log lines below, not in the committed log) found that 5,490 pairs of $X$ lie in at least $T_4$ four-sets on $X$. Of these, 4,639 lie in at least $T_4$ edge-free four-sets, with largest excess 661 and total excess 729,150, in a pool of 5,942,627 four-sets. **[exact computation, measured]** The same greedy did not finish within 18 min of CPU, and the counting stage alone took more than 10 min, so the default run is $L=11$ only (`python3 -B mobterm_lk4.py 11 10` prints the $L=10$ counts and skips the greedy there). **[open]** Neither a triple set nor an obstruction is claimed for $L\le10$. At $L=11$ the binding constraint is the per-pair budget, which the greedy reaches at 21. At $L=10$ the pair budget is 19 and the largest excess is 661.

```
L=10: T2=20 T3=800 T4=1600; 5490 pairs in >= T4 four-sets on X, 4639 of them in >= T4 edge-free four-sets (largest excess 661, total excess 729150); pool 5942627 four-sets
```

## 3. What this does not show [open], and the sharp reduction

1. **Realizability.** In `reach_fastrefine.refine`, triples are stored only by a rule-5 Yes: a recorded site $v\in I$ with at least $T_5$ active four-sets stores $q\setminus\{v\}$ for each of them. So $t=\{x,y,z\}\in T_{11}$ needs a recorded $v\in\{x+y-z,\ x+z-y,\ y+z-x\}$, with $v\in I$ (Sidon target), $v\notin X$, $\{v\}\cup t$ still active at that query, and $v$'s load at least $T_5(11)$. Also no edge may later be added inside $t$, and $t$ must not be inside $I\cap U$ at the end. Whether a host at $L\le11$ realizes these $14{,}503$ completions (or another triple set with the properties of §1) is **[open]**. This is now the only gap between MOBTERM_LK3 §3 and an $L=11$ host with stored triples. **Settled in [MOBTERM_LK5](MOBTERM_LK5.md): no.** Triples are stored only at rule-5 queries, which need $\mathrm{el}_4=\emptyset$, and each of the 347 pairs above is in $\mathrm{el}_4$ until the first triple is stored, so the triples come too late **[paper proof + exact computation]**.
2. **Four-sets leaving $X$.** The checker counts only four-sets inside $X$. A host also has four-sets meeting $X$ and the outside, as well as the four-sets with the recorded sites that stored the triples. These must also be killed by edges outside $G[X]$, by triples or by deletions. That is not modelled here **[open]**.
3. MOBTERM_LK3's $L=12$ host (no stored triples) is unchanged. This note only shows that the triple route at $L=11$ is not excluded by the budgets.

No Lean changes.

## Reproduce

From this folder, with NumPy and SciPy installed (needed by `ep2`):

```sh
python3 -B mobterm_lk4.py > /tmp/mobterm_lk4.log
cmp /tmp/mobterm_lk4.log mobterm_lk4.log
sha256sum mobterm_lk4_triples_L11.txt
```

Two runs gave the same triple file (same SHA-256). Each took under 10 min to reach the $L=11$ lines, at about 1.9 GB peak RSS, with host load about 7. The greedy is deterministic (integer and frozenset hashes are not randomized, so set iteration repeats). The run refuses to run under `-O`, and it ends with `ALL CHECKS PASSED`.
