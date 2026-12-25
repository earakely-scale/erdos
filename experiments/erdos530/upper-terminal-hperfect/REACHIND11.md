# REACHIND11: P-stray loads of the active pad layout when β ∈ |Λ| (Erdős #530, BOUND P5p, t-2618b2257d)

This takes up the [open] line of [REACHIND10.md](REACHIND10.md) §4: a bound below $\ell^3$ on $\sigma^{\rm P}_V$ for `reachind.active_layout` ($\beta=149$, $T_4^{\rm lay}=\ell^2$) on cores in scope where $\beta\in|\Lambda|$, so that Theorem 3 gives nothing. Lemma 7's $32N$ is too weak at small $\ell$. Notation is that of REACHIND9 §4 and REACHIND10 §1–§2. [Script](reachind11.py) · [Log](reachind11.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer: (a).** The vertex load is bounded by a label-only configuration count times the pad block size, not by $N$.
- **Theorem 4 [paper proof].** For a pad site $v$ of type $t_v$,
  $$\mathrm{load}(v)\le W(t_v)=\tfrac12\sum_{\tau}\min\bigl(|B_{c_3}|,|B_{c_4}|,2|B_{c_2}|\bigr)\le\tfrac12T_4^{\rm lay}\,C(t_v).$$
  Here the sum runs over the $C(t_v)$ admissible ordered configurations $\tau$ through $t_v$ (defined in §1). $B_c$ is the index block of label $c$'s pads, with $|B_c|=\mathrm{need}[c]\le T_4^{\rm lay}$. Hence $\sigma^{\rm P}_V\le W^*=\max_tW(t)\le\tfrac12\ell^2C^*$.
- **Theorem 4′ [paper proof].** The same holds with $\tau$ restricted to configurations whose "+" blocks and "−" blocks admit $j_1+j_2=j_3+j_4$, that is, whose index-sum intervals meet.
- **Corollary [paper proof].** Assume REACHIND9 Theorem 2's hypotheses and $\max(2,R-2)+48<\ell^2$ (Lemma 7). Then REACHIND2's lemma (active case) holds whenever $\lfloor(n-1)(R-2)/3\rfloor+W^*<\ell^3$. A sufficient condition is $C^*\le 2\ell-1-\lceil2\lfloor(n-1)(R-2)/3\rfloor/\ell^2\rceil$. At $\ell=26$ with the rows' core term ($\le140$) this means $C^*\le50$. **Class:** every in-scope core with this property, whatever β-representations its labels have.
- **[exact computation]** I took five in-scope cores with $\beta=149\in|\Lambda|$, covering all three residual cases of Lemma 8, with synthetic labels on the INDUCED_B and INDUCED5 cores. They pass `active_layout`'s assertions and (C3-act) $hi-lo<\beta$, with $T_4=676$. On each of them every exact vertex load is $\le W(\text{its type})$, with ratio $\le0.10$, and $\sigma^{\rm P}_P\le1$:

  | core (labels) | β-relation | $N$ | P-strays | $\sigma^{\rm P}_V$ | $W^*$ (Thm 4′) | $W^*$ (Thm 4) | $\ell^3$ |
  |---|---|---|---|---|---|---|---|
  | INDUCED_B sites; R112, R117, T37, T112 | 37+112 | 2688 | 73,969 | 168 | 5,392 | 10,724 | 17,576 |
  | INDUCED5 sites; T74, T75 | 74+75 | 1352 | 128,355 | 266 | 2,704 | 2,704 | 17,576 |
  | INDUCED5 sites; T51, T100 | 2·100−51 | 1349 | 12,064 | 115 | 1,346 | 2,692 | 17,576 |
  | INDUCED5 sites; T100, R50, R99 | 100+99−50 | 2025 | 15,786 | 86 | 1,350 | 4,050 | 17,576 |
  | INDUCED5 sites; R19, R56, R112 | 112+112−19−56 | 2023 | 0 | 0 | 0 | 1,346 | 17,576 |

  So (b) fails on these cores: no counterexample at $\ell=26$ comes within a factor of 60 of $\ell^3$.
- **[open]** The bound is about 10–32× above the exact loads. A sharper count would track the exact residue condition $r_1+r_2-r_3-r_4=\kappa$ inside the blocks, which the measured ≈0.2 N² relation density suggests. Also open: cores with $C^*>2\ell$. The active layout's own assertion $3\max|{\rm site}|<M/12$ already caps $N$ at about $4\ell^2$ at $\ell=26$: a 5-label layout fails it. So $C^*$ is computed per core, and no general a-priori bound below $2\ell$ is claimed.
  - Residue-aware count: [REACHIND14.md](REACHIND14.md) (P5s) proves $\mathrm{load}(v)=\tfrac14\sum_\tau R_\tau(j_v)$ exactly ($W'^*=\sigma^{\rm P}_V$ on all five cores) and halves Theorem 4 (four tuples per four-set, not two).

## 1. Configurations [paper proof]

Each pad site has a **type** $t=(c,k)$. For $k=0$ it is the centre site, which is P+ with residual 0. For $k=1$ it is the other site: P− with residual $s$ for a sum label $(R,s)$, P+ with residual $d$ for a length label $(T,d)$. This is REACHIND10 §1.

By Lemma 5 a P-stray is a four-set $y_1+y_2=y_3+y_4$ with sign pattern (2,2). Its "+" items lie in pads $j_1,j_2$, its "−" items in pads $j_3,j_4$. The indices satisfy Lemma 6, $e_{j_1}+e_{j_2}-e_{j_3}-e_{j_4}=\kappa=\pm1$, and $\rho=-\beta\kappa$, where $\rho$ is the left residual sum minus the right residual sum. The side of an item is "left" iff its site sign equals its item sign.

An **ordered configuration** through $t_v$ is one of the following.
- With $v$ a "+" item: a triple $(t_2\mid t_3,t_4)$ of types, so that the items are $(t_v,t_2\mid t_3,t_4)$ with signs $(+,+,-,-)$.
- With $v$ a "−" item: a triple $(t_1,t_2\mid t_4)$, so that the items are $(t_1,t_2\mid t_v,t_4)$.

It is **admissible** if two items fall on each side and $\rho\in\{\pm\beta\}$. Then $\kappa=-\rho/\beta$ is determined. $C(t_v)$ counts admissible ordered configurations. It depends only on the labels and $\beta$, and `bound_W` enumerates it.

**Proof of Theorem 4.** Fix $v$, in pad $j_v$, of type $t_v$.
- **Unique representation.** A four-set of distinct integers has at most one split into $y_1+y_2=y_3+y_4$. Given $a+b=c+d$, a second split $a+c=b+d$ forces $b=c$. So the sides, the item signs and $v$'s role are determined by the four-set.
- **Two ordered tuples per four-set.** Let $v$ be a "+" item. Placing $v$ first, the four-set yields exactly the two ordered tuples $(v,w_2\mid w_3,w_4)$ and $(v,w_2\mid w_4,w_3)$, which are distinct since $w_3\neq w_4$. Each tuple realises one admissible configuration $\tau$.
- **Tuples per configuration.** The number of tuples realising a given $\tau$ is at most $\min(|B_{c_3}|,|B_{c_4}|,2|B_{c_2}|)$:
  - by Lemma 7's argument, $j_1=j_v$, $\kappa$ and $j_3\in B_{c_3}$ determine $j_4$ and $j_2$;
  - symmetrically, $j_4\in B_{c_4}$ determines $j_3$;
  - $j_2\in B_{c_2}$ leaves at most 2 roots $j_3$ of a monic quadratic mod $p$.

  The site types then fix the sites.
- **"−" items** are handled the same way with $-\kappa$.

Summing over $\tau$ and halving gives load$(v)\le W(t_v)$. Finally $|B_c|=\max(0,T_4-\mathrm{single}[c])\le T_4$. $\square$

**Theorem 4′.** `active_layout` assigns the Erdős–Turán indices to labels in label order, as consecutive runs $B_c=[\mathrm{lo}_c,\mathrm{hi}_c]$. The script asserts this (`blocks_of`). Lemma 6 needs $j_1+j_2=j_3+j_4$, so a configuration can be realised only if $[\mathrm{lo}_{c_1}+\mathrm{lo}_{c_2},\mathrm{hi}_{c_1}+\mathrm{hi}_{c_2}]$ meets $[\mathrm{lo}_{c_3}+\mathrm{lo}_{c_4},\mathrm{hi}_{c_3}+\mathrm{hi}_{c_4}]$. Dropping configurations that fail this test keeps the proof of Theorem 4 valid. $\square$

This explains the last row. All its β-relations have the form 112+112 vs 19+56. They need two indices from the last block to sum to the same total as one index each from the first two blocks, and the block intervals make that impossible. So $\sigma^{\rm P}=0$ although $\beta\in|\Lambda|$.

**Proof of the Corollary.** By REACHIND9 Theorem 2, $V^*=\lfloor(n-1)(R-2)/3\rfloor+\sigma^{\rm P}_V$ and $P^*=\max(2,R-2)+\sigma^{\rm P}_P$. Apply Theorem 4 and Lemma 7 ($\sigma^{\rm P}_P\le48$). $\square$

## 2. Exact computation [exact computation]

`reachind11.py` does the following.
1. For each of the five cores it asserts the scope ($\beta>$ max label, $hi-lo<\beta$, `active_layout`'s own assertions) and $\beta\in|\Lambda|$ (`reachind10.lam`). It computes $W$ and $C$ under Theorems 4 and 4′. It runs REACHIND10's exact counter `count_fast`, unchanged, and asserts three things:
   - every vertex's exact load is $\le W(\text{type})$;
   - $\sigma^{\rm P}_P\le48$;
   - $\sigma^{\rm P}_V\le W^*(4')\le W^*(4)<\ell^3$.
2. It repeats item 1 at $T_4\in\{30,50\}$, where it also asserts `count_fast == count_brute`. That is REACHIND10's brute-force enumeration of all additive four-sets of pad sites with signed centre sum ±1. These cases run between 0 and 716 P-strays, and the per-type bound holds on every vertex.

The cores carry synthetic labels, which the task allows. The pads need no core relation. `single[c]` is computed from the real sites, so the INDUCED_B blocks are 668–676, not 676. The β-relations cover the (A,A|A,A), (A,S|A,S) and (S,S|S,S) cases of Lemma 8.

## 3. Scope

- **Proved:** Theorems 4 and 4′ and the Corollary, for any in-scope core of the active layout (any $N$, $p$, β, labels).
- **Measured:** the five cores in §2. On each, $\sigma^{\rm P}_V$ is between 0 and 266, with $W^*\le10{,}724<17{,}576$.
- **[open]:** a residue-aware count closing the 10–32× gap, and an a-priori bound on $C^*$. Out of scope: non-down-closed $Q$ (P5l), intermediate $T_4^{\rm lay}$, reachability (P8h).

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B reachind11.py | cmp - reachind11.log     # 4.5 min wall, peak RSS 0.41 GB, single core
```
Standard library, plus NumPy/SciPy at import via `induced_term`. It imports `reachind`, `reachind10`, `induced_term` (and through them `induced_b`, `induced5`, `reach_fastrefine`) unchanged. It is deterministic, prints timings on stderr only, and refuses to run without assertions.
