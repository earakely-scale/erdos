# MOBTERM_LK40: no 18-site split-certified set within one swap of LK33's transversal

Erdős #530, BOUND P9cd (t-7358de04ec). Follow-up to [MOBTERM_LK33](MOBTERM_LK33.md). $H$ is LK7's $L=11$ host (2,473 sites, 2,770 edges). $T'$ is the 22-site odd cycle transversal of LK33 §1. [Script](mobterm_lk40.py) · [Data](mobterm_lk40.json) · [Log](mobterm_lk40.log)

Labels: **[paper proof]**, **[exact computation]**, **[evidence]**, **[open]**.

A graph is *split-certified* if splitting at empty, one-vertex or edge cutsets reduces it to pieces that are bipartite after deleting at most one vertex (the *apex*). Such graphs are h-perfect ([LK33 §2](MOBTERM_LK33.md), [LK24 §1](MOBTERM_LK24.md)). A set $T$ is split-certified if $H-T$ is.

**Outcome (b).** Let $T''$ be an odd cycle transversal with $|T''|\le22$ and $|T''\setminus T'|\le1$, and let $R\subseteq T''$. If $|T''\setminus R|\le18$, then $T''\setminus R$ is not split-certified. **[paper proof + exact computation]**

The script proves more: *no* set $T$ with $|T|\le18$ and $|T\setminus T'|\le1$ is split-certified, whether or not it comes from a transversal. So LK33's 19 cannot be improved by this rule without at least two sites outside $T'$.

This says nothing about h-perfection of $H-T$ by other means. $\tau_{\rm nhp}(H)\le19$ is unchanged, and whether 19 is optimal stays **[open]**.

## 1. Closure and the decision procedure [paper proof]

`ErdosSwarm.Erdos530SplitCertified` Lean-checks soundness for finite graphs and Lemma 1, allowing arbitrary clique cutsets. Lemma 2 and the computations remain outside the Lean proof.

**Lemma 1.** *Induced subgraphs of split-certified graphs are split-certified.*

*Proof.* Induct on the number of splits used for $G$, for all vertex subsets $Z$ at once. If $G$ needs no split, it is bipartite or has an apex, and so does $G[Z]$. Otherwise the first split is at a cutset $K$ (empty, a vertex or an edge), and every piece $G[C\cup K]$ is certified with fewer splits. Put $K'=K\cap Z$, which is again empty, a vertex or an edge. Every component $D$ of $G[Z]-K'$ is connected and avoids $K$, so it lies in one component $C$ of $G-K$. So $G[D\cup K']$ is an induced subgraph of the piece $G[C\cup K]$, and it is split-certified by induction. If there are at least two components $D$, then $K'$ is a cutset of $G[Z]$ and splitting there gives exactly these graphs. If there is at most one, $G[Z]$ is itself such a graph, or is just $K'$. $\square$

**Lemma 2.** *The following decides the property completely: split into blocks, split every block at edge cutsets until none is left, and answer yes exactly when every final piece has an apex or is bipartite. A piece that already has an apex need not be split.*

*Proof.* A yes answer is a certificate. Suppose the answer is no, and let $P$ be a final piece with no apex. $P$ is 2-connected with no edge cutset. So $P$ has no empty, one-vertex or edge cutset at all, and no split applies to it. It is not bipartite after deleting at most one vertex, so it is not split-certified. $P$ is an induced subgraph of the input, so by Lemma 1 the input is not split-certified. $\square$

The pieces of a 2-connected graph at an edge cutset stay 2-connected, and an edge cutset of a 2-connected graph has both ends of degree at least 3 ([LK36 §1](MOBTERM_LK36.md)). The script uses both facts.

**[exact computation]** The routine agrees with a brute force that tries every cutset and every 2-colouring on 1,500 random graphs with 5 to 8 vertices. Of these, 369 have an apex or are bipartite, 103 are certified only after a split, and 1,028 are not certified.

## 2. The enumeration [exact computation]

`mobterm_lk40.json` holds 328 vertex sets $W$ (4 to 880 sites). For each one the script decides from scratch that $H[W]$ is not split-certified. By Lemma 1, every split-certified $T$ meets every $W$. The script then checks:

1. For each of the 7,315 four-element $A\subset T'$, some $W$ has $W\cap T'\subseteq A$. So $T'\setminus A$ misses $W$.
2. For each of the 26,334 five-element $A\subset T'$, the sets $W$ with $W\cap T'\subseteq A$ have no common site outside $T'$. So for each of the 2,451 sites $x\notin T'$, the set $(T'\setminus A)\cup\{x\}$ misses some $W$. This rejects 64,544,634 sets.

*Why this is enough [paper proof].* Let $|T|\le18$ and $|T\setminus T'|\le1$. If $T\subseteq T'$, then $T\subseteq T'\setminus A$ for some $A$ with $|A|=4$. Otherwise $T=(T'\setminus B)\cup\{x\}$ with $|B|\ge5$, so $T\subseteq(T'\setminus A)\cup\{x\}$ for some $A\subseteq B$ with $|A|=5$. In both cases $T$ misses a set $W$, so $H-T\supseteq H[W]$ is not split-certified. Sets $T''\setminus R$ are of this form. $\square$

**Counts for the class in the task.** There are 57 transversals $T''$ with $|T''|\le22$ and $|T''\setminus T'|\le1$: $T'$ itself and 56 single swaps, all of size 22. The script finds them by computing, for each $D\subseteq T'$, every site $x$ that hits all odd cycles of $H-(T'\setminus D)$. They have $57\binom{22}{4}=416{,}955$ subsets $R$ with $|T''\setminus R|=18$. Larger $R$ are covered by Lemma 1.

Every rejection rests on a complete decision for an induced subgraph, not on a filter. As a control, the routine accepts LK33's own 19-site set.

## 3. How the sets W were found [evidence; not in the check path]

A C++ search went through the five-element sets $A$. For each one it chose an $x$ in all known $W$ that apply, tested $(T'\setminus A)\cup\{x\}$, and shrank each failure to a vertex set from which no single vertex could be dropped. This took 563 tests and 70 s. All 563 tests failed. The 328 sets stored here are a subfamily that still covers every case.

## 4. What remains [open]

- A split-certified $T$ with $|T|\le18$ and at least two sites outside $T'$.
- An 18-site $T$ certified by another h-perfection rule.

No Lean changes. Imported modules are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed for the unchanged imports:

```sh
python3 -IB mobterm_lk40.py | cmp - mobterm_lk40.log
```

Measured: 1:52 wall on a loaded 4-core machine, most of it rebuilding $H$; peak RSS 95,124 KiB for the main process. Timing goes to stderr. No LP, MILP or SAT solver is called. The script uses 4 worker processes, refuses `-O` and ends with `ALL CHECKS PASSED`.
