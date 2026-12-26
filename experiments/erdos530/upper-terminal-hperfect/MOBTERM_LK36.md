# MOBTERM_LK36: every large piece left by a single put-back contains an odd K4

Erdős #530, BOUND P9bz (t-833850496e). This note answers the large-piece question of [MOBTERM_LK32 §3](MOBTERM_LK32.md), [MOBTERM_LK30 §3](MOBTERM_LK30.md) and [MOBTERM_LK24 §3](MOBTERM_LK24.md) for single put-backs. $F$ is LK20's final graph for $L=10$ (2,403 sites, 3,077 edges). $T$ is `mobterm_lk32.T` (66 sites, $F-T$ h-perfect). [Script](mobterm_lk36.py) · [Log](mobterm_lk36.log) · [Witnesses](mobterm_lk36_k4.json)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (b).** For 62 of the 66 sites $v\in T$, returning $v$ to $F-T$ creates an uncertified piece $P$ with more than 16 vertices (LK30's `EXACT_MAX`). Each of these pieces contains an explicit odd-$K_4$ subdivision that passes through $v$. So the theorem "no odd $K_4$ ⇒ t-perfect" (Gerards–Schrijver 1986) certifies none of them. The bound $9\le\tau_{\rm nhp}(F)\le 66$ is unchanged.

This does **not** show that any of the 62 pieces is non-h-perfect (see §3).

## 1. The pieces

For each $v$, the blocks of $F-(T-v)$ through $v$ are split along clique cutsets (edges and triangles) until none is left. **[exact computation]** Blocks that avoid $v$ are blocks of $F-T$, which LK32 certifies.

Only edges with both ends of degree ≥ 3 are tried as edge cutsets. This loses nothing. **[paper proof]** Let $P$ be 2-connected and $ab$ an edge with $\deg a=2$. Then $P-b$ is connected and $a$ has exactly one neighbour in it, so $P-b-a$ is connected and $\{a,b\}$ is not a cutset. The pieces stay 2-connected: each is $P[C\cup K]$ with $K$ a clique cutset, $C$ a component of $P-K$, and a separating vertex of $P[C\cup K]$ would separate $P$, because $K$ is a clique.

## 2. Result [exact computation]

- **62 large-piece sites.** 61 of the pieces have 1,814–1,943 vertices. The other is the 39-vertex, 64-edge piece of $v=-24513$. In each one the script checks that the six stored paths lie in $P$, are internally disjoint, join four distinct branch vertices in pairs, use $v$, and give four odd triangles. The log lists all 62. No large-piece site is left over.
- An odd $K_4$ is not bipartite, almost bipartite or series-parallel, so finding one also shows that $P$ is in none of LK24's classes. (Deleting any vertex of an odd $K_4$ leaves at least one odd triangle.)
- **The other four sites**, 11932, 13642, 14024 and 14606, leave no large uncertified piece. Each leaves an atom on at most 16 vertices with an exact fractional HSTAB vertex (`mobterm_lk30.check_fractional_vertex`). So $F-(T-v)$ is not h-perfect for these four.

**Consequence [paper proof from the above].** Both kinds of obstruction are inherited when more sites are returned. For every $T'\subsetneq T$, the graph $F-T'$ is therefore either not h-perfect or contains an odd $K_4$ through a site of $T\setminus T'$.

## 3. What an odd K4 does and does not say

$F-T$ is h-perfect (LK32), yet it already contains an odd $K_4$: the log gives one with 8 edges on the branch vertices 20918, 20154, 19390, 19199. It lies in one of the small pieces that LK30's exact HSTAB = STAB check certifies. So in this graph an odd $K_4$ does not imply non-h-perfection, and the 62 large pieces remain undecided.

## 4. How the witnesses were found (not in the check path)

- A random search (a random odd cycle, a hub, three disjoint spokes) found an odd $K_4$ in 52 of the 62 pieces, within about 20 s each.
- For the other ten sites (−21988, −19338, 13278, 13442, 13660, 14042, 14806, 15570, 19772, 22819), a SAT encoding of "odd $K_4$ subdivision" was solved with CaDiCaL. All ten were satisfiable.
- The paths were then shortened, keeping only witnesses that pass through $v$ (some shortened ones did not). They are not claimed to be shortest.

## 5. What is left [open]

- Whether any of the 62 large pieces is h-perfect. A certificate now has to allow odd $K_4$s, or a fractional HSTAB vertex must be found. The 39-vertex piece of −24513 is the smallest case.
  **Update:** [MOBTERM_LK41](MOBTERM_LK41.md) decides 61 of the 62 (60 not h-perfect; 20909 h-perfect, so $\tau_{\rm nhp}(F)\le65$); −24513 stays open.
  [MOBTERM_LK42](MOBTERM_LK42.md) then proves that the piece of −24513 is h-perfect and that $\tau_{\rm nhp}(F)\le64$.
- Exchanges (return some sites, remove others) that reach 65. This note covers only subsets of this $T$.

No Lean changes. Imported modules are unchanged. No LP, MILP or SAT solver is used in the check.

## Reproduce

From this folder, with NumPy and SciPy installed (needed by the imported F rebuild):

```sh
python3 -IB mobterm_lk36.py | cmp - mobterm_lk36.log
```

The run took 6:11 wall on a loaded 4-core machine (measured), 1.30 GB peak RSS for the largest process (`/usr/bin/time -v`). Timing goes to stderr. The script uses 4 worker processes, refuses `-O` and ends with `ALL CHECKS PASSED`.
