# MOBTERM_LK32: τ_nhp(F) ≤ 66 for the L = 10 final graph, with a T outside LK24's T

Erdős #530, BOUND P9bs (t-632949ffca). This note answers [MOBTERM_LK30 §3](MOBTERM_LK30.md) item 2 [open]: no $T$ outside LK24's $T$ had been searched. $F$ is LK20's final graph on $U\cap X$: 2,403 sites, 3,077 edges, $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`. [Script](mobterm_lk32.py) · [Log](mobterm_lk32.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (a).**
$$9\ \le\ \tau_{\rm nhp}(F)\ \le\ 66\qquad(\text{LK30: }\le 67).$$

## 1. The exchange [exact computation + paper proof]

$T = T_{\rm LK30} - \{12505, 13078\} + \{11932\}$. This is a 2-for-1 exchange, so $|T| = 66$. Site 11932 is not in $T_{\rm LK24}$ (asserted), so $T\not\subseteq T_{\rm LK24}$, and $|T\cap T_{\rm LK24}| = 65$.

LK30 §2(b) gives obstructions for putting back 12505 and 13078 one at a time. They are a 12-vertex and an 11-vertex piece, with fractional HSTAB vertices whose supports share 11932, 12123, 12314, 12696, 13269 and 13651. Removing 11932 instead destroys both obstructions at once.

Every block of $F-T$ is certified (log), by the unchanged `mobterm_lk24.split` / `mobterm_lk24.certify` and LK30's exact HSTAB = STAB class (`mobterm_lk30.decompose`, unchanged):
- 362 blocks and 22 edge cutsets;
- pieces: 365 cliques, 11 bipartite, 3 almost bipartite, and 5 "h-perfect by exact check";
- the exact-class pieces have (vertices, edges, HSTAB vertices = stable sets) = (6,10,12), (6,12,10), (11,21,80), (12,21,155) and (15,34,354).

The certificate is the Lemma of LK24 §1, extended by LK30 §1 **[paper proof]**: clique-sums of h-perfect pieces are h-perfect. So $F-T$ is h-perfect, and $\tau_{\rm nhp}(F)\le 66$.

**Control [exact computation].** Without 11932, that is $F-(T-\{11932\})$ with 65 sites, a 13-vertex piece is uncertified. Its fractional HSTAB vertex is printed in the log and checked in `Fraction` arithmetic by `mobterm_lk30.check_fractional_vertex`: it is feasible, and its tight rows have rank $n$. So this exchange really needs the added site.

## 2. Search (not in the check path)

The search used no solver. It took every pair $S$ of LK30's five "small piece" sites {12505, 13078, 13642, 14024, 14606} (12687 also opens a 1,842-vertex piece, so it was skipped). It put $S$ back, took as candidates $w$ every vertex of the uncertified pieces, and tested $T-S+\{w\}$ on the radius-6 ball around $S\cup\{w\}$. That is only a filter: the result above is the full check.
- $S=\{12505,13078\}$: $w\in\{11932, 12123\}$ both work. 12123 was confirmed with the full decompose too (it also gives 66), but is not shipped.
- Pairs found with no single $w$ (filter): {12505,13642}, {12505,14024}, {12505,14606}, {13078,13642}, {13078,14024}, {13078,14606}.
- Starting from the 66-site $T$, the remaining pairs {13642,14024}, {13642,14606} and {14024,14606} were put back with every candidate $w$ from their uncertified pieces (15, 12+12 and 12+14 vertices; 13, 22 and 24 candidates). This used the radius-4 filter, and no single $w$ worked. So no second 2-for-1 exchange among the small-piece sites gives 65.
- Three-site combinations put back with one $w$ from the shared supports (full decompose, draft): {12505,13078,14606} with $w$ ∈ {11932, 13269, 12123, 13651}, and {13642,14024} with $w$ ∈ {12878, 13069, 13260}. All of these still leave an uncertified 12–14-vertex piece.

## 3. What is left [open]

- 65 or less would need a wider neighbourhood. One option is 3-for-2 exchanges, or candidates $w$ outside the obstruction pieces. Another is exchanges that touch LK24's 55 large-piece sites. §2 is a search filter only, not an exact local-optimality proof (outcome (b) for 65 is not claimed).
- The 55 large-piece sites of LK24 still need a large-piece certificate, for example no odd-$K_4$ subdivision (Gerards–Shepherd), as in LK30 §3 item 1.
- Update: [MOBTERM_LK36](MOBTERM_LK36.md) finds an odd $K_4$ in every large piece that a single put-back into this $F-T$ creates (62 sites), so that certificate is not available for them.

No Lean changes. Imported modules (`mobterm_lk30`, `mobterm_lk24`, `mobterm_lk16`, `mobterm_lk8`, `mobterm_lk9` and their helpers) are unchanged. No LP/MILP solver is used.

## Reproduce

From this folder, with NumPy and SciPy installed (needed by the imported F rebuild):

```sh
python3 -IB mobterm_lk32.py | cmp - mobterm_lk32.log
```

The run took 2:21 wall (measured) at 1.30 GB peak RSS (`/usr/bin/time -v`). Timing goes to stderr. The script refuses `-O` and ends with `ALL CHECKS PASSED`.
