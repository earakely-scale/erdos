# MOBTERM_TAU4 — τ_nhp of the full k=9 Möbius host is 8 (Erdős #530, BOUND P9u, t-6069727e8b)

Follow-up to [MOBTERM_TAU3.md](MOBTERM_TAU3.md) l.40 ([open]: is $\tau_{\rm nhp}=k-1$ for every odd $k$?). [Script](mobterm_tau4.py) · [Log](mobterm_tau4.log)

Labels: **[paper proof]**, **[exact computation]**, **[cited]**, **[open]**.

**Answer: option (b).** For $G[X]=$ `ep2.embed_mobius(9,9,9,5,5,30,5)` (the full $k=9$ square host, 1,667 vertices, 153 routed paths), $\tau_{\rm nhp}(G[X])=8=k-1$ **[exact computation + cited upper bound]**. So $\tau_{\rm nhp}=k-1$ on the full square host at $k=3,5,7,9$. The all-odd-$k$ question stays **[open]** (§4).

## 1. Upper bound $\le8$ [paper proof, cited]

MOBTERM_TAU2 §1: delete one interior vertex of each of $k-1$ of the $k$ closure paths. Its hypotheses are asserted by `mobterm_tau2.py`.

## 2. Lower bound $\ge8$ [exact computation]

This is MOBTERM_TAU3 §2's method, with its functions imported, not copied:
- **Witnesses.** These are odd-face $K_4$ subdivisions of $H=M(9,9)$, found by `mobterm_tau3.find_k4_targeted`. Each is closed under the 18 automorphisms of $H$ (`mobterm_tau3.automorphisms`, each asserted to preserve adjacency of $H$; the script also asserts $|{\rm Aut}|=2k$). Every image is re-certified in $G[X]$ by `ep3.check_atom_full`, a point of $H(G[U])$ with $w\cdot x=\alpha_w+1$, $\alpha_w$ exact. The symmetry is used only to generate witnesses. The final bound does not quotient by it, so no orbit argument is needed.
- **Domination [cited, asserted].** As in MOBTERM_TAU2 §2, an interior vertex of a routed path lies only in witnesses that contain both path ends. So a hitting set can be moved onto H-sites. The script asserts the inclusion of witness masks.

**The change.** At $k=9$ the exact MILP of MOBTERM_TAU3 (HiGHS) took 190–270 s per round and stalled at 7, measured in this task's drafts. So it is replaced by an exhaustive branch and bound, `find_hit(M, s)`. It returns a set of $\le s$ H-sites meeting every witness mask, or proves there is none:
- If some mask is still unhit, every hitting set contains one of its sites. The search branches on that mask's allowed sites $v_1<v_2<\dots$ (the unhit mask with the fewest allowed sites). Branch $i$ takes $v_i$ and forbids $v_1,\dots,v_{i-1}$. These branches partition the hitting sets by their least element in that mask, so nothing is lost.
- At depth 1, the remaining site must lie in every unhit mask (the AND of the masks).
- Masks are first reduced to the inclusion-minimal ones, which hit the same sets.
- `find_hit` is self-tested against brute force on 300 random set systems before the run (asserted). Every returned set is asserted to hit all masks.

**Run.** Each round, `find_hit` gives $\le7$ H-sites hitting all witnesses so far. The search then adds odd $K_4$s avoiding them, 6 per round with all their images. After 34 rounds there are **3,672 certified witnesses** (3,636 inclusion-minimal H-site masks, 20–52 sites each). On them `find_hit(·,7)` returns None after 6,524,845 nodes. So **no 7 H-sites meet every witness**, hence $\tau_{\rm nhp}\ge8$. No odd $K_4$ found failed certification, as expected: every routed path has length $\ge5$ (EP3 §1).

**Control.** `python3 -B mobterm_tau4.py --k 7 --target 6` reproduces MOBTERM_TAU3's $\tau_{\rm nhp}=6$ at $k=7$: 1,414 witnesses, `find_hit(·,5)` None after 21,086 nodes, 42 s.

## 3. Consequences

- **MOBTERM's universal factor.** MOBTERM_LK's $k=9$ terminal graph (l.97 [cited]) has this same core, `embed_mobius(9,9,9,5,5,30,5)` (`mobterm_lk.py` l.177). Its other components are single edges and one vertex, and it has $\nu_{\rm nhp}=1$. So it has $\tau_{\rm nhp}=8$, up from $\ge4$. Any universal $c$ with $\tau_{\rm nhp}\le c\,\nu_{\rm nhp}$ on terminal graphs must be **at least 8** (was 6) [exact computation + cited].
- **$\tau_{\rm nhp}=k-1=2\tau_{\rm family}$ at $k=3,5,7,9$**: the family undercounts by exactly 2 (EP3: $\tau_{\rm family}=(k-1)/2$).
- **Integral vs fractional at $k=9$.** P9q (FRACCOVER3) has $\tau^*_{\rm nhp}=4889/1620\approx3.02$, so the integrality gap at $k=9$ is $8/(4889/1620)\approx2.65$.

## 4. [open]

- **All odd $k$ [open].** A paper proof of $\tau_{\rm nhp}\ge k-1$ would need: every set $T$ of $k-2$ H-sites leaves an odd-face $K_4$ in $H-T$. The witnesses would then be certified on paper by EP3 §1 and the domination above. A first attempt fails. It used two free columns $c<d$ with two straight inner row crossings and two straight outer crossings through closure edges (interleaving gives the matching parity pattern, so all four faces are odd). This family misses an odd $K_4$ for 9 of 9 sets $T$ at $k=3$ and 550 of 2,300 at $k=5$, so crossings must bend. Not committed; it is in the drafts.
- **$k=11$ by this script.** Not run. The branch-and-bound grew from 21,086 nodes ($k=7$) to 6.5M nodes ($k=9$). At $k=11$, depth 9 over 121 sites, it would likely need orbit pruning under the 22 automorphisms. **Update (P9w):** done in [MOBTERM_TAU5.md](MOBTERM_TAU5.md): $\tau_{\rm nhp}=10$ at $k=11$ [exact computation], with a C branch and bound split by the 6 Aut-orbits of H-sites.

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B mobterm_tau4.py > mobterm_tau4.log      # 5:13 wall, 207 MB peak RSS (/usr/bin/time -v); deterministic (seed 1); timings on stderr
```
Two runs gave byte-identical logs (`cmp`). Use `-B`, not `-IB`, like the sibling scripts. Under Python 3.12, `-I` drops the script's directory from `sys.path`, so `import ep` fails. The script refuses to run without assertions. It imports `ep.py`, `ep2.py`, `ep3.py` and `mobterm_tau3.py`; no existing script or log is changed.
