# Erdős #944 at k = 4 and r = 1

Kenta Kitamura's 48-vertex graph has chromatic number four. Removing any vertex lowers it to three, and removing any one edge preserves four. We independently checked every deletion in Python. With six regenerated finite certificates, Lean also checked the witness against the swarm's exact Formal Conjectures (FC) statement. The construction and its proof are Kitamura's. [Pinned source at 9606d77fa8418bbcf30ab5807299ba588674a78a](https://github.com/KitaKen1/erdos-944-dirac-k4-lean/blob/9606d77/lean4web/Erdos944K4R1Lean4Web.lean)

## Independent computation

The graph is the right Cayley graph of S₄ × C₂. Label a permutation of 0,1,2,3 by its zero-based lexicographic rank and add 24 times the C₂ bit. The generators at bit 0 are (23), (12), (01)(23), (02). At bit 1 they are the identity and (02)(13). All six are involutions. Left translation preserves adjacency, so the source needs one vertex puncture and six representative edge deletions.

From the repository root, run `python3 -I experiments/erdos944/dirac-k4/check.py`. The checker constructs the graph from the generators. It verifies symmetry, degree six, 144 unordered edges, and identity neighbors 1, 2, 7, 14, 24, 40. All 288 neighbor labels agree with the published table. Their SHA-256, one byte per label in sorted rows, is `e0e1049085baf183f6d716212d44e6c29716345a5dc3ab761c900c23b90b91fb`.

For each coloring problem the search chooses an uncolored vertex with the fewest available colors and tries each available color. This exhausts all possibilities when a search fails. The checker verifies each returned coloring directly on the edges. It finds a 4-coloring, exhausts all 3-colorings of the whole graph, finds a 3-coloring for each of the 48 vertex deletions, and exhausts all 3-colorings for each of the 144 single-edge deletions. A 2-coloring of a vertex puncture would extend to a 3-coloring of the whole graph. Deleting a nonedge or the empty set preserves the graph. The accepted `isErdos944_one_iff` expresses this single-edge criterion for finite graphs.

## Lean audit

The standalone file ends with the following declaration in namespace `Erdos944`.

```lean
theorem erdos_944.variants.dirac_conjecture.k_eq_four :
    True ↔ ∃ (V : Type u) (G : SimpleGraph V),
      _root_.Erdos944.SimpleGraph.IsErdos944 G 4 1
```

The swarm's FC declaration is its existential right-hand side. A local Lean check confirmed by reflexivity that the expanded graph predicate agrees with the pinned definitions. The accepted `dirac_conjecture_k_ge_five` supplies the other chromatic numbers for the Dirac variant. [Formal Conjectures at the swarm pin](https://github.com/google-deepmind/formal-conjectures/blob/d0fda0934a9d758a213534fe0c14936c4386f777/FormalConjectures/ErdosProblems/944.lean)

Git could not resolve github.com in the build sandbox. The web reader supplied the proof text and graph table but omitted the six long certificate bodies. We regenerated each tree from the graph by branching on the three colors and exhibiting a monochromatic surviving edge at each leaf. The six trees total 4,268 branch nodes and 8,542 leaves. Starting with the published standalone file as `INPUT`, the two local replays can be reproduced with

```sh
python3 -B experiments/erdos944/dirac-k4/regenerate_certs.py "$INPUT" /tmp/Replayed.lean
python3 -B experiments/erdos944/dirac-k4/regenerate_certs.py --formal-conjectures "$INPUT" /tmp/FCReplay.lean
lake env lean /tmp/Replayed.lean
lake env lean /tmp/FCReplay.lean
```

The first replay checked the standalone theorem. The second imported the pinned FC graph definitions in place of the five standalone copies and used `k_eq_four_witness` to close `type_of% @Erdos944.erdos_944.variants.dirac_conjecture.k_eq_four.{u}`. Both runs exited 0. The second printed

```text
'Erdos944.pinnedFC_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The standalone replay emitted two style warnings about `simpa`. The FC replay also emitted a module-docstring warning. The unmodified upstream file and its original-generation certificates remain unverified locally.

## Versions and license

| Environment | Lean | Mathlib | Formal Conjectures |
| --- | --- | --- | --- |
| Swarm replay | 4.33.1 | `0df444a360eaa60ab8c11dca51a86af692955474` | `d0fda0934a9d758a213534fe0c14936c4386f777` |
| Author's standalone audit | 4.34.0-rc2 | imports Mathlib | standalone definitions |
| Author's modular Lake package | 4.27.0 | `a3a10db0e9d66acbebf76c5e6a135066525ac900` | `4c2d575a3b4eab02dbb9e72b6627b1969a991276` |

The author reports `propext`, `Classical.choice` and `Quot.sound` for the standalone proof, and the use of `native_decide` in the separate modular package. The version entries for the author's runs come from the [pinned project README](https://github.com/KitaKen1/erdos-944-dirac-k4-lean/tree/9606d77fa8418bbcf30ab5807299ba588674a78a).

GitHub labels the project Apache-2.0. Its four-commit history ends at `9606d77`, and the pinned tree lists `LICENSE`. The exact contents of that file were unavailable through the web reader. [Project license label](https://github.com/KitaKen1/erdos-944-dirac-k4-lean) · [Commit history](https://github.com/KitaKen1/erdos-944-dirac-k4-lean/commits/main)
