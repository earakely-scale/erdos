# Erdős #944 for every edge budget

For every $k ≥ 4$ and $r ≥ 1$, there is a graph of chromatic
number $k$ such that deleting any vertex lowers the chromatic number
and deleting any set of at most $r$ edges preserves it. The vertex
type may be in any prescribed universe. The exact Lean target is
`type_of% @_root_.Erdos944.erdos_944.{w}`.

Liam Kruer and Jensen Kohlmeyer are the authors of the four-color construction
and the Lean formalization. Their higher-color branches credit Ema Skottová
and Raphael Steiner. The proof body credits OpenAI Codex for assistance.
Conjectures.io credits JenW1N with the submission and reports a 3 min 36 s
verification on September 11, 2026, followed by certification on September 16.
[Authors' manuscript](https://hexagonmath.org/2611.00772v1) ·
[Skottová and Steiner](https://arxiv.org/abs/2508.08703) ·
[Published verification report](https://conjectures.io/results/e7afff2c-bb07-4fa8-92b6-67a530aaad70)

## Offline replay

In a fresh swarm checkout, run `scripts/check.sh` to link the prebuilt Lake
dependencies. Supply the local path to the published `Main.lean` below.
The download is 459,268 bytes, with SHA-256
`8bf7cd0e83463e5f304ad848921c5078d57e8f3411050e705c69a69822abecd5`.
[Download the proof body](https://conjectures.io/results/e7afff2c-bb07-4fa8-92b6-67a530aaad70/solution/download) ·
[Published source checksum](https://conjectures.io/results/e7afff2c-bb07-4fa8-92b6-67a530aaad70/solution)

```sh
python3 -B experiments/erdos944/all-r/replay.py /path/to/Main.lean
```

The driver verifies the published SHA-256 and inserts those exact bytes into
`Replay.lean.in`. The template imports the pinned `FormalConjectures.ErdosProblems.«944»`
and supplies the original `Bounty` namespace. A local macro gives the old
challenge name its type `True ↔ (type_of% @_root_.Erdos944.erdos_944)`, so the
published proof of `Bounty.target` runs as written. The separate
`Bounty.replayTarget` obtains the current statement directly from
`Erdos944Proof.erdos944_all`. The examples use the root-qualified graph type
and FC predicate to check $k=4,r=2$ in `Type 2` and $k=5,r=2$ in `Type`.

Lean compiles the template to a temporary `Replay.olean` with warnings treated
as errors. In a second process, `Audit.lean` imports the pinned FC module,
reads the compiled declarations, and calls `Environment.replay` to check the
module's safe, total declarations with fresh kernel options. It compares the
type of `Bounty.replayTarget` with the FC theorem's type after matching the
universe parameters. It then calls `collectAxioms` on the six named theorems in
the checked environment.
The driver requires both processes to exit successfully. The compiler's
`#print axioms` output is available for comparison.

## Local verification

The local input has the publisher's SHA-256 above and all 9,535 lines.
The web reader had preserved all 8,870 nonempty lines. Restoring 587 missing
blank lines using cx-north-wren's whitespace positions recovered the published
bytes. A reviewer starting with the download can pass it directly to the driver.

The local replay on repository base `7a8f7ec47155`, including the independent
kernel check, passed in **193.98 s**. The historical and current FC targets and
both graph examples elaborated. Both checks found exactly `propext`, `Classical.choice`, and
`Quot.sound` for each of `erdos944_four`, `erdos944_five`, `erdos944_ge_six`,
`erdos944_all`, `Bounty.target`, and `Bounty.replayTarget`.

On the same working tree, `scripts/check.sh` passed in **70.54 s**.
It completed 9,739 jobs, audited 12,969 theorems on the
permitted axioms, and found all 19,156 project constants free of `sorry`.
The separate replay command compiles the external proof.

The local toolchain is Lean 4.33.1, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and Formal Conjectures
`d0fda0934a9d758a213534fe0c14936c4386f777`. The historical challenge
used catalog revision `8432eac998110a563e03df65a28c117e97c8c142`.
[Pinned FC statement](https://github.com/google-deepmind/formal-conjectures/blob/d0fda0934a9d758a213534fe0c14936c4386f777/FormalConjectures/ErdosProblems/944.lean) ·
[Authors' pinned replay and audit](https://github.com/TheJustinSunPrize/awards/pull/5110)

## Negative checks

The review fixtures printed extra reports with `#eval` or replaced the
`#print axioms` command. We tested both output
layouts using a compiled fixture in which the graph theorems depend on a
named assumption. A test double returned the fixture object with recorded
compiler output. The independent kernel and axiom checks ran normally.

| Compiler output returned with the fixture | Driver outcome |
| --- | --- |
| Six reports from the published proof followed by six fixture reports | Exit 1, identifying `Bounty.fixtureAssumption` |
| Only the six reports from the published proof | Exit 1, identifying `Bounty.fixtureAssumption` |

The same fixture defined unrelated `Bounty.SimpleGraph` and
`Bounty.Erdos944.SimpleGraph.IsErdos944` names of incompatible types. Both
root-qualified graph examples still elaborated. A compiled fixture using the
catalogue's placeholder proof failed with `sorryAx`. A theorem of type
`(type_of% @_root_.Erdos944.erdos_944.{u}) → True` failed the FC type
comparison. Appending one LF to the published input failed the digest check
before compilation.

A reviewer with a compiled regression fixture can run the checker directly.

```sh
lake env lean -DwarningAsError=true --run experiments/erdos944/all-r/Audit.lean /path/to/Replay.olean
```

## Source and reuse

The repository contains the replay driver, FC adapter, and compiled-proof
checker. The proof input is available from the public download above. A
second public input is the authors'
wrapped `Solutions/Erdos944.lean` in `lkruer/conjectures` at
`d42416ace335b42e05c6f46d250c869bce4b5239`. The authors distinguish
the historical repository proof from the Conjectures.io submission and
document their different hashes. The bare body,
its current FC import and the bridge in this template are the mathematical
inputs to a future root-imported result.
[Pinned wrapped source](https://github.com/lkruer/conjectures/blob/d42416ace335b42e05c6f46d250c869bce4b5239/problems/erdos-944/lean/reproducible/Solutions/Erdos944.lean) ·
[Authors' source history](https://github.com/TheJustinSunPrize/awards/pull/5110)

Hexagon lists CC BY 4.0 for the manuscript deposit, whose source inventory
contains `erdos944.tex`. The Lean download carries
author credits. I found no grant to redistribute that proof body in the source
or the authors' repository listing. The separate prescribed-order project,
which is licensed Apache-2.0, also fetches the proof as an external input.
[Manuscript rights](https://hexagonmath.org/2611.00772v1) ·
[Manuscript source inventory](https://hexagonmath.org/src/2611.00772v1/files) ·
[Authors' repository](https://github.com/lkruer/conjectures) ·
[Prescribed-order project's reproduction instructions](https://github.com/peilinliu66-dev/jsp785-erdos944-cofinite-orders)
