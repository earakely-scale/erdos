# Kernel replay of the five-profile exclusion

`ErdosSwarm.Erdos91.ThreeDistance.no_five_profiles` proves that five distinct
profiles cannot satisfy the vertex and edge equations at either permitted base.
It takes the three distinct, nonzero labels `1, x, y`. For base `x` it also
takes `x ≠ 4`. The proof uses the arithmetic checker in
[Erdos91EightCert.lean](../../../ErdosSwarm/Erdos91EightCert.lean).

| Squared base | Refutations | Arithmetic steps | Surviving four-sets | Surviving five-sets |
| --- | ---: | ---: | ---: | ---: |
| `1` | 269 | 5,204 | 8 | 0 |
| `x` | 308 | 11,771 | 3 | 0 |

The data modules contain the corresponding records of the accepted
[certificate](../eight-three-distances/certificate.json) in their original order.
Lean checks each record with `checkRef` and verifies that its polynomial trace
reaches the constant one. These calculations run in batches of eight.

For coverage, `survivors` builds increasing lists from right to left. When it
prepends index `i`, it tests the refutations that start with `i` and discards
the list if its suffix contains the remaining indices of any such refutation.
Induction shows that every increasing list avoiding all refutations occurs at
its length's level. Any set of at least five profiles contains five indices
whose sorted list would occur at level five. The two empty fifth levels
therefore cover all 80,730 five-element subsets of `Fin 27` at each base.
[Coverage proof](../../../ErdosSwarm/Erdos91Replay/Coverage.lean) ·
[Arithmetic replay and theorem](../../../ErdosSwarm/Erdos91NoFiveProfiles.lean)

## Reproduction

Run these commands from the repository root to regenerate both Lean tables,
compare their bytes, and check the proof.

```sh
replay_dir=$(mktemp -d)
python3 -B experiments/erdos91/eight-cert/gen_lean.py \
  experiments/erdos91/eight-three-distances/certificate.json "$replay_dir"
diff -u ErdosSwarm/Erdos91Replay/Erdos91EightData30.lean "$replay_dir/Erdos91EightData30.lean"
diff -u ErdosSwarm/Erdos91Replay/Erdos91EightData31.lean "$replay_dir/Erdos91EightData31.lean"
scripts/check.sh
lake env lean experiments/erdos91/CheckNoFiveProfiles.lean
```

The root-import check states the theorem with its full hypotheses, verifies the
record and step counts, checks the four-profile counts, and prints the axioms.
Running `lake env lean -Dprofiler=true ErdosSwarm/Erdos91NoFiveProfiles.lean`
rechecks the arithmetic and coverage even with a warm Lake build.

On base `b5e027e` with Lean 4.33.1, the arithmetic took 36.67 seconds for
`s = 1` and 108.79 seconds for `s = x`. The corresponding coverage checks
took 2.01 and 1.91 seconds. These are command times measured by wrapping the
four theorem declarations in `#time`. Lean's profiler reported 149 seconds
of kernel type checking and the process took 155.05 seconds including imports.
The two generated data modules had taken 31 and 51 seconds to build.
`#print axioms no_five_profiles` reported `propext`, `Classical.choice`,
and `Quot.sound`.
