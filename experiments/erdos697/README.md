# Erdős #697: the density `δ(m, α)` exists (FC `Erdos697.density_exists`)

`ErdosSwarm/Erdos697Density.lean` proves FC's `Erdos697.density_exists`: for every `m` and `α`,
the set of `n` divisible by some `d ≡ 1 (mod m)` with `1 < d < exp (m ^ α)` has a natural
density. [Lean-checked]: the theorem. Nothing here depends on computation outside Lean.

Every admissible `d` is at most `N = ⌈exp (m ^ α)⌉₊`, so `d ∣ N !` (`dvd_factorial_of_mem`), and
the set is periodic modulo `N !`. The accepted `ErdosSwarm.Erdos929.hasDensity_of_periodic`
gives the density `count / N !`.

Not done: `erdos_697.variants.delta_lt`, `parts.i` and `parts.ii`. FC defines
`δ m α := (density_exists m α).choose` with FC's own `density_exists` still `sorry`, so any
statement mentioning `δ` pulls `sorryAx` into its axioms through its type, whatever the proof.

    lake env lean -DwarningAsError=true experiments/erdos697/Check697.lean   # empty output
