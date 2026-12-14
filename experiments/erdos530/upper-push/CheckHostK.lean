import ErdosSwarm

/-! Check S1 (`HostK.lean`) of the Erdős #530 split of t-460c5d2fe7 through the root: the
exact-size host at retention `1/K`, stated here at the task's `K ≥ 2`. -/

open Filter ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal ErdosSwarm.Erdos530Marginal.HostK

noncomputable section

-- The deletion probability is `1 − 1/K`, so the retention is `1/K`.
example (K : ℕ) : (deltaK K : ℝ) = 1 - 1 / K := rfl
example (K : ℕ) (_hK : 2 ≤ K) : 1 - (deltaK K : ℝ) = 1 / K := one_sub_deltaK K

-- The host size is the floor of `exact_size_mass_of_lt_one`, and it equals `K * N`.
example (K N : ℕ) : hostK K N = ⌊(N : ℝ) / (1 - (deltaK K : ℝ))⌋₊ := rfl
example (K N : ℕ) (_hK : 2 ≤ K) : hostK K N = K * N := hostK_eq K N

-- At `K = 64` this is `Host.lean`'s row: the same deletion probability and host.
example : deltaK 64 = delta := Subtype.ext (by norm_num [deltaK, delta])
example (N : ℕ) : hostK 64 N = hostM N := by rw [hostK_eq, Main82.hostM_eq]

-- The exact-size mass at `M = K * N`.
example (K : ℕ) (hK : 2 ≤ K) (N : ℕ) :
    1 / (((K * N : ℕ) : ℝ) + 1) ≤
      (deletionLaw (host (K * N)) (deltaK K)).real
        {ω | (ErdosSwarm.Erdos530Marginal.survivors (K * N) ω).card = N} :=
  exact_size_massK (by omega) N

-- The host bounds.
example (K : ℕ) (hK : 2 ≤ K) (N : ℕ) : N ≤ K * N := le_hostK (by omega) N

example (K N : ℕ) (_hK : 2 ≤ K) (κ c : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (h : κ ^ 2 * K ≤ c ^ 2) :
    κ * Real.sqrt (K * N) ≤ c * Real.sqrt N :=
  kappa_sqrt_le K N hκ hc h

example (K : ℕ) (hK : 2 ≤ K) : ∀ B : ℝ, ∀ᶠ N : ℕ in atTop, B ≤ Real.sqrt (K * N) :=
  eventually_le_sqrt (by omega)

example (K : ℕ) (hK : 2 ≤ K) : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ^ 512 ≤ Real.sqrt ((K * N : ℕ) : ℝ) :=
  eventually_largeHost (by omega)

-- `kappa_sqrt_le` needs `0 ≤ c`: at `κ = 0`, `c = −1`, `K = 2` and `N = 1` its conclusion fails.
example : ¬ ((0 : ℝ) * Real.sqrt ((2 : ℕ) * (1 : ℕ)) ≤ -1 * Real.sqrt (1 : ℕ)) := by norm_num

/-- info: 'ErdosSwarm.Erdos530Marginal.HostK.exact_size_massK' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_size_massK

/-- info: 'ErdosSwarm.Erdos530Marginal.HostK.hostK_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hostK_eq

/-- info: 'ErdosSwarm.Erdos530Marginal.HostK.kappa_sqrt_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kappa_sqrt_le

/-- info: 'ErdosSwarm.Erdos530Marginal.HostK.eventually_le_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_le_sqrt

/-- info: 'ErdosSwarm.Erdos530Marginal.HostK.eventually_largeHost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_largeHost

end
