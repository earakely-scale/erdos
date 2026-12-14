import ErdosSwarm.Erdos530Marginal.Host
import ErdosSwarm.Erdos530Marginal.Row

/-!
# The exact-size host at retention `1/K` (Erdős #530)

[Host.lean](Host.lean) and `Main82.hostM_eq` / `Main82.host_bounds` fix the retention `q = 1/64`.
This module makes the host for any retention `1/K` (S1 of the split of t-460c5d2fe7):

* `deltaK K : unitInterval`, the deletion probability `1 − 1/K`, with
  `one_sub_deltaK : 1 − deltaK K = 1/K`;
* `hostK K N = ⌊N / (1 − deltaK K)⌋₊`, the host size of
  `Erdos530Gap9295.exact_size_mass_of_lt_one`, with `hostK_eq : hostK K N = K * N`;
* `exact_size_massK` (`0 < K`): with `M = K * N`, exactly `N` of the `M` host points survive with
  probability at least `1 / (M + 1)`, through `Erdos530Gap9295.exact_size_mass_of_lt_one`;
  `exact_size_massK_hostK` is the same with `M = hostK K N`;
* the host bounds: `le_hostK` (`0 < K`): `N ≤ K * N`; `kappa_sqrt_le`: `κ √(K N) ≤ c √N`
  whenever `0 ≤ κ`, `0 ≤ c` and `κ² K ≤ c²`, and `kappa_m_le`, the same with `m (K * N)`;
  `eventually_le_sqrt` (`0 < K`): `∀ B : ℝ, ∀ᶠ N in atTop, B ≤ √(K N)`, and
  `eventually_largeHost`, which takes `B = 2^512`.

The task states `K ≥ 2`. `one_sub_deltaK`, `hostK_eq` and `kappa_sqrt_le` hold for every `K`,
and the rest need only `0 < K`. `kappa_sqrt_le` needs `0 ≤ c` as well: at `κ = 0`, `c = −1`
and `N = 1` its conclusion `0 ≤ −1` fails. `Host.lean` and `Main82` are unchanged.
-/

namespace ErdosSwarm.Erdos530Marginal.HostK

open Filter ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open scoped Classical

noncomputable section

/-- The `K` that `deltaK` and `kappa_sqrt_le` read as a real: `1/K ≤ 1` (also at `K = 0`,
where `1/0 = 0`). -/
theorem one_div_cast_le_one (K : ℕ) : (1 : ℝ) / K ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · exact (div_le_one (by exact_mod_cast hK)).mpr (by exact_mod_cast hK)

/-- The deletion probability `1 − 1/K`, so the retention is `1/K`. -/
def deltaK (K : ℕ) : unitInterval :=
  ⟨1 - 1 / K, by
    constructor
    · linarith [one_div_cast_le_one K]
    · have : (0 : ℝ) ≤ 1 / K := by positivity
      linarith⟩

/-- The retention of `deltaK K` is `1/K`. -/
theorem one_sub_deltaK (K : ℕ) : 1 - (deltaK K : ℝ) = 1 / K := by
  simp [deltaK]

/-- `deltaK K < 1` once `0 < K`. -/
theorem deltaK_lt_one {K : ℕ} (hK : 0 < K) : (deltaK K : ℝ) < 1 := by
  have h := one_sub_deltaK K
  have : (0 : ℝ) < 1 / K := by positivity
  linarith

/-- The host `[1, ⌊N/(1/K)⌋] = [1, K N]`. -/
def hostK (K N : ℕ) : ℕ := ⌊(N : ℝ) / (1 - (deltaK K : ℝ))⌋₊

/-- `hostK K N = K * N` (for every `K`; at `K = 0` both sides are `0`). -/
theorem hostK_eq (K N : ℕ) : hostK K N = K * N := by
  unfold hostK
  rw [one_sub_deltaK, div_div_eq_mul_div, div_one, mul_comm]
  exact_mod_cast Nat.floor_natCast (K * N)

/-- The exact-size mass with `M = hostK K N`. -/
theorem exact_size_massK_hostK {K : ℕ} (hK : 0 < K) (N : ℕ) :
    let M := hostK K N
    1 / ((M : ℝ) + 1) ≤ (deletionLaw (host M) (deltaK K)).real {ω | (survivors M ω).card = N} :=
  Erdos530Gap9295.exact_size_mass_of_lt_one (deltaK K) (deltaK_lt_one hK) N

/-- H1 at retention `1/K`. On the host of `M = K N` points, each deleted independently with
probability `1 − 1/K`, exactly `N` points survive with probability at least `1/(M+1)`. -/
theorem exact_size_massK {K : ℕ} (hK : 0 < K) (N : ℕ) :
    1 / (((K * N : ℕ) : ℝ) + 1) ≤
      (deletionLaw (host (K * N)) (deltaK K)).real {ω | (survivors (K * N) ω).card = N} := by
  rw [← hostK_eq K N]
  exact exact_size_massK_hostK hK N

/-- H2 at retention `1/K`: the host has at least `N` points. -/
theorem le_hostK {K : ℕ} (hK : 0 < K) (N : ℕ) : N ≤ K * N :=
  Nat.le_mul_of_pos_left N hK

/-- H2 at retention `1/K`: `κ √(K N) ≤ c √N` whenever `0 ≤ κ`, `0 ≤ c` and `κ² K ≤ c²`. -/
theorem kappa_sqrt_le (K N : ℕ) {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (h : κ ^ 2 * K ≤ c ^ 2) :
    κ * Real.sqrt ((K : ℝ) * N) ≤ c * Real.sqrt N := by
  rw [Real.sqrt_mul (Nat.cast_nonneg K), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc κ * Real.sqrt K = Real.sqrt (κ ^ 2 * K) := by
        rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]
    _ ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt h
    _ = c := Real.sqrt_sq hc

/-- `kappa_sqrt_le` in the row notation `m M = √M`, at `M = K * N`. -/
theorem kappa_m_le (K N : ℕ) {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (h : κ ^ 2 * K ≤ c ^ 2) :
    κ * m (K * N) ≤ c * Real.sqrt N := by
  rw [m, Nat.cast_mul]
  exact kappa_sqrt_le K N hκ hc h

/-- H2 at retention `1/K`: `√(K N)` eventually exceeds any bound. -/
theorem eventually_le_sqrt {K : ℕ} (hK : 0 < K) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, B ≤ Real.sqrt ((K : ℝ) * N) := by
  filter_upwards [eventually_ge_atTop ⌈B ^ 2⌉₊] with N hN
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hB : B ^ 2 ≤ (K : ℝ) * N :=
    (Nat.ceil_le.mp hN).trans (le_mul_of_one_le_left (Nat.cast_nonneg N) hK1)
  calc B ≤ |B| := le_abs_self B
    _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt ((K : ℝ) * N) := Real.sqrt_le_sqrt hB

/-- `LargeHost (K * N)` (`2^512 ≤ m (K N)`) holds eventually in `N`. -/
theorem eventually_largeHost {K : ℕ} (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, LargeHost (K * N) := by
  filter_upwards [eventually_le_sqrt hK (2 ^ 512)] with N hN
  rw [LargeHost, m, Nat.cast_mul]
  exact hN

end

end ErdosSwarm.Erdos530Marginal.HostK
