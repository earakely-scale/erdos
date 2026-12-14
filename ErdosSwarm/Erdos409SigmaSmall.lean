import FormalConjectures.ErdosProblems.«409»

/-!
# Erdős Problem 409, σ variant, for `n ≤ 500`

Formal Conjectures asks (`erdos_409.variants.sigma_termination`, research open) whether the
iteration `n ↦ σ(n) - 1` reaches a prime from every `n > 1`. This file proves it for
`1 < n ≤ 500`, in both FC wordings:
* `sigma_termination_le_500`: `erdos_409.variants.sigma_termination` with `n ≤ 500` added;
* `sigma_prime_termination_le_500`: `erdos_409.variants.sigma_prime_termination` with `n ≤ 500`
  added.

Method:
* `sigma_eq`: `σ 1 n = sigAux n n`, where `sigAux n k` adds the divisors `d ≤ k` of `n`
  (trial division, `sigAux_eq`).
* `isP_iff`: trial-division primality test.
* `reaches f v`: a prime appears among the first `f` terms of `v, σ v - 1, …`
  (`exists_of_reaches`).
* `all_reach`: `reaches 14 n` for `2 ≤ n ≤ 500`, by `decide +kernel`. The longest orbit is
  that of `468`, which needs 13 steps.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos409SigmaSmall

open scoped ArithmeticFunction.sigma

/-- `sigAux n k = ∑_{d ≤ k, d ∣ n} d`, by trial division. -/
def sigAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sigAux n k + if n % (k + 1) = 0 then k + 1 else 0

theorem sigAux_eq (n k : ℕ) :
    sigAux n k = ∑ d ∈ Finset.range (k + 1), if d ∣ n then d else 0 := by
  induction k with
  | zero => simp [sigAux]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, sigAux]
    simp only [Nat.dvd_iff_mod_eq_zero]

theorem sigma_eq (n : ℕ) : σ 1 n = sigAux n n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sigAux]
  rw [sigAux_eq, ArithmeticFunction.sigma_one_apply, ← Nat.filter_dvd_eq_divisors hn.ne',
    Finset.sum_filter]

/-- Trial division. -/
def isP (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n - 2)).all fun d => n % d != 0

theorem isP_iff {n : ℕ} : isP n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmn hdvd => h m (by omega) (Nat.mod_eq_zero_of_dvd hdvd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmod => h m hm.1 (by omega) (Nat.dvd_of_mod_eq_zero hmod)⟩

/-- `reaches f v`: a prime appears among the first `f` terms of `v, σ v - 1, …`. -/
def reaches : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, v => isP v || reaches f (sigAux v v - 1)

theorem exists_of_reaches : ∀ f v, reaches f v = true → ∃ i, ((σ 1 · - 1)^[i] v).Prime
  | 0, _, h => by simp [reaches] at h
  | f + 1, v, h => by
    simp only [reaches, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, isP_iff.1 h⟩
    · obtain ⟨i, hi⟩ := exists_of_reaches f _ h
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, sigma_eq]
      exact hi

/-- Every `2 ≤ n ≤ 500` reaches a prime within 14 terms. -/
theorem all_reach : (List.range' 2 499).all (reaches 14) = true := by decide +kernel

/-- FC `erdos_409.variants.sigma_termination` with the extra hypothesis `n ≤ 500`. -/
theorem sigma_termination_le_500 (n : ℕ) (hn : n > 1) (h500 : n ≤ 500) :
    ∃ i, (σ 1 · - 1)^[i] n |>.Prime := by
  have h := List.all_eq_true.1 all_reach n (List.mem_range'_1.2 ⟨hn, by omega⟩)
  exact exists_of_reaches 14 n h

/-- FC `erdos_409.variants.sigma_prime_termination` with the extra hypothesis `n ≤ 500`. -/
theorem sigma_prime_termination_le_500 :
    ∀ n > 1, n ≤ 500 → ∃ i, (σ 1 · - 1)^[i] n |>.Prime :=
  fun n hn h500 => sigma_termination_le_500 n hn h500

end ErdosSwarm.Erdos409SigmaSmall
