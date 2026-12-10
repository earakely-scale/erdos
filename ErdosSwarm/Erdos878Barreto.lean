import Mathlib
import FormalConjectures.ErdosProblems.«878»

/-!
# Erdős #878: `max_{n ≤ x} f(n) = max_{n ≤ x} F(n)` fails at `x = 210`

FC `Erdos878.erdos_878.parts.iii_all` (Barreto): it is not true that
`maxUpTo f x = maxUpTo F x` for every `x`. Here `f n = ∑_{p ∣ n} p ^ ⌊log_p n⌋` and `F n` is the
largest sum of a pairwise coprime set of integers in `[2, n]` whose prime factors all divide `n`.

* `F 210 ≥ 384`: the set `{128, 81, 175} = {2^7, 3^4, 5^2·7}` is pairwise coprime, lies in
  `[2, 210]`, and each element divides `210^7`, so its prime factors divide `210`.
* `f m ≤ 383` for every `m ≤ 210`. For `m ≠ 0` and `p` prime, `⌊log_p m⌋` is the greatest
  `k ≤ m` with `p ^ k ≤ m` (`Nat.findGreatest`), and `primeFactors m` is the set of `p ≤ m`
  with `p ∣ m` and `p` prime. Both are structural, so the kernel checks all 211 values by
  `decide +kernel`. The maximum, 383, is `f 210 = 128 + 81 + 125 + 49`.

Hence `maxUpTo f 210 ≤ 383 < 384 ≤ maxUpTo F 210`.
-/

namespace ErdosSwarm.Erdos878

open Finset _root_.Erdos878

/-- A structural form of `f`: the prime divisors are found by trial division and
`⌊log_p m⌋` by `Nat.findGreatest`. -/
def fComp (m : ℕ) : ℕ :=
  ∑ p ∈ (range (m + 1)).filter (fun p => p ∣ m ∧ p.Prime),
    p ^ Nat.findGreatest (fun k => p ^ k ≤ m) m

theorem log_eq_findGreatest {p m : ℕ} (hp : 1 < p) (hm : m ≠ 0) :
    Nat.log p m = Nat.findGreatest (fun k => p ^ k ≤ m) m := by
  apply le_antisymm
  · exact Nat.le_findGreatest (Nat.log_le_self p m) (Nat.pow_log_le_self p hm)
  · apply Nat.le_log_of_pow_le hp
    exact Nat.findGreatest_spec (P := fun k => p ^ k ≤ m) (Nat.zero_le m)
      (by simpa using Nat.one_le_iff_ne_zero.mpr hm)

theorem f_eq_fComp (m : ℕ) : f m = fComp m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [show fComp 0 = 0 by decide]
    simp [f]
  have hpf : m.primeFactors = (range (m + 1)).filter (fun p => p ∣ m ∧ p.Prime) := by
    ext p
    simp only [Nat.mem_primeFactors, mem_filter, mem_range]
    constructor
    · rintro ⟨hp, hpm, -⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm hpm), hpm, hp⟩
    · rintro ⟨-, hpm, hp⟩
      exact ⟨hp, hpm, hm.ne'⟩
  unfold f fComp
  rw [hpf]
  refine sum_congr rfl fun p hp => ?_
  rw [log_eq_findGreatest (mem_filter.mp hp).2.2.one_lt hm.ne']

theorem fComp_le : ∀ m < 211, fComp m ≤ 383 := by
  decide +kernel

theorem maxUpTo_f_210 : maxUpTo f 210 ≤ 383 := by
  unfold maxUpTo
  refine Finset.sup_le fun m hm => ?_
  rw [f_eq_fComp]
  exact fComp_le m (mem_range.mp hm)

/-- The witness set `{2^7, 3^4, 5^2·7}`. -/
def witness : Finset ℕ := {128, 81, 175}

theorem F_210 : 384 ≤ F 210 := by
  have hsum : ∑ a ∈ witness, a = 384 := by decide
  have hsub : witness ⊆ Icc 2 210 := by decide
  have hdvd : ∀ a ∈ witness, a ∣ 210 ^ 7 := by decide
  unfold F
  rw [← hsum]
  refine Finset.le_sup (f := fun A : Finset ℕ ↦ ∑ a ∈ A, a) ?_
  simp only [mem_filter, mem_powerset]
  refine ⟨hsub, hsub, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [witness, coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | decide
  · intro a ha p hp hpa
    exact hp.dvd_of_dvd_pow (dvd_trans hpa (hdvd a ha))

/-- **Barreto.** `max_{n ≤ x} f(n) = max_{n ≤ x} F(n)` fails at `x = 210`. -/
theorem erdos_878_parts_iii_all : ¬ ∀ x : ℕ, maxUpTo f x = maxUpTo F x := by
  intro h
  have h1 := maxUpTo_f_210
  have h2 : 384 ≤ maxUpTo F 210 :=
    le_trans F_210 (Finset.le_sup (f := F) (mem_range.mpr (by norm_num)))
  have := h 210
  omega

end ErdosSwarm.Erdos878
