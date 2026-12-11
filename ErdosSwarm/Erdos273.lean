import FormalConjectures.ErdosProblems.«273»

/-!
# Erdős Problem 273, `variants.three`: a covering system with moduli `p − 1`, `p ≥ 3` prime

FC states the variant over `ℕ`: a strict covering system of `ℕ` (distinct ideals
`span {mᵢ}`, cosets `{rᵢ} + span {mᵢ} = {rᵢ + mᵢ k | k : ℕ}`) all of whose moduli are
`p − 1` for primes `p ≥ 3`.

Witness (found by a computer search over the divisors of `360`, checked here by `decide`):

| `m` | 2 | 4 | 6 | 10 | 12 | 18 | 30 | 36 | 40 | 60 | 72 | 180 |
|-----|---|---|---|----|----|----|----|----|----|----|----|-----|
| `r` | 0 | 1 | 3 | 7  | 11 | 1  | 1  | 7  | 23 | 19 | 67 | 175 |
| `p` | 3 | 5 | 7 | 11 | 13 | 19 | 31 | 37 | 41 | 61 | 73 | 181 |

Every `mᵢ` divides `360` and every `rᵢ < mᵢ`. Each `t < 360` satisfies `t % mᵢ = rᵢ` for
the index `i = idx t` (`idx_spec`, one `decide`). For any `n`, `n % mᵢ = (n % 360) % mᵢ`, so
`n % mᵢ = rᵢ` for `i = idx (n % 360)`, and then `n = rᵢ + mᵢ · (n / mᵢ)`.

* `cover_mod`: every `n : ℕ` satisfies `n % m i = r i` for some `i`.
* `mem_coset_iff`: `n ∈ {r} + span {m}` in `ℕ` iff `r ≤ n` and `m ∣ n − r`.
* `span_injective`: `m ↦ Ideal.span {m}` is injective on `ℕ`.
* `covering`: the strict covering system.
* `three`: the FC statement, taken by `type_of%`.
-/

namespace ErdosSwarm.Erdos273

open Pointwise

/-- The twelve moduli, all divisors of `360`. -/
def m : Fin 12 → ℕ := ![2, 4, 6, 10, 12, 18, 30, 36, 40, 60, 72, 180]

/-- The residues, with `r i < m i`. -/
def r : Fin 12 → ℕ := ![0, 1, 3, 7, 11, 1, 1, 7, 23, 19, 67, 175]

/-- The primes `p` with `m i = p − 1`. -/
def p : Fin 12 → ℕ := ![3, 5, 7, 11, 13, 19, 31, 37, 41, 61, 73, 181]

/-- The first class containing `t` (`0` if none does; `idx_spec` shows one does for `t < 360`). -/
def idx (t : ℕ) : Fin 12 :=
  ((List.finRange 12).find? (fun i => t % m i = r i)).getD 0

theorem m_dvd (i : Fin 12) : m i ∣ 360 := by
  fin_cases i <;> decide

theorem r_lt (i : Fin 12) : r i < m i := by
  fin_cases i <;> decide

theorem m_injective : Function.Injective m := by
  decide

theorem m_eq (i : Fin 12) : m i = p i - 1 := by
  fin_cases i <;> rfl

theorem p_prime (i : Fin 12) : (p i).Prime := by
  fin_cases i <;> norm_num [p]

theorem three_le_p (i : Fin 12) : 3 ≤ p i := by
  fin_cases i <;> decide

/-- The table check: every residue class mod `360` is covered by its `idx`. -/
theorem idx_spec : ∀ t < 360, t % m (idx t) = r (idx t) := by
  decide +kernel

/-- Every natural number lies in one of the twelve classes. -/
theorem cover_mod (n : ℕ) : ∃ i, n % m i = r i := by
  refine ⟨idx (n % 360), ?_⟩
  have h := idx_spec (n % 360) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.mod_mod_of_dvd n (m_dvd _)] at h

/-- Membership in a coset `{r} + span {m}` of `ℕ`. -/
theorem mem_coset_iff (r m n : ℕ) :
    n ∈ ({r} : Set ℕ) + (Ideal.span {m} : Set ℕ) ↔ ∃ k, n = r + m * k := by
  rw [Set.singleton_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨m * k, Ideal.mem_span_singleton.mpr (dvd_mul_right m k), rfl⟩

/-- `m ↦ Ideal.span {m}` is injective on `ℕ`. -/
theorem span_injective : Function.Injective (fun a : ℕ => Ideal.span ({a} : Set ℕ)) := by
  intro a b h
  replace h : Ideal.span ({a} : Set ℕ) = Ideal.span {b} := h
  have ha : a ∈ Ideal.span ({b} : Set ℕ) := h ▸ Ideal.mem_span_singleton_self a
  have hb : b ∈ Ideal.span ({a} : Set ℕ) := h ▸ Ideal.mem_span_singleton_self b
  exact Nat.dvd_antisymm (Ideal.mem_span_singleton.mp hb) (Ideal.mem_span_singleton.mp ha)

/-- The strict covering system of `ℕ` with moduli `m i` and residues `r i`. -/
def covering : StrictCoveringSystem ℕ where
  ι := Fin 12
  residue := r
  moduli i := Ideal.span {m i}
  unionCovers := by
    refine Set.eq_univ_of_forall fun n => Set.mem_iUnion.mpr ?_
    obtain ⟨i, hi⟩ := cover_mod n
    refine ⟨i, (mem_coset_iff _ _ _).mpr ⟨n / m i, ?_⟩⟩
    rw [← hi]
    exact (Nat.mod_add_div n (m i)).symm
  ne_bot i := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    have := r_lt i
    omega
  ne_top i := by
    intro h
    have h1 : (1 : ℕ) ∈ Ideal.span ({m i} : Set ℕ) := h ▸ Submodule.mem_top
    have := Nat.le_of_dvd one_pos (Ideal.mem_span_singleton.mp h1)
    have h2 : 2 ≤ m i := by fin_cases i <;> decide
    omega
  injective_moduli := span_injective.comp m_injective

/-- **Erdős #273, `variants.three`**: there is a strict covering system of `ℕ` all of whose
moduli are `p − 1` for primes `p ≥ 3`. -/
theorem three : type_of% @_root_.Erdos273.erdos_273.variants.three :=
  ⟨covering, fun (i : Fin 12) => ⟨p i, p_prime i, three_le_p i,
    congrArg (fun a : ℕ => Ideal.span ({a} : Set ℕ)) (m_eq i)⟩⟩

end ErdosSwarm.Erdos273
