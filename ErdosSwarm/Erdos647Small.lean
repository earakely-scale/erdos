import FormalConjectures.ErdosProblems.«647»

/-!
# Erdős Problem 647 for small `n`

Formal Conjectures asks (`erdos_647`, research open) whether some `n > 24` has
`max_{m < n} (m + τ(m)) ≤ n + 2`. This file proves that no `24 < n ≤ 100000` does
(`erdos_647_le_100000`).

Method:
* `dl ps m` is a lower bound for `τ(m) = σ 0 m` (`dl_le`): for each prime `p` in `ps` it strips
  `p ^ v` off `m` (checking `p ^ v ∣ m` and `p ∤ m / p ^ v`) and multiplies by `v + 1`; a
  leftover cofactor `> 1` contributes a factor `2`. Each step uses multiplicativity of `σ 0`.
* `scan lo f n cur` runs over `n, n + 1, …` (`f` values), keeping `cur`, a running maximum of
  `m + dl P m` over the `m < n` seen so far, and asks `n + 3 ≤ cur` once `n ≥ lo`
  (`exists_of_scan`). The chunks start `250` below `lo` with `cur = 0`; the maximising `m` is
  never more than `105` below `n` for `n ≤ 100000`.
* `chunk_k` runs `scan` by `decide +kernel`, with `P` the primes up to `23`.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos647Small

open ArithmeticFunction ArithmeticFunction.sigma

/-- The exponent of `p` in `m`, counted with fuel `f` (the result is checked where it is used). -/
def vp (p f m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih m => Bool.rec 0 (ih (m / p) + 1) (Nat.beq (m % p) 0)) f m

/-- A lower bound for `σ 0 m` from the primes in `ps` (`dl_le`). -/
def dl (ps : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun m => Bool.rec 1 2 (Nat.blt 1 m))
    (fun p _ ih m =>
      Bool.rec 0 ((vp p 20 m + 1) * ih (m / p ^ vp p 20 m))
        (Nat.beq (m % p ^ vp p 20 m) 0 && !Nat.beq (m / p ^ vp p 20 m % p) 0)) ps

theorem two_le_sigma_zero {m : ℕ} (hm : 1 < m) : 2 ≤ σ 0 m := by
  rw [sigma_zero_apply]
  have h : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.2 (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have := Finset.card_le_card h
  rwa [Finset.card_pair (by omega)] at this

theorem one_le_sigma_zero {m : ℕ} (hm : 0 < m) : 1 ≤ σ 0 m := by
  rw [sigma_zero_apply]
  exact Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (by omega)⟩

theorem dl_le : ∀ ps : List ℕ, (∀ p ∈ ps, p.Prime) → ∀ m, 0 < m → dl ps m ≤ σ 0 m
  | [], _, m, hm => by
    change Bool.rec 1 2 (Nat.blt 1 m) ≤ σ 0 m
    cases h : Nat.blt 1 m
    · exact one_le_sigma_zero hm
    · exact two_le_sigma_zero (by rw [Nat.blt_eq] at h; exact h)
  | p :: ps, hps, m, hm => by
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have ih := dl_le ps (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    change Bool.rec 0 ((vp p 20 m + 1) * dl ps (m / p ^ vp p 20 m))
        (Nat.beq (m % p ^ vp p 20 m) 0 && !Nat.beq (m / p ^ vp p 20 m % p) 0) ≤ σ 0 m
    generalize vp p 20 m = v
    cases h : (Nat.beq (m % p ^ v) 0 && !Nat.beq (m / p ^ v % p) 0)
    · exact Nat.zero_le _
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have h1' : m % p ^ v = 0 := Nat.eq_of_beq_eq_true h1
      have h2' : m / p ^ v % p ≠ 0 := Nat.ne_of_beq_eq_false (by simpa using h2)
      have hq : p ^ v ∣ m := Nat.dvd_of_mod_eq_zero h1'
      have hm' : 0 < m / p ^ v := Nat.div_pos (Nat.le_of_dvd hm hq) (pow_pos hp.pos v)
      have hcop : Nat.Coprime (p ^ v) (m / p ^ v) :=
        Nat.Coprime.pow_left v
          ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => h2' (Nat.mod_eq_zero_of_dvd hd))
      have hmul : m = p ^ v * (m / p ^ v) := (Nat.mul_div_cancel' hq).symm
      show (v + 1) * dl ps (m / p ^ v) ≤ σ 0 m
      calc (v + 1) * dl ps (m / p ^ v) ≤ (v + 1) * σ 0 (m / p ^ v) :=
            Nat.mul_le_mul_left _ (ih _ hm')
        _ = σ 0 m := by
          conv_rhs => rw [hmul]
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_zero_apply_prime_pow hp]

/-- The primes up to `23`. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

theorem P_prime : ∀ p ∈ P, p.Prime := by
  intro p hp
  simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- `scan lo f n cur`: for `f` values `n, n + 1, …`, update the running maximum `cur` with
`(n - 1) + dl P (n - 1)` and ask `n + 3 ≤ cur` once `n ≥ lo`. -/
def scan (lo f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih n cur =>
      (Nat.blt n lo || Nat.ble (n + 3) (max cur (n - 1 + dl P (n - 1)))) &&
        ih (n + 1) (max cur (n - 1 + dl P (n - 1)))) f

theorem exists_of_scan (lo : ℕ) : ∀ f n cur, 2 ≤ n → (∃ m, m + 1 < n ∧ cur ≤ m + σ 0 m) →
    scan lo f n cur = true → ∀ k, n ≤ k → k < n + f → lo ≤ k → ∃ m < k, k + 3 ≤ m + σ 0 m
  | 0, _, _, _, _, _, _, h1, h2, _ => by omega
  | f + 1, n, cur, hn, ⟨m0, hm0, hc⟩, h, k, h1, h2, h3 => by
    change ((Nat.blt n lo || Nat.ble (n + 3) (max cur (n - 1 + dl P (n - 1)))) &&
        scan lo f (n + 1) (max cur (n - 1 + dl P (n - 1)))) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    have hw : ∃ m, m < n ∧ max cur (n - 1 + dl P (n - 1)) ≤ m + σ 0 m := by
      rcases le_total cur (n - 1 + dl P (n - 1)) with hle | hle
      · refine ⟨n - 1, by omega, ?_⟩
        rw [max_eq_right hle]
        have := dl_le P P_prime (n - 1) (by omega)
        omega
      · exact ⟨m0, by omega, by rw [max_eq_left hle]; exact hc⟩
    obtain ⟨m, hm, hmc⟩ := hw
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rw [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at ha
      rcases ha with ha | ha
      · omega
      · exact ⟨m, hm, le_trans ha hmc⟩
    · exact exists_of_scan lo f (n + 1) _ (by omega) ⟨m, by omega, hmc⟩ hb k hlt (by omega) h3

theorem of_chunk {lo f n0 k : ℕ} (h : scan lo f n0 0 = true) (hn0 : 2 ≤ n0) (h1 : n0 ≤ k)
    (h2 : k < n0 + f) (h3 : lo ≤ k) : ∃ m < k, k + 3 ≤ m + σ 0 m :=
  exists_of_scan lo f n0 0 hn0 ⟨0, by omega, Nat.zero_le _⟩ h k h1 h2 h3

/-- Every `25 ≤ k ≤ 25000` has a witness (`of_chunk`). -/
theorem chunk_0 : scan 25 24999 2 0 = true := by decide +kernel

/-- Every `25001 ≤ k ≤ 50000` has a witness (`of_chunk`). -/
theorem chunk_1 : scan 25001 25250 24751 0 = true := by decide +kernel

/-- Every `50001 ≤ k ≤ 75000` has a witness (`of_chunk`). -/
theorem chunk_2 : scan 50001 25250 49751 0 = true := by decide +kernel

/-- Every `75001 ≤ k ≤ 100000` has a witness (`of_chunk`). -/
theorem chunk_3 : scan 75001 25250 74751 0 = true := by decide +kernel

/-- Every `25 ≤ k ≤ 100000` has some `m < k` with `k + 3 ≤ m + σ 0 m`. -/
theorem witness (k : ℕ) (h1 : 25 ≤ k) (h2 : k ≤ 100000) : ∃ m < k, k + 3 ≤ m + σ 0 m := by
  rcases Nat.lt_or_ge k 25001 with h | h
  · exact of_chunk chunk_0 (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge k 50001 with h | h
  · exact of_chunk chunk_1 (by norm_num) (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge k 75001 with h | h
  · exact of_chunk chunk_2 (by norm_num) (by omega) (by omega) (by omega)
  exact of_chunk chunk_3 (by norm_num) (by omega) (by omega) (by omega)

/-- FC `erdos_647` (research open) has no witness `24 < n ≤ 100000`. -/
theorem erdos_647_le_100000 : ¬ ∃ n > 24, n ≤ 100000 ∧ ⨆ m : Fin n, (m : ℕ) + σ 0 m ≤ n + 2 := by
  rintro ⟨n, hn, hN, hs⟩
  obtain ⟨m, hm, hk⟩ := witness n hn hN
  have h := (le_ciSup (Set.finite_range fun i : Fin n => (i : ℕ) + σ 0 i).bddAbove ⟨m, hm⟩).trans hs
  dsimp only at h
  omega

end ErdosSwarm.Erdos647Small
