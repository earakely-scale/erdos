import Mathlib

/-!
# Erdős Problem 28 for the linear forms `a + k * b`

Replace the sums `a + b` in Problem 28 by `a + k * b`, with `a` and `b` from the same set `A`.

* For every `k ≥ 2` some `A` represents every natural number in exactly one way: the numbers whose
  digits in base `k ^ 2` are all less than `k`. It is the only such set. So the analogue of
  Problem 28 is false for every `k ≥ 2`.
* For `k = 1`, the form of Problem 28, and for `k = 0` no set has this property.

The example is classical. A proof of Problem 28 has to use that both summands have the same
coefficient. This gives no new bound for the limsup in Problem 28.
-/

namespace ErdosSwarm.Erdos28

open Filter

/-- Every natural number is `a + k * b` with `a, b ∈ A` in exactly one way. -/
def UniquelyRepresents (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ n, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + k * p.2 = n

/-- The numbers whose digits in base `k ^ 2` are all less than `k`. -/
def smallDigits (k : ℕ) : Set ℕ := {n | ∀ d ∈ Nat.digits (k ^ 2) n, d < k}

theorem mem_smallDigits_iff {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    n ∈ smallDigits k ↔ n % k ^ 2 < k ∧ n / k ^ 2 ∈ smallDigits k := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [smallDigits]
    omega
  · simp only [smallDigits, Set.mem_ofPred_eq]
    rw [Nat.digits_def' (Nat.one_lt_pow two_ne_zero hk) hn]
    simp

/-- For `k ≥ 2` the set `smallDigits k` represents every natural number exactly once. -/
theorem uniquelyRepresents_smallDigits {k : ℕ} (hk : 2 ≤ k) :
    UniquelyRepresents k (smallDigits k) := by
  have hk0 : 0 < k := by omega
  have hq : 0 < k ^ 2 := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- the last digits `r`, `s` of `a`, `b` are determined by `n % k ^ 2 = r + k * s`
    have key : ∀ r s u v, r < k → s < k → (r + k ^ 2 * u) + k * (s + k ^ 2 * v) = n →
        r = n % k ∧ s = n / k % k ∧ u + k * v = n / k ^ 2 := by
      intro r s u v hr hs h
      have h1 : n = r + k * (s + k * (u + k * v)) := by rw [← h]; ring
      have h2 : n / k = s + k * (u + k * v) := by
        rw [h1, Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt hr, zero_add]
      refine ⟨?_, ?_, ?_⟩
      · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      · rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
      · rw [pow_two, ← Nat.div_div_eq_div_mul, h2, Nat.add_mul_div_left _ _ hk0,
          Nat.div_eq_of_lt hs, zero_add]
    have hmem : ∀ r u, r < k → u ∈ smallDigits k → r + k ^ 2 * u ∈ smallDigits k := by
      intro r u hr hu
      have hr' : r < k ^ 2 := hr.trans_le (Nat.le_self_pow two_ne_zero k)
      rw [mem_smallDigits_iff hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr',
        Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr', zero_add]
      exact ⟨hr, hu⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · refine ⟨(0, 0), ⟨by simp [smallDigits], by simp [smallDigits], by simp⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨-, -, h⟩
      have h' : a + k * b = 0 := h
      have hb : b = 0 := by
        rcases Nat.mul_eq_zero.1 (Nat.add_eq_zero_iff.1 h').2 with h0 | h0
        · omega
        · exact h0
      exact Prod.ext (Nat.add_eq_zero_iff.1 h').1 hb
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, huniq⟩ :=
      ih (n / k ^ 2) (Nat.div_lt_self hn (Nat.one_lt_pow two_ne_zero hk))
    refine ⟨(n % k + k ^ 2 * u, n / k % k + k ^ 2 * v),
      ⟨hmem _ _ (Nat.mod_lt _ hk0) hu, hmem _ _ (Nat.mod_lt _ hk0) hv, ?_⟩, ?_⟩
    · have huv' : u + k * v = n / k / k := by rw [Nat.div_div_eq_div_mul, ← pow_two]; exact huv
      calc n % k + k ^ 2 * u + k * (n / k % k + k ^ 2 * v)
          = n % k + k * (n / k % k + k * (u + k * v)) := by ring
        _ = n := by rw [huv', Nat.mod_add_div, Nat.mod_add_div]
    · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
      obtain ⟨ha1, ha2⟩ := (mem_smallDigits_iff hk a).1 ha
      obtain ⟨hb1, hb2⟩ := (mem_smallDigits_iff hk b).1 hb
      have hab' : a + k * b = n := hab
      obtain ⟨h1, h2, h3⟩ := key (a % k ^ 2) (b % k ^ 2) (a / k ^ 2) (b / k ^ 2) ha1 hb1
        (by rw [Nat.mod_add_div, Nat.mod_add_div]; exact hab')
      obtain ⟨h4, h5⟩ := Prod.mk.inj (huniq (a / k ^ 2, b / k ^ 2) ⟨ha2, hb2, h3⟩)
      refine Prod.ext ?_ ?_
      · change a = n % k + k ^ 2 * u
        rw [← h1, ← h4, Nat.mod_add_div]
      · change b = n / k % k + k ^ 2 * v
        rw [← h2, ← h5, Nat.mod_add_div]

/-- For `k ≥ 2` at most one set represents every natural number exactly once. -/
theorem UniquelyRepresents.eq {k : ℕ} (hk : 2 ≤ k) {A B : Set ℕ}
    (hA : UniquelyRepresents k A) (hB : UniquelyRepresents k B) : A = B := by
  have zero_mem : ∀ {C : Set ℕ}, UniquelyRepresents k C → 0 ∈ C := by
    intro C hC
    obtain ⟨⟨a, b⟩, ⟨ha, -, h⟩, -⟩ := hC 0
    exact (Nat.add_eq_zero_iff.1 h).1 ▸ ha
  -- if `A` and `B` agree below `n` and `n ∈ A`, then `n` has no second representation in `B`
  have step : ∀ {C D : Set ℕ}, UniquelyRepresents k C → UniquelyRepresents k D →
      ∀ n, (∀ m < n, m ∈ C ↔ m ∈ D) → n ∈ C → n ∈ D := by
    intro C D hC hD n ih hn
    obtain ⟨⟨a, b⟩, ⟨ha, hb, h⟩, -⟩ := hD n
    have h' : a + k * b = n := h
    have h2 : 2 * b ≤ k * b := Nat.mul_le_mul_right b hk
    by_contra hnD
    have han : a ≠ n := fun h0 => hnD (h0 ▸ ha)
    have := (hC n).unique (y₁ := (a, b)) (y₂ := (n, 0))
      ⟨(ih a (by omega)).2 ha, (ih b (by omega)).2 hb, h⟩ ⟨hn, zero_mem hC, by simp⟩
    exact han (Prod.mk.inj this).1
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact ⟨step hA hB n ih, step hB hA n fun m hm => (ih m hm).symm⟩

/-- **Which forms have a set with unique representations.** Some `A` represents every natural
number as `a + k * b` in exactly one way if and only if `k ≥ 2`. -/
theorem exists_uniquelyRepresents_iff (k : ℕ) : (∃ A, UniquelyRepresents k A) ↔ 2 ≤ k := by
  refine ⟨fun ⟨A, hA⟩ => ?_, fun hk => ⟨_, uniquelyRepresents_smallDigits hk⟩⟩
  by_contra! hk
  obtain ⟨⟨a, b⟩, ⟨ha, hb, h⟩, -⟩ := hA 1
  have h' : a + k * b = 1 := h
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · -- the second coordinate is free
    obtain ⟨⟨c, d⟩, ⟨hc, -, h0⟩, -⟩ := hA 0
    have h1 : a = 1 := by omega
    have h2 : c = 0 := by
      have h0' : c + 0 * d = 0 := h0
      omega
    subst h1 h2
    have := (hA 0).unique (y₁ := (0, 0)) (y₂ := (0, 1)) ⟨hc, hc, by simp⟩ ⟨hc, ha, by simp⟩
    simp at this
  · -- the two summands of `1` can be exchanged
    have := (hA 1).unique (y₁ := (a, b)) (y₂ := (b, a)) ⟨ha, hb, h⟩ ⟨hb, ha, by simp; omega⟩
    have := (Prod.mk.inj this).1
    omega

/-- **The analogue of Problem 28 for `a + k * b` is false** for every `k ≥ 2`. -/
theorem not_erdos_28_linear_form {k : ℕ} (hk : 2 ≤ k) : ¬ ∀ A : Set ℕ,
    {n | ¬ ∃ a ∈ A, ∃ b ∈ A, a + k * b = n}.Finite →
    limsup (fun n : ℕ =>
      (({p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + k * p.2 = n}.ncard : ℕ) : ℕ∞)) atTop = ⊤ := by
  intro h
  have hu := uniquelyRepresents_smallDigits hk
  have h1 : ∀ n, {p : ℕ × ℕ | p.1 ∈ smallDigits k ∧ p.2 ∈ smallDigits k ∧
      p.1 + k * p.2 = n}.ncard = 1 := fun n => by
    obtain ⟨p, hp, hp'⟩ := hu n
    exact Set.ncard_eq_one.2 ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨hp, hp'⟩⟩
  have h2 := h (smallDigits k) (by
    convert Set.finite_empty (α := ℕ)
    refine Set.eq_empty_iff_forall_notMem.2 fun n hn => hn ?_
    obtain ⟨p, ⟨ha, hb, hab⟩, -⟩ := hu n
    exact ⟨p.1, ha, p.2, hb, hab⟩)
  simp [h1] at h2

end ErdosSwarm.Erdos28
