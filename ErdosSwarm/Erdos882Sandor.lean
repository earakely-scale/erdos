import FormalConjectures.ErdosProblems.«882»

/-!
# Erdős #882: Sándor's subset-sum antichain

For `m ≥ 1` the set `A = {2^i + m·2^m : i < m}` has no two distinct nonempty subsets whose sums
divide one another. This is FC `Erdos882.erdos_882.variants.sandor`.

A subset indexed by `T ⊆ {0, …, m-1}` has sum `|T|·M + r(T)` with `M = m·2^m` and
`r(T) = ∑_{i ∈ T} 2^i < 2^m`. Suppose `s₂ = t·s₁`. Since `s₁ ≥ M` and `s₂ < (m+1)·M`, we get
`t ≤ m`, so `t·r(T₁) < M`. Comparing quotients and remainders mod `M` gives `|T₂| = t·|T₁|` and
`r(T₂) = t·r(T₁)`. The binary digit sum of `r(T)` is `|T|` and is submultiplicative, and the
digit sum of `t ≥ 2` is less than `t`. So `t = 1`, and then `T₁ = T₂`.
-/

namespace ErdosSwarm.Erdos882

open Finset

/-- The binary digit sum of `n`. -/
def binSum (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem binSum_zero : binSum 0 = 0 := by simp [binSum]

theorem binSum_bit (e x : ℕ) (he : e < 2) : binSum (e + 2 * x) = e + binSum x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · interval_cases e <;> simp [binSum]
  · rw [binSum, Nat.digits_add 2 (by norm_num) e x he (Or.inr hx.ne'), List.sum_cons]
    rfl

theorem binSum_eq (n : ℕ) : binSum n = n % 2 + binSum (n / 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2]
  exact binSum_bit _ _ (Nat.mod_lt _ (by norm_num))

theorem binSum_one : binSum 1 = 1 := by simp [binSum]

theorem binSum_two_mul (x : ℕ) : binSum (2 * x) = binSum x := by
  simpa using binSum_bit 0 x (by norm_num)

theorem binSum_le_self (n : ℕ) : binSum n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [binSum_zero]
    · rw [binSum_eq]
      have := ih (n / 2) (Nat.div_lt_self hn (by norm_num))
      omega

theorem binSum_lt_self {t : ℕ} (ht : 2 ≤ t) : binSum t < t := by
  rw [binSum_eq]
  have := binSum_le_self (t / 2)
  omega

theorem binSum_add_le (a b : ℕ) : binSum (a + b) ≤ binSum a + binSum b := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    subst h
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp [binSum_zero]
    rw [binSum_eq a, binSum_eq b]
    by_cases hc : a % 2 + b % 2 < 2
    · have hab : a + b = (a % 2 + b % 2) + 2 * (a / 2 + b / 2) := by omega
      rw [hab, binSum_bit _ _ hc]
      have := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      omega
    · have hab : a + b = 2 * (a / 2 + b / 2 + 1) := by omega
      rw [hab, binSum_two_mul]
      have h1 := ih (a / 2 + b / 2 + 1) (by omega) (a / 2 + b / 2) 1 rfl
      have h2 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      rw [binSum_one] at h1
      omega

theorem binSum_mul_le (t r : ℕ) : binSum (t * r) ≤ binSum t * binSum r := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [binSum_zero]
    have htr : t * r = (t % 2) * r + 2 * (t / 2 * r) := by
      conv_lhs => rw [← Nat.mod_add_div t 2]
      ring
    have hlow : binSum ((t % 2) * r) = (t % 2) * binSum r := by
      rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h, binSum_zero]
    have hrec := ih (t / 2) (Nat.div_lt_self ht (by norm_num))
    calc binSum (t * r) ≤ binSum ((t % 2) * r) + binSum (2 * (t / 2 * r)) := by
          rw [htr]; exact binSum_add_le _ _
      _ = (t % 2) * binSum r + binSum (t / 2 * r) := by rw [hlow, binSum_two_mul]
      _ ≤ (t % 2) * binSum r + binSum (t / 2) * binSum r := by omega
      _ = binSum t * binSum r := by rw [binSum_eq t]; ring

theorem binSum_add_two_pow {a x : ℕ} (hx : x < 2 ^ a) : binSum (x + 2 ^ a) = binSum x + 1 := by
  induction a generalizing x with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    simp [binSum_one, binSum_zero]
  | succ a ih =>
    have hx' : x / 2 < 2 ^ a := by
      rw [pow_succ] at hx
      omega
    have h : x + 2 ^ (a + 1) = x % 2 + 2 * (x / 2 + 2 ^ a) := by
      rw [pow_succ]
      omega
    rw [h, binSum_bit _ _ (Nat.mod_lt _ (by norm_num)), ih hx', binSum_eq x]
    ring

/-- The binary digit sum of `∑_{i ∈ s} 2^i` is `|s|`. -/
theorem binSum_sum_two_pow (s : Finset ℕ) : binSum (∑ i ∈ s, 2 ^ i) = s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp [binSum_zero]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha, add_comm (2 ^ a),
      binSum_add_two_pow (Nat.geomSum_lt le_rfl hlt), ih]

/-- **Erdős #882, Sándor's construction**: `{2^i + m·2^m : i < m}` is a subset-sum antichain. -/
theorem sandor (m : ℕ) (hm : 1 ≤ m) :
    Erdos882.IsSubsetSumAntichain ((Finset.range m).image (fun i => 2 ^ i + m * 2 ^ m)) := by
  intro S₁ h₁ S₂ h₂ hne₁ hne₂ hS hdvd
  obtain ⟨T₁, hT₁, rfl⟩ := Finset.subset_image_iff.mp h₁
  obtain ⟨T₂, hT₂, rfl⟩ := Finset.subset_image_iff.mp h₂
  set M := m * 2 ^ m with hM
  have hinj : ∀ T : Finset ℕ, ∀ x ∈ T, ∀ y ∈ T, 2 ^ x + M = 2 ^ y + M → x = y :=
    fun _ x _ y _ h => Nat.pow_right_injective le_rfl (by simpa using h)
  have hsum : ∀ T : Finset ℕ, ∑ a ∈ T.image (fun i => 2 ^ i + M), a =
      (∑ i ∈ T, 2 ^ i) + T.card * M := by
    intro T
    rw [sum_image (hinj T), sum_add_distrib, sum_const, smul_eq_mul]
  rw [hsum, hsum] at hdvd
  have hTne : T₁ ≠ T₂ := fun h => hS (by rw [h])
  set r₁ := ∑ i ∈ T₁, 2 ^ i with hr₁
  set r₂ := ∑ i ∈ T₂, 2 ^ i with hr₂
  have hr₁lt : r₁ < 2 ^ m := Nat.geomSum_lt le_rfl fun k hk => mem_range.mp (hT₁ hk)
  have hr₂lt : r₂ < 2 ^ m := Nat.geomSum_lt le_rfl fun k hk => mem_range.mp (hT₂ hk)
  have hk₂le : T₂.card ≤ m := (card_le_card hT₂).trans (card_range m).le
  have hk₁pos : 1 ≤ T₁.card := card_pos.mpr (image_nonempty.mp hne₁)
  have hk₂pos : 1 ≤ T₂.card := card_pos.mpr (image_nonempty.mp hne₂)
  have hpow : 2 ^ m ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_left _ hm
  have hMpos : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos m) hpow
  obtain ⟨t, ht⟩ := hdvd
  -- `s₂ < (m + 1) M` and `s₁ ≥ M`, so `t ≤ m`.
  have hs₂ : r₂ + T₂.card * M < (m + 1) * M := by nlinarith
  have hs₁ : M ≤ r₁ + T₁.card * M := by nlinarith
  have htm : t ≤ m := by
    have : t * M < (m + 1) * M := by
      calc t * M ≤ t * (r₁ + T₁.card * M) := Nat.mul_le_mul_left t hs₁
        _ = r₂ + T₂.card * M := by rw [ht]; ring
        _ < (m + 1) * M := hs₂
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have htr : t * r₁ < M := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simpa using hMpos
    calc t * r₁ ≤ m * r₁ := Nat.mul_le_mul_right r₁ htm
      _ < m * 2 ^ m := Nat.mul_lt_mul_of_pos_left hr₁lt (by omega)
  have hrhs : (r₁ + T₁.card * M) * t = t * r₁ + (t * T₁.card) * M := by ring
  rw [hrhs] at ht
  have hk : T₂.card = t * T₁.card := by
    have e₁ : (r₂ + T₂.card * M) / M = T₂.card := by
      rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt (hr₂lt.trans_le hpow), zero_add]
    have e₂ : (t * r₁ + (t * T₁.card) * M) / M = t * T₁.card := by
      rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt htr, zero_add]
    rw [← e₁, ← e₂, ht]
  have hr : r₂ = t * r₁ := by
    have e₁ : (r₂ + T₂.card * M) % M = r₂ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hr₂lt.trans_le hpow)]
    have e₂ : (t * r₁ + (t * T₁.card) * M) % M = t * r₁ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htr]
    rw [← e₁, ← e₂, ht]
  have hbin₁ : binSum r₁ = T₁.card := binSum_sum_two_pow T₁
  have hbin₂ : binSum r₂ = T₂.card := binSum_sum_two_pow T₂
  rcases Nat.lt_or_ge t 2 with ht2 | ht2
  · -- `t = 1`: equal binary sums give equal index sets.
    have ht1 : t = 1 := by
      rcases Nat.lt_or_ge t 1 with h0 | h1
      · have : t = 0 := by omega
        subst this
        omega
      · omega
    subst ht1
    exact hTne (Finset.geomSum_injective le_rfl (by simpa using hr.symm))
  · -- `t ≥ 2`: the digit sum of `t r₁` is below `t |T₁|`.
    have h1 : binSum (t * r₁) ≤ binSum t * T₁.card := hbin₁ ▸ binSum_mul_le t r₁
    have h2 : binSum t * T₁.card < t * T₁.card :=
      Nat.mul_lt_mul_of_pos_right (binSum_lt_self ht2) (by omega)
    rw [← hr, hbin₂, hk] at h1
    omega

end ErdosSwarm.Erdos882
