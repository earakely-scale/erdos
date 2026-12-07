import FormalConjectures.ErdosProblems.«1186»

/-!
# Erdős Problem 1186: `δ_k ≤ 1 / ((k - 1) 2^k)` (random colourings)

`δ k = liminf A(n; k) / n²`, where `A(n; k)` (`minMonoCount k n`) is the least number of
monochromatic `k`-term progressions `(a, d)` (`a ≥ 1`, `d ≥ 1`, `a + (k - 1) d ≤ n`) in a
`2`-colouring of `{1, …, n}`.

* Counting progressions (`two_mul_card_progs_le`): for a fixed first term `a`, at most
  `(n - a) / (k - 1)` differences fit, so `2 (k - 1) · #progressions ≤ n (n - 1) ≤ n²`.
* Averaging (`pow_mul_minMonoCount_le`): colour `x` by `x ∈ s` for each `s ⊆ {1, …, n}`. A fixed
  progression `Q` (`k` distinct points) is monochromatic iff `Q ⊆ s ⊆ {1, …, n}` or
  `s ⊆ {1, …, n} \ Q`: `2 · 2^(n - k)` of the `2^n` sets. Summing over `s` and swapping sums,
  `2^n · A(n; k) ≤ Σ_s monoCount ≤ #progressions · 2 · 2^(n - k)`.
* Together, `(k - 1) 2^k A(n; k) ≤ n²` for `n ≥ k`, hence `δ k ≤ 1 / ((k - 1) 2^k)`.
-/

open Finset Filter

namespace ErdosSwarm.Erdos1186.Random

open _root_.Erdos1186

/-- The `k`-term progressions `(a, d)` in `{1, …, n}`: the index set of `monoCount k n`. -/
def progs (k n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 + (k - 1) * p.2 ≤ n

/-- `monoCount` counts the progressions that are monochromatic. -/
theorem monoCount_eq_card_filter (k n : ℕ) (c : ℕ → Bool) :
    monoCount k n c = #{p ∈ progs k n | ∀ i < k, c (p.1 + i * p.2) = c p.1} := by
  rw [monoCount, progs, filter_filter]

/-- `∑_{a=1}^{n} (n - a) = n (n - 1) / 2`. -/
theorem sum_Icc_sub_mul_two (n : ℕ) : (∑ a ∈ Icc 1 n, (n - a)) * 2 = n * (n - 1) := by
  rw [← sum_range_id_mul_two]
  congr 1
  refine sum_nbij' (fun a => n - a) (fun i => n - i) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_Icc, mem_range] at ha ⊢
    omega
  · intro i hi
    simp only [mem_Icc, mem_range] at hi ⊢
    omega
  · intro a ha
    simp only [mem_Icc] at ha
    omega
  · intro i hi
    simp only [mem_range] at hi
    omega
  · intro a _
    rfl

/-- **Counting progressions:** `2 (k - 1) · #progs k n ≤ n (n - 1)`. -/
theorem two_mul_card_progs_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    2 * (k - 1) * #(progs k n) ≤ n * (n - 1) := by
  classical
  have hfib : #(progs k n) = ∑ a ∈ Icc 1 n, #{p ∈ progs k n | p.1 = a} := by
    refine card_eq_sum_card_fiberwise ?_
    intro p hp
    simp only [progs, coe_filter, mem_product, Set.mem_ofPred_eq] at hp
    exact hp.1.1
  have hone : ∀ a ∈ Icc 1 n, (k - 1) * #{p ∈ progs k n | p.1 = a} ≤ n - a := by
    intro a _
    have hc : #{p ∈ progs k n | p.1 = a} ≤ (n - a) / (k - 1) := by
      calc #{p ∈ progs k n | p.1 = a} ≤ #(Icc 1 ((n - a) / (k - 1))) := by
            refine card_le_card_of_injOn Prod.snd ?_ ?_
            · intro p hp
              simp only [progs, coe_filter, mem_filter, mem_product, mem_Icc,
                Set.mem_ofPred_eq] at hp
              obtain ⟨⟨⟨_, hd1, _⟩, hlen⟩, rfl⟩ := hp
              simp only [coe_Icc, Set.mem_Icc]
              refine ⟨hd1, (Nat.le_div_iff_mul_le (by omega)).2 ?_⟩
              rw [Nat.mul_comm]
              omega
            · intro p hp q hq hpq
              simp only [progs, coe_filter, mem_filter, Set.mem_ofPred_eq] at hp hq
              exact Prod.ext (hp.2.trans hq.2.symm) hpq
        _ = (n - a) / (k - 1) := by simp
    calc (k - 1) * #{p ∈ progs k n | p.1 = a} ≤ (k - 1) * ((n - a) / (k - 1)) :=
          Nat.mul_le_mul_left _ hc
      _ ≤ n - a := Nat.mul_div_le _ _
  have hsum : (k - 1) * #(progs k n) ≤ ∑ a ∈ Icc 1 n, (n - a) := by
    rw [hfib, mul_sum]
    exact sum_le_sum hone
  have h2 := sum_Icc_sub_mul_two n
  calc 2 * (k - 1) * #(progs k n) = (k - 1) * #(progs k n) * 2 := by ring
    _ ≤ (∑ a ∈ Icc 1 n, (n - a)) * 2 := Nat.mul_le_mul_right _ hsum
    _ = n * (n - 1) := h2

/-- The colouring of `ℕ` by membership in `s`. -/
def colourOf (s : Finset ℕ) : ℕ → Bool := fun x => decide (x ∈ s)

/-- A progression is monochromatic under `colourOf s` for at most `2 · 2^(n - k)` of the sets
`s ⊆ {1, …, n}`. -/
theorem card_mono_le {k n : ℕ} {p : ℕ × ℕ} (hp : p ∈ progs k n) :
    #{s ∈ (Icc 1 n).powerset | ∀ i < k, colourOf s (p.1 + i * p.2) = colourOf s p.1} ≤
      2 * 2 ^ (n - k) := by
  classical
  simp only [progs, mem_filter, mem_product, mem_Icc] at hp
  obtain ⟨⟨⟨ha1, _⟩, ⟨hd1, _⟩⟩, hlen⟩ := hp
  set U := Icc 1 n with hU
  set Q := (range k).image fun i => p.1 + i * p.2 with hQ
  have hQU : Q ⊆ U := by
    intro x hx
    simp only [hQ, mem_image, mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have : i * p.2 ≤ (k - 1) * p.2 := Nat.mul_le_mul_right _ (by omega)
    simp only [hU, mem_Icc]
    omega
  have hQcard : #Q = k := by
    rw [hQ, card_image_of_injective _ ?_, card_range]
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd1 (by simpa using hij)
  have hUcard : #U = n := by simp [hU]
  have hsub : {s ∈ U.powerset | ∀ i < k, colourOf s (p.1 + i * p.2) = colourOf s p.1} ⊆
      Icc Q U ∪ (U \ Q).powerset := by
    intro s hs
    rw [mem_filter, mem_powerset] at hs
    obtain ⟨hsU, hmono⟩ := hs
    simp only [colourOf] at hmono
    rw [mem_union, mem_Icc, mem_powerset]
    by_cases ha : p.1 ∈ s
    · left
      refine ⟨fun x hx => ?_, hsU⟩
      simp only [hQ, mem_image, mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have h := hmono i hi
      simp only [ha, decide_true, decide_eq_true_eq] at h
      exact h
    · right
      intro x hxs
      refine mem_sdiff.2 ⟨hsU hxs, fun hx => ?_⟩
      simp only [hQ, mem_image, mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have h := hmono i hi
      simp only [ha, decide_false, decide_eq_false_iff_not] at h
      exact h hxs
  calc _ ≤ #(Icc Q U ∪ (U \ Q).powerset) := card_le_card hsub
    _ ≤ #(Icc Q U) + #((U \ Q).powerset) := card_union_le _ _
    _ = 2 * 2 ^ (n - k) := by
      rw [card_Icc_finset hQU, card_powerset, card_sdiff_of_subset hQU, hQcard, hUcard]
      ring

/-- **Averaging over the `2^n` colourings `colourOf s`, `s ⊆ {1, …, n}`.** -/
theorem pow_mul_minMonoCount_le (k n : ℕ) :
    2 ^ n * minMonoCount k n ≤ #(progs k n) * (2 * 2 ^ (n - k)) := by
  classical
  set U := Icc 1 n with hU
  have hlow : #U.powerset • minMonoCount k n ≤
      ∑ s ∈ U.powerset, monoCount k n (colourOf s) :=
    card_nsmul_le_sum _ _ _ fun s _ => minMonoCount_le k n (colourOf s)
  rw [card_powerset, hU, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hlow
  refine hlow.trans ?_
  have hswap : ∑ s ∈ U.powerset, monoCount k n (colourOf s) =
      ∑ p ∈ progs k n,
        #{s ∈ U.powerset | ∀ i < k, colourOf s (p.1 + i * p.2) = colourOf s p.1} := by
    simp only [monoCount_eq_card_filter, card_filter]
    exact sum_comm
  rw [← hU, hswap]
  calc _ ≤ ∑ _p ∈ progs k n, 2 * 2 ^ (n - k) := sum_le_sum fun p hp => card_mono_le hp
    _ = #(progs k n) * (2 * 2 ^ (n - k)) := by rw [sum_const, smul_eq_mul]

/-- **Finite bound:** `(k - 1) 2^k A(n; k) ≤ n²` for `n ≥ k ≥ 2`. -/
theorem minMonoCount_mul_le {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    (k - 1) * 2 ^ k * minMonoCount k n ≤ n ^ 2 := by
  have h1 := pow_mul_minMonoCount_le k n
  have h2 := two_mul_card_progs_le hk n
  have hsplit : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have h3 : 2 ^ k * minMonoCount k n ≤ 2 * #(progs k n) := by
    have hpos : 0 < 2 ^ (n - k) := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc 2 ^ (n - k) * (2 ^ k * minMonoCount k n) = 2 ^ n * minMonoCount k n := by
          rw [hsplit, mul_assoc]
      _ ≤ #(progs k n) * (2 * 2 ^ (n - k)) := h1
      _ = 2 ^ (n - k) * (2 * #(progs k n)) := by ring
  have h4 : n * (n - 1) ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  calc (k - 1) * 2 ^ k * minMonoCount k n = (k - 1) * (2 ^ k * minMonoCount k n) := by ring
    _ ≤ (k - 1) * (2 * #(progs k n)) := Nat.mul_le_mul_left _ h3
    _ = 2 * (k - 1) * #(progs k n) := by ring
    _ ≤ n * (n - 1) := h2
    _ ≤ n ^ 2 := h4

/-- **Erdős #1186, probabilistic upper bound:** `δ_k ≤ 1 / ((k - 1) 2^k)`. -/
theorem delta_le (k : ℕ) (hk : 2 ≤ k) : δ k ≤ 1 / (((k : ℝ) - 1) * 2 ^ k) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hc : (0 : ℝ) < ((k : ℝ) - 1) * 2 ^ k := by
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  refine liminf_le_of_frequently_le ?_ ?_
  · refine Eventually.frequently (eventually_atTop.2 ⟨k, fun n hn => ?_⟩)
    have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    have hnat := minMonoCount_mul_le hk hn
    have hreal : ((k : ℝ) - 1) * 2 ^ k * (minMonoCount k n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← this]
      exact_mod_cast hnat
    rw [div_le_div_iff₀ hn0 hc]
    linarith
  · exact isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => by positivity)

end ErdosSwarm.Erdos1186.Random
