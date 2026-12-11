import FormalConjectures.ErdosProblems.«886»

/-!
# Erdős #886 `variants.rosenfeld_infinite`: infinitely many `n` have four divisors in
`(√n, √n + 16 n^(1/4))`

FC `Erdos886.erdos_886.variants.rosenfeld_infinite` (Erdős–Rosenfeld 1997) states that infinitely
many `n` have at least four divisors `d` with `n^(1/2) < d < n^(1/2) + 16 n^(1/2 - 1/4)`.

We use `n = m (m+1) ⋯ (m+7)` for `m ≥ 2`. With `s = m (m+7)` the factors pair up as
`(m+1)(m+6) = s + 6`, `(m+2)(m+5) = s + 10` and `(m+3)(m+4) = s + 12`, so
`n = s (s+6) (s+10) (s+12)`. The four divisors are

* `(s+10)(s+12) = s² + 22s + 120`, with cofactor `s (s+6)`;
* `(s+6)(s+12) = s² + 18s + 72`, with cofactor `s (s+10)`;
* `(s+6)(s+10) = s² + 16s + 60`, with cofactor `s (s+12)`;
* `(m+1)(m+2)(m+4)(m+7) = s² + 14s + 56 + 8m`, with cofactor `m (m+3)(m+5)(m+6) = s² + 14s − 8m`.

Each exceeds its cofactor, so it exceeds `√n`, and the four are distinct. Each is at most
`s² + 22s + 120`. On the other side `n ≥ (s² + 14s)²` (the difference is `56 s² + 720 s`) and
`n ≥ s⁴`, so `√n + 16 n^(1/4) ≥ s² + 30 s > s² + 22 s + 120` once `s ≥ 16`, which holds for
`m ≥ 2` (`s ≥ 18`). The membership step is `mem_divisors_of`.
-/

namespace ErdosSwarm.Erdos886

open _root_.Erdos886

/-- A divisor `d` of `n = d * c` with `c < d` and `d ≤ s² + 22 s + 120` lies in the FC window
`(n^(1/2), n^(1/2) + 16 n^(1/2 - 1/4))`, provided `16 ≤ s`, `(s² + 14 s)² ≤ n` and `s⁴ ≤ n`. -/
theorem mem_divisors_of {n d c s : ℕ} (hn : n = d * c) (hcd : c < d)
    (hd : d ≤ s ^ 2 + 22 * s + 120) (hs : 16 ≤ s) (h1 : (s ^ 2 + 14 * s) ^ 2 ≤ n)
    (h2 : s ^ 4 ≤ n) : d ∈ Erdos886Divisors n (1/4) 16 := by
  have hs4 : 0 < s ^ 4 := by positivity
  have hn0 : 0 < n := lt_of_lt_of_le hs4 h2
  unfold Erdos886Divisors
  rw [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨⟨c, hn⟩, hn0.ne'⟩, ?_, ?_⟩
  · rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by exact_mod_cast lt_of_le_of_lt (Nat.zero_le c) hcd)]
    have : n < d ^ 2 := by
      rw [hn, sq]
      exact Nat.mul_lt_mul_of_pos_left hcd (lt_of_le_of_lt (Nat.zero_le c) hcd)
    exact_mod_cast this
  · have hsq : (s : ℝ) ^ 2 + 14 * s ≤ (n : ℝ) ^ (1/2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have h0 : (0 : ℝ) ≤ (s : ℝ) ^ 2 + 14 * s := by positivity
      calc (s : ℝ) ^ 2 + 14 * s = Real.sqrt (((s : ℝ) ^ 2 + 14 * s) ^ 2) := (Real.sqrt_sq h0).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast h1)
    have h4 : (s : ℝ) ≤ (n : ℝ) ^ (1/2 - 1/4 : ℝ) := by
      have he : (1/2 - 1/4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
      rw [he]
      calc (s : ℝ) = ((s : ℝ) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
            (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
        _ ≤ (n : ℝ) ^ ((4 : ℕ) : ℝ)⁻¹ :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2) (by positivity)
    have hdR : (d : ℝ) ≤ (s : ℝ) ^ 2 + 22 * s + 120 := by exact_mod_cast hd
    have hsR : (16 : ℝ) ≤ s := by exact_mod_cast hs
    linarith

/-- `n = m (m+1) ⋯ (m+7)`, written as `s (s+6) (s+10) (s+12)` with `s = m (m+7)`. -/
def prod8 (m : ℕ) : ℕ :=
  m * (m + 7) * ((m + 1) * (m + 6)) * ((m + 2) * (m + 5)) * ((m + 3) * (m + 4))

theorem prod8_eq (m : ℕ) :
    prod8 m = m * (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 7) := by
  unfold prod8; ring

/-- For `m ≥ 2`, `prod8 m` has at least four divisors in the FC window. -/
theorem four_le_card (m : ℕ) (hm : 2 ≤ m) : 4 ≤ (Erdos886Divisors (prod8 m) (1/4) 16).card := by
  set s := m * (m + 7) with hs
  have e6 : (m + 1) * (m + 6) = s + 6 := by rw [hs]; ring
  have e10 : (m + 2) * (m + 5) = s + 10 := by rw [hs]; ring
  have e12 : (m + 3) * (m + 4) = s + 12 := by rw [hs]; ring
  have hn : prod8 m = s * (s + 6) * (s + 10) * (s + 12) := by
    unfold prod8; rw [e6, e10, e12]
  have hms : m ≤ s := by rw [hs]; nlinarith
  have hs16 : 16 ≤ s := by rw [hs]; nlinarith
  have h1 : (s ^ 2 + 14 * s) ^ 2 ≤ prod8 m := by rw [hn]; nlinarith
  have h2 : s ^ 4 ≤ prod8 m := by rw [hn]; nlinarith
  -- the fourth divisor, in terms of `s` and `m`
  have e4 : (m + 1) * (m + 2) * (m + 4) * (m + 7) = s ^ 2 + 14 * s + 56 + 8 * m := by
    rw [hs]; ring
  have c4 : m * (m + 3) * (m + 5) * (m + 6) + 8 * m = s ^ 2 + 14 * s := by
    rw [hs]; ring
  have hd1 : (s + 10) * (s + 12) ∈ Erdos886Divisors (prod8 m) (1/4) 16 :=
    mem_divisors_of (c := s * (s + 6)) (s := s) (by rw [hn]; ring) (by nlinarith) (by nlinarith)
      hs16 h1 h2
  have hd2 : (s + 6) * (s + 12) ∈ Erdos886Divisors (prod8 m) (1/4) 16 :=
    mem_divisors_of (c := s * (s + 10)) (s := s) (by rw [hn]; ring) (by nlinarith) (by nlinarith)
      hs16 h1 h2
  have hd3 : (s + 6) * (s + 10) ∈ Erdos886Divisors (prod8 m) (1/4) 16 :=
    mem_divisors_of (c := s * (s + 12)) (s := s) (by rw [hn]; ring) (by nlinarith) (by nlinarith)
      hs16 h1 h2
  have hd4 : s ^ 2 + 14 * s + 56 + 8 * m ∈ Erdos886Divisors (prod8 m) (1/4) 16 := by
    refine mem_divisors_of (c := m * (m + 3) * (m + 5) * (m + 6)) (s := s) ?_ (by omega)
      (by nlinarith) hs16 h1 h2
    rw [← e4]; unfold prod8; ring
  have hsub : ({(s + 10) * (s + 12), (s + 6) * (s + 12), (s + 6) * (s + 10),
      s ^ 2 + 14 * s + 56 + 8 * m} : Finset ℕ) ⊆ Erdos886Divisors (prod8 m) (1/4) 16 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hd1, hd2, hd3, hd4]
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  have a3 : s ^ 2 + 14 * s + 56 + 8 * m < (s + 6) * (s + 10) := by nlinarith
  have a2 : (s + 6) * (s + 10) < (s + 6) * (s + 12) := by nlinarith
  have a1 : (s + 6) * (s + 12) < (s + 10) * (s + 12) := by nlinarith
  generalize (s + 10) * (s + 12) = D1 at a1 ⊢
  generalize (s + 6) * (s + 12) = D2 at a1 a2 ⊢
  generalize (s + 6) * (s + 10) = D3 at a2 a3 ⊢
  generalize s ^ 2 + 14 * s + 56 + 8 * m = D4 at a3 ⊢
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_pair (by omega)]

/-- FC `Erdos886.erdos_886.variants.rosenfeld_infinite`. -/
theorem rosenfeld_infinite : type_of% @_root_.Erdos886.erdos_886.variants.rosenfeld_infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ⟨prod8 (a + 2), four_le_card (a + 2) (by omega), ?_⟩
  have hdvd : a + 2 ∣ prod8 (a + 2) := by
    unfold prod8
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_mul_right _ _) _) _) _
  have hle : a + 2 ≤ prod8 (a + 2) := Nat.le_of_dvd (by unfold prod8; positivity) hdvd
  omega

end ErdosSwarm.Erdos886
