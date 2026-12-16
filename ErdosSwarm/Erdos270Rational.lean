import FormalConjectures.ErdosProblems.«270»

/-!
# Erdős #270: some `f → ∞` makes `∑ 1/((n+1)⋯(n+f(n)))` rational

Write `t n j = 1/((n+1)⋯(n+j))` and `V K n = t n K / K`. For `K ≥ 1`, `V K n` is the tail
`∑_{m ≥ n} t m (K+1)`, by the one-step identity `V K n = t n (K+1) + V K (n+1)`.

A levelled greedy, with state `(K, r)` at `n` and invariant `0 < r < V K n`:
`f n` is the least `j ≥ K+1` with `t n j < r` and `r - t n j ≠ V (K+1) (n+1)` (the tie rule).
The remainder becomes `r - t n (f n)`. The level goes up when that remainder is below
`V (K+1) (n+1)` and `n ≥ 4 (K+1)²`. The levels are unbounded, so `f → ∞`, while the
remainders tend to `0`, so the series is the starting rational.
-/

open Filter Finset Topology

namespace ErdosSwarm.Erdos270Rational

/-- `t n j = 1/((n+1)⋯(n+j))`. -/
noncomputable def t (n j : ℕ) : ℝ := (∏ i ∈ Icc (n + 1) (n + j), (i : ℝ))⁻¹

lemma t_zero (n : ℕ) : t n 0 = 1 := by
  simp [t]

lemma t_succ (n j : ℕ) : t n (j + 1) = t n j / ((n : ℝ) + j + 1) := by
  unfold t
  rw [show n + (j + 1) = (n + j) + 1 by ring, prod_Icc_succ_top (by omega)]
  push_cast
  rw [mul_inv, div_eq_mul_inv]

lemma t_pos (n j : ℕ) : 0 < t n j := by
  induction j with
  | zero => rw [t_zero]; norm_num
  | succ j ih => rw [t_succ]; positivity

lemma t_shift (n j : ℕ) : t (n + 1) j = t n j * ((n : ℝ) + 1) / ((n : ℝ) + j + 1) := by
  induction j with
  | zero => rw [t_zero, t_zero]; field_simp; ring
  | succ j ih =>
    rw [t_succ, t_succ, ih]
    push_cast
    field_simp
    ring

lemma t_succ_le (n j : ℕ) : t n (j + 1) ≤ t n j := by
  rw [t_succ]
  have h := t_pos n j
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma t_succ_lt {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : t n (j + 1) < t n j := by
  rw [t_succ]
  have h := t_pos n j
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma t_anti (n : ℕ) {i j : ℕ} (h : i ≤ j) : t n j ≤ t n i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (t_succ_le n j).trans ih

lemma t_anti_lt {n : ℕ} (hn : 1 ≤ n) {i j : ℕ} (h : i < j) : t n j < t n i := by
  induction j, h using Nat.le_induction with
  | base => exact t_succ_lt hn i
  | succ j _ ih => exact (t_succ_lt hn j).trans ih

lemma t_le_half_pow {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : t n j ≤ (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => rw [t_zero]; norm_num
  | succ j ih =>
    rw [t_succ, pow_succ]
    have h := t_pos n j
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j]

lemma t_one (n : ℕ) : t n 1 = 1 / ((n : ℝ) + 1) := by
  rw [t_succ, t_zero]; ring_nf

/-- `V K n = t n K / K`, the tail `∑_{m ≥ n} t m (K+1)` for `K ≥ 1`. -/
noncomputable def V (K n : ℕ) : ℝ := t n K / K

lemma V_pos {K : ℕ} (hK : 1 ≤ K) (n : ℕ) : 0 < V K n := by
  have := t_pos n K
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold V; positivity

lemma V_step {K : ℕ} (hK : 1 ≤ K) (n : ℕ) : V K n = t n (K + 1) + V K (n + 1) := by
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold V
  rw [t_succ, t_shift]
  field_simp
  ring

lemma V_le_t_one {K : ℕ} (hK : 1 ≤ K) (n : ℕ) : V K n ≤ 1 / ((n : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 := t_anti n hK
  have h3 := t_pos n K
  rw [← t_one]
  unfold V
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma t_succ_eq (n K : ℕ) : t n (K + 1) = t n K / ((n : ℝ) + K + 1) := t_succ n K

lemma V_shift (K n : ℕ) : V K (n + 1) = t n K * ((n : ℝ) + 1) / (((n : ℝ) + K + 1) * K) := by
  unfold V; rw [t_shift]; field_simp

lemma V_succ_shift (K n : ℕ) :
    V (K + 1) (n + 1) = t n K * ((n : ℝ) + 1) / (((n : ℝ) + K + 1) * ((n : ℝ) + K + 2) * (K + 1)) := by
  unfold V; rw [t_shift, t_succ]; push_cast; field_simp; ring

/-- The tail at level `K` is at least `t n (K+1)` once `K ≤ n + 1`. -/
lemma t_le_V_succ {K n : ℕ} (hK : 1 ≤ K) (hn : K ≤ n + 1) : t n (K + 1) ≤ V K (n + 1) := by
  have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (K : ℝ) ≤ n + 1 := by exact_mod_cast hn
  have h3 := t_pos n K
  have e : V K (n + 1) - t n (K + 1) =
      t n K * ((n : ℝ) + 1 - K) / (((n : ℝ) + K + 1) * K) := by
    rw [V_shift, t_succ]; field_simp
  have : 0 ≤ V K (n + 1) - t n (K + 1) := by
    rw [e]; apply div_nonneg (mul_nonneg h3.le (by linarith)); positivity
  linarith

/-- The tie bound: `V (K+1) (n+1) + t n (K+1) ≤ V K (n+1)` once `2K ≤ n + 1`. -/
lemma tie_le {K n : ℕ} (hK : 1 ≤ K) (hn : 2 * K ≤ n + 1) :
    V (K + 1) (n + 1) + t n (K + 1) ≤ V K (n + 1) := by
  have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : 2 * (K : ℝ) ≤ n + 1 := by exact_mod_cast hn
  have h3 := t_pos n K
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : V K (n + 1) - (V (K + 1) (n + 1) + t n (K + 1)) =
      t n K * (((n : ℝ) + 1) * ((n : ℝ) + K + 2) * (K + 1)
        - (((n : ℝ) + 1) + ((n : ℝ) + K + 2) * (K + 1)) * K)
        / (((n : ℝ) + K + 1) * ((n : ℝ) + K + 2) * (K + 1) * K) := by
    rw [V_shift, V_succ_shift, t_succ]; field_simp
  have hp : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) + K + 2) * (K + 1)
        - (((n : ℝ) + 1) + ((n : ℝ) + K + 2) * (K + 1)) * K := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1 - 2 * K)
      (by linarith : (0 : ℝ) ≤ (n : ℝ) + K + 2)) (by linarith : (0 : ℝ) ≤ (K : ℝ) + 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ K) (by positivity : (0 : ℝ) ≤ (n : ℝ) * K + K * K + 3 * K + 1)]
  have : 0 ≤ V K (n + 1) - (V (K + 1) (n + 1) + t n (K + 1)) := by
    rw [e]; apply div_nonneg (mul_nonneg h3.le hp); positivity
  linarith

/- ### The levelled greedy -/

/-- The admissible choices at `n` from state `(K, r)`: `j ≥ K + 1`, the remainder stays positive,
and it does not land exactly on the next level's tail (the tie rule). -/
def Good (n K : ℕ) (r : ℝ) (j : ℕ) : Prop :=
  K + 1 ≤ j ∧ t n j < r ∧ r - t n j ≠ V (K + 1) (n + 1)

lemma exists_good {n : ℕ} (hn : 1 ≤ n) (K : ℕ) {r : ℝ} (hr : 0 < r) : ∃ j, Good n K r j := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 : t n (j + K + 1) < r := by
    refine lt_of_le_of_lt ((t_le_half_pow hn _).trans ?_) hj
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : t n (j + K + 1 + 1) < r := (t_succ_le n _).trans_lt h1
  by_cases ht : r - t n (j + K + 1) = V (K + 1) (n + 1)
  · refine ⟨j + K + 1 + 1, by omega, h2, ?_⟩
    intro h
    have := t_succ_lt hn (j + K + 1)
    linarith
  · exact ⟨j + K + 1, by omega, h1, ht⟩

open Classical in
/-- The greedy choice: the least admissible `j`. -/
noncomputable def pick (n K : ℕ) (r : ℝ) : ℕ :=
  if h : ∃ j, Good n K r j then Nat.find h else 0

lemma pick_spec {n K : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : 0 < r) :
    Good n K r (pick n K r) ∧ ∀ i < pick n K r, ¬ Good n K r i := by
  classical
  have h := exists_good hn K hr
  have e : pick n K r = Nat.find h := by unfold pick; rw [dif_pos h]
  rw [e]
  exact ⟨Nat.find_spec h, fun i hi => Nat.find_min h hi⟩

lemma pick_eq {n K : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : 0 < r) {j : ℕ} (hj : Good n K r j)
    (hmin : ∀ i < j, ¬ Good n K r i) : pick n K r = j := by
  obtain ⟨h1, h2⟩ := pick_spec (K := K) hn hr
  rcases lt_trichotomy (pick n K r) j with h | h | h
  · exact absurd h1 (hmin _ h)
  · exact h
  · exact absurd hj (h2 _ h)

/-- One step of the greedy: the new level and the new remainder. -/
noncomputable def step (n : ℕ) (s : ℕ × ℝ) : ℕ × ℝ :=
  (if s.2 - t n (pick n s.1 s.2) < V (s.1 + 1) (n + 1) ∧ 4 * (s.1 + 1) ^ 2 ≤ n then s.1 + 1
    else s.1, s.2 - t n (pick n s.1 s.2))

/-- The invariant at `n` for the state `(K, r)`. -/
def Inv (n : ℕ) (s : ℕ × ℝ) : Prop := 1 ≤ s.1 ∧ 4 * s.1 ^ 2 ≤ n ∧ 0 < s.2 ∧ s.2 < V s.1 n

lemma Inv.one_le_n {n : ℕ} {s : ℕ × ℝ} (h : Inv n s) : 1 ≤ n := by
  obtain ⟨hK, hn, -, -⟩ := h
  nlinarith

/-- The remainder after the greedy choice is positive and below the level-`K` tail at `n + 1`. -/
lemma remainder_bounds {n K : ℕ} {r : ℝ} (h : Inv n (K, r)) :
    0 < r - t n (pick n K r) ∧ r - t n (pick n K r) < V K (n + 1) := by
  have hn1 := h.one_le_n
  obtain ⟨hK, hn, hr0, hrV⟩ := h
  simp only at hK hn hr0 hrV
  obtain ⟨⟨hj1, hj2, -⟩, hmin⟩ := pick_spec (K := K) hn1 hr0
  refine ⟨by linarith, ?_⟩
  have hKn : 2 * K ≤ n + 1 := by nlinarith
  have htp := t_pos n (pick n K r)
  rcases Nat.eq_or_lt_of_le hj1 with he | hlt
  · rw [← he]
    have := V_step hK n
    linarith
  · have hi := hmin (pick n K r - 1) (by omega)
    have hKi : K + 1 ≤ pick n K r - 1 := by omega
    simp only [Good, not_and, not_not] at hi
    by_cases hc : t n (pick n K r - 1) < r
    · have htie := hi hKi hc
      have h1 := t_anti n hKi
      have h2 := tie_le hK hKn
      linarith
    · replace hc := not_lt.mp hc
      have h1 := t_anti n hKi
      have h2 := t_le_V_succ hK (by omega : K ≤ n + 1)
      linarith

lemma inv_step {n : ℕ} {s : ℕ × ℝ} (h : Inv n s) : Inv (n + 1) (step n s) := by
  obtain ⟨K, r⟩ := s
  obtain ⟨h0, h1⟩ := remainder_bounds h
  obtain ⟨hK, hn, -, -⟩ := h
  simp only at hK hn
  unfold step
  simp only
  split_ifs with hc
  · refine ⟨?_, ?_, h0, hc.1⟩ <;> dsimp only <;> omega
  · refine ⟨hK, ?_, h0, h1⟩; dsimp only; omega

/-- The states: `(1, 1/10)` up to `n = 4`, then the greedy. -/
noncomputable def S : ℕ → ℕ × ℝ
  | 0 => (1, 1 / 10)
  | n + 1 => if 4 ≤ n then step n (S n) else S n

lemma S_le {n : ℕ} (h : n ≤ 4) : S n = (1, 1 / 10) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S, if_neg (by omega), ih (by omega)]

lemma S_succ {n : ℕ} (h : 4 ≤ n) : S (n + 1) = step n (S n) := by
  rw [S, if_pos h]

lemma inv_S {n : ℕ} (h : 4 ≤ n) : Inv n (S n) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [S_le le_rfl]
    refine ⟨le_rfl, by norm_num, by norm_num, ?_⟩
    simp only [V, t_one]
    norm_num
  | succ n hn ih => rw [S_succ hn]; exact inv_step ih

/- ### The level cannot stay the same forever -/

/-- How much a pick of `K + 1` (instead of `K + 2`) lowers `r - V (K+1) n`. -/
noncomputable def a (K n : ℕ) : ℝ := t n (K + 1) - t n (K + 1 + 1)

/-- A pick of `K + 1` keeps the remainder positive iff `r - V (K+1) n > b K n`. -/
noncomputable def b (K n : ℕ) : ℝ := t n (K + 1) - V (K + 1) n

lemma b_lt_a (K n : ℕ) : b K n < a K n := by
  have h1 := V_step (K := K + 1) (by omega) n
  have h2 := V_pos (K := K + 1) (by omega) (n + 1)
  unfold a b
  linarith

lemma a_sub (K n : ℕ) : a K n - a K (n + 1) = t n K * ((n : ℝ) * (K + 1) + (K + 1) ^ 2 + K) /
    (((n : ℝ) + K + 1) * ((n : ℝ) + K + 2) * ((n : ℝ) + K + 3)) := by
  simp only [a, t_succ, t_shift]
  push_cast
  field_simp
  ring

lemma b_two (K n : ℕ) : b K (n + 1 + 1) = t n K * ((n : ℝ) + 1) * ((n : ℝ) + 2) * K /
    (((n : ℝ) + K + 1) * ((n : ℝ) + K + 2) * ((n : ℝ) + K + 3) * (K + 1)) := by
  simp only [b, V, t_succ, t_shift]
  push_cast
  field_simp
  ring

lemma a_b_succ (K n : ℕ) : a K (n + 1) - b K n =
    t n K * ((n : ℝ) + 2 - (K + 1) ^ 2) / (((n : ℝ) + K + 1) * ((n : ℝ) + K + 3) * (K + 1)) := by
  simp only [a, b, V, t_succ, t_shift]
  push_cast
  field_simp
  ring

lemma a_succ_lt (K n : ℕ) : a K (n + 1) < a K n := by
  have h := a_sub K n
  have : 0 < t n K * ((n : ℝ) * (K + 1) + (K + 1) ^ 2 + K) /
      (((n : ℝ) + K + 1) * ((n : ℝ) + K + 2) * ((n : ℝ) + K + 3)) := by
    have := t_pos n K; positivity
  linarith

lemma a_sub_le_b {K n : ℕ} (hK : 1 ≤ K) (hn : 4 * (K + 1) ^ 2 ≤ n) :
    a K n - a K (n + 1) ≤ b K (n + 1 + 1) := by
  rw [a_sub, b_two]
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm : 4 * ((K : ℝ) + 1) ^ 2 ≤ n := by exact_mod_cast hn
  have ht := t_pos n K
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : ((n : ℝ) * (K + 1) + (K + 1) ^ 2 + K) * (K + 1) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) * K := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K) hn0)
      (by linarith : (0 : ℝ) ≤ n - 4 * ((K : ℝ) + 1) ^ 2),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K - 1) (sq_nonneg ((K : ℝ) + 1))) hn0,
      mul_nonneg (sq_nonneg ((K : ℝ) + 1)) (by linarith : (0 : ℝ) ≤ n - 4 * ((K : ℝ) + 1) ^ 2)]
  have hpos : 0 ≤ t n K * (((n : ℝ) + K + 1) * ((n : ℝ) + K + 2) * ((n : ℝ) + K + 3)) := by
    positivity
  calc t n K * ((n : ℝ) * (K + 1) + (K + 1) ^ 2 + K) *
        (((n : ℝ) + K + 1) * ((n : ℝ) + K + 2) * ((n : ℝ) + K + 3) * (K + 1))
      = (t n K * (((n : ℝ) + K + 1) * ((n : ℝ) + K + 2) * ((n : ℝ) + K + 3))) *
        (((n : ℝ) * (K + 1) + (K + 1) ^ 2 + K) * (K + 1)) := by ring
    _ ≤ (t n K * (((n : ℝ) + K + 1) * ((n : ℝ) + K + 2) * ((n : ℝ) + K + 3))) *
        (((n : ℝ) + 1) * ((n : ℝ) + 2) * K) := mul_le_mul_of_nonneg_left key hpos
    _ = t n K * ((n : ℝ) + 1) * ((n : ℝ) + 2) * K *
        (((n : ℝ) + K + 1) * ((n : ℝ) + K + 2) * ((n : ℝ) + K + 3)) := by ring

lemma b_lt_a_succ {K n : ℕ} (hn : 4 * (K + 1) ^ 2 ≤ n) : b K n < a K (n + 1) := by
  have h := a_b_succ K n
  have hm : 4 * ((K : ℝ) + 1) ^ 2 ≤ n := by exact_mod_cast hn
  have : 0 < t n K * ((n : ℝ) + 2 - (K + 1) ^ 2) /
      (((n : ℝ) + K + 1) * ((n : ℝ) + K + 3) * (K + 1)) := by
    have := t_pos n K
    have : 0 < (n : ℝ) + 2 - (K + 1) ^ 2 := by nlinarith [sq_nonneg ((K : ℝ) + 1)]
    positivity
  linarith

lemma b_le (K n : ℕ) : b K n ≤ 1 / ((n : ℝ) + 1) := by
  have h1 := V_pos (K := K + 1) (by omega) n
  have h2 := t_anti n (by omega : 1 ≤ K + 1)
  rw [t_one] at h2
  unfold b
  linarith

/-- The core of the progress argument: `D n = r n - V (K+1) n` cannot stay positive while it
moves by the greedy rule. -/
lemma stuck_false {K n₂ : ℕ} (hK : 1 ≤ K) (hn₂ : 4 * (K + 1) ^ 2 ≤ n₂) (r D : ℕ → ℝ)
    (hDr : ∀ n, D n = r n - V (K + 1) n)
    (hpos : ∀ n ≥ n₂, 0 < D n)
    (hstep : ∀ n ≥ n₂, D (n + 1) = if b K n < D n ∧ D n ≠ a K n then D n - a K n else D n)
    (hr : ∀ n ≥ n₂, 0 < r n ∧ r n < V K n) : False := by
  -- (1) some step is not a pick of `K + 1`
  have h1 : ∃ m ≥ n₂, ¬ (b K m < D m ∧ D m ≠ a K m) := by
    by_contra hall0
    have hall : ∀ m ≥ n₂, b K m < D m ∧ D m ≠ a K m := fun m hm => by
      by_contra h; exact hall0 ⟨m, hm, h⟩
    have hc : ∀ k, r (n₂ + k) - V K (n₂ + k) = r n₂ - V K n₂ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hs := hstep (n₂ + k) (by omega)
        rw [if_pos (hall (n₂ + k) (by omega))] at hs
        rw [hDr, hDr] at hs
        have e1 := V_step hK (n₂ + k)
        have e2 := V_step (by omega : 1 ≤ K + 1) (n₂ + k)
        unfold a at hs
        rw [show n₂ + (k + 1) = n₂ + k + 1 by ring, ← ih]
        linarith
    have hc0 : 0 < V K n₂ - r n₂ := by linarith [(hr n₂ le_rfl).2]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (V K n₂ - r n₂))
    have hNc : 1 < (N : ℝ) * (V K n₂ - r n₂) := by rwa [div_lt_iff₀ hc0] at hN
    have e := hc N
    have hb := V_le_t_one hK (n₂ + N)
    have hp := (hr (n₂ + N) (by omega)).1
    push_cast at hb
    have hn0 : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg n₂
    have : 1 / ((n₂ : ℝ) + N + 1) < V K n₂ - r n₂ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  -- (2)–(3) some `m₁ ≥ n₂` has `0 < D m₁ ≤ b K m₁`
  have h2 : ∃ m₁ ≥ n₂, D m₁ ≤ b K m₁ := by
    obtain ⟨m, hm, hnp⟩ := h1
    rw [not_and_or, not_lt, not_not] at hnp
    rcases hnp with hle | heq
    · exact ⟨m, hm, hle⟩
    · have s1 := hstep m hm
      rw [if_neg (by rintro ⟨-, h⟩; exact h heq)] at s1
      have s2 := hstep (m + 1) (by omega)
      have hlt := a_succ_lt K m
      have hba := b_lt_a K (m + 1)
      rw [if_pos ⟨by rw [s1, heq]; linarith, by rw [s1, heq]; exact ne_of_gt hlt⟩] at s2
      refine ⟨m + 1 + 1, by omega, ?_⟩
      rw [s2, s1, heq]
      exact a_sub_le_b hK (by omega)
  -- (4) wait until `b K k < D m₁`; then the pick at `k` makes `D` negative
  obtain ⟨m₁, hm₁, hle⟩ := h2
  have hd := hpos m₁ hm₁
  have hex : ∃ k, m₁ ≤ k ∧ b K k < D m₁ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / D m₁)
    refine ⟨m₁ + N, by omega, lt_of_le_of_lt (b_le K _) ?_⟩
    have hNc : 1 < (N : ℝ) * D m₁ := by rwa [div_lt_iff₀ hd] at hN
    push_cast
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg m₁ : (0 : ℝ) ≤ m₁)]
  classical
  set k := Nat.find hex with hk
  have hkP := Nat.find_spec hex
  have hkmin : ∀ i < k, ¬ (m₁ ≤ i ∧ b K i < D m₁) := fun i hi => Nat.find_min hex hi
  have hk1 : m₁ < k := by
    rcases Nat.eq_or_lt_of_le hkP.1 with h | h
    · rw [← h] at hkP; linarith [hkP.2]
    · exact h
  have hconst : ∀ i, m₁ ≤ i → i ≤ k → D i = D m₁ := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rfl
    | succ i hi ih =>
      intro hik
      have hDi := ih (by omega)
      have hbi : D m₁ ≤ b K i := by
        have := hkmin i (by omega)
        simp only [not_and, not_lt] at this
        exact this hi
      have s := hstep i (by omega)
      rw [if_neg (by rintro ⟨h, -⟩; linarith)] at s
      rw [s, hDi]
  have hDk := hconst k hkP.1 le_rfl
  have hprev : D m₁ ≤ b K (k - 1) := by
    have := hkmin (k - 1) (by omega)
    simp only [not_and, not_lt] at this
    exact this (by omega)
  have hba := b_lt_a_succ (K := K) (n := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hba
  have s := hstep k (by omega)
  rw [if_pos ⟨by rw [hDk]; exact hkP.2, by rw [hDk]; exact ne_of_lt (by linarith)⟩] at s
  have := hpos (k + 1) (by omega)
  rw [s, hDk] at this
  linarith

/- ### The states along the greedy -/

lemma S_fst {n : ℕ} (h : 4 ≤ n) : (S (n + 1)).1 =
    if (S n).2 - t n (pick n (S n).1 (S n).2) < V ((S n).1 + 1) (n + 1) ∧
      4 * ((S n).1 + 1) ^ 2 ≤ n then (S n).1 + 1 else (S n).1 := by
  rw [S_succ h]; rfl

lemma S_snd {n : ℕ} (h : 4 ≤ n) : (S (n + 1)).2 = (S n).2 - t n (pick n (S n).1 (S n).2) := by
  rw [S_succ h]; rfl

lemma level_le_succ {n : ℕ} (h : 4 ≤ n) : (S n).1 ≤ (S (n + 1)).1 := by
  rw [S_fst h]; split_ifs <;> omega

lemma level_mono {n m : ℕ} (h : 4 ≤ n) (hm : n ≤ m) : (S n).1 ≤ (S m).1 := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (level_le_succ (by omega))

lemma progress {n₁ : ℕ} (h : 4 ≤ n₁) : ∃ n ≥ n₁, (S n₁).1 < (S n).1 := by
  by_contra hcon
  have hle : ∀ n ≥ n₁, (S n).1 ≤ (S n₁).1 := fun n hn => not_lt.mp fun h' => hcon ⟨n, hn, h'⟩
  set K := (S n₁).1 with hKdef
  have hKeq : ∀ n ≥ n₁, (S n).1 = K := fun n hn => le_antisymm (hle n hn) (level_mono h hn)
  have hK : 1 ≤ K := (inv_S h).1
  set n₂ := n₁ + 4 * (K + 1) ^ 2 + 1 with hn₂
  have hInvK : ∀ n ≥ n₁, Inv n (K, (S n).2) := fun n hn => by
    rw [← hKeq n hn]; exact inv_S (by omega)
  -- facts about the step at every `n ≥ n₂ - 1`
  have hup : ∀ n, n₁ + 4 * (K + 1) ^ 2 ≤ n →
      V (K + 1) (n + 1) < (S (n + 1)).2 := by
    intro n hn
    have e1 := S_fst (n := n) (by omega)
    rw [hKeq n (by omega), hKeq (n + 1) (by omega)] at e1
    have hc : ¬ ((S n).2 - t n (pick n K (S n).2) < V (K + 1) (n + 1) ∧
        4 * (K + 1) ^ 2 ≤ n) := by
      intro hc; rw [if_pos hc] at e1; omega
    have e2 := S_snd (n := n) (by omega)
    rw [hKeq n (by omega)] at e2
    have hinv := hInvK n (by omega)
    obtain ⟨-, -, hne⟩ := (pick_spec (K := K) (r := (S n).2) hinv.one_le_n hinv.2.2.1).1
    rw [e2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd ⟨hlt, by omega⟩ hc
    · exact hgt
  have hpos : ∀ n ≥ n₂, 0 < (S n).2 - V (K + 1) n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := hup m (by omega)
    linarith
  have hr : ∀ n ≥ n₂, 0 < (S n).2 ∧ (S n).2 < V K n := by
    intro n hn
    have hinv := hInvK n (by omega)
    exact ⟨hinv.2.2.1, hinv.2.2.2⟩
  apply stuck_false hK (by omega : 4 * (K + 1) ^ 2 ≤ n₂) (fun n => (S n).2)
    (fun n => (S n).2 - V (K + 1) n) (fun n => rfl) hpos _ hr
  intro n hn
  have hinv := hInvK n (by omega)
  have hn1 := hinv.one_le_n
  have hr0 : 0 < (S n).2 := hinv.2.2.1
  have hD := hpos n hn
  have e2 := S_snd (n := n) (by omega)
  rw [hKeq n (by omega)] at e2
  have hV1 := V_step (K := K + 1) (by omega) n
  have hV2 := V_pos (K := K + 1) (by omega) (n + 1)
  split_ifs with hc
  · -- the pick is `K + 1`
    have hg : Good n K (S n).2 (K + 1) := by
      refine ⟨le_rfl, ?_, ?_⟩
      · unfold b at hc; linarith [hc.1]
      · intro h'; apply hc.2; unfold a; linarith
    have hp := pick_eq hn1 hr0 hg (fun i hi hgi => by have := hgi.1; omega)
    rw [e2, hp]; unfold a; linarith
  · -- the pick is `K + 2`
    have hg : Good n K (S n).2 (K + 1 + 1) := by
      refine ⟨by omega, by linarith, ?_⟩
      intro h'; linarith
    have hp := pick_eq hn1 hr0 hg (fun i hi hgi => by
      have h1 := hgi.1
      obtain rfl : i = K + 1 := by omega
      apply hc
      refine ⟨by unfold b; linarith [hgi.2.1], fun h' => hgi.2.2 ?_⟩
      unfold a at h'; linarith)
    rw [e2, hp]; linarith

lemma level_unbounded (B : ℕ) : ∃ n ≥ 4, B ≤ (S n).1 := by
  induction B with
  | zero => exact ⟨4, le_rfl, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨n, hn, hB⟩ := ih
    obtain ⟨m, hm, hlt⟩ := progress hn
    exact ⟨m, by omega, by omega⟩

/-- The function: `0` below `4`, then the greedy choices. -/
noncomputable def f (m : ℕ) : ℕ := if 4 ≤ m then pick m (S m).1 (S m).2 else 0

lemma f_ge {m : ℕ} (h : 4 ≤ m) : (S m).1 + 1 ≤ f m := by
  have hinv := inv_S h
  rw [f, if_pos h]
  exact (pick_spec hinv.one_le_n hinv.2.2.1).1.1

lemma f_tendsto : Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨n, hn, hB⟩ := level_unbounded B
  filter_upwards [eventually_ge_atTop n] with m hm
  have := level_mono hn hm
  have := f_ge (m := m) (by omega)
  omega

lemma partial_sum {N : ℕ} (h : 3 ≤ N) :
    ∑ i ∈ range N, t (i + 1) (f (i + 1)) = 3 + 1 / 10 - (S (N + 1)).2 := by
  induction N, h using Nat.le_induction with
  | base =>
    have h1 : f 1 = 0 := by rw [f, if_neg (by omega)]
    have h2 : f 2 = 0 := by rw [f, if_neg (by omega)]
    have h3 : f 3 = 0 := by rw [f, if_neg (by omega)]
    simp only [sum_range_succ, sum_range_zero, h1, h2, h3, t_zero, S_le (le_refl 4)]
    norm_num
  | succ N hN ih =>
    rw [sum_range_succ, ih, S_snd (n := N + 1) (by omega), f, if_pos (by omega)]
    ring

lemma remainder_tendsto : Tendsto (fun n => (S n).2) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact (inv_S hn).2.2.1.le
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hinv := inv_S hn
    exact hinv.2.2.2.le.trans (V_le_t_one hinv.1 n)

lemma hasSum_f : HasSum (fun n : ℕ => (∏ i ∈ Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹)
    (31 / 10) := by
  have e : (fun n : ℕ => (∏ i ∈ Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹) =
      fun n => t (n + 1) (f (n + 1)) := rfl
  rw [e, hasSum_iff_tendsto_nat_of_nonneg (fun n => (t_pos _ _).le)]
  have hlim : Tendsto (fun N : ℕ => 3 + 1 / 10 - (S (N + 1)).2) atTop (𝓝 (31 / 10)) := by
    have := (remainder_tendsto.comp (tendsto_add_atTop_nat 1)).const_sub (3 + 1 / 10 : ℝ)
    rwa [show (3 + 1 / 10 - 0 : ℝ) = 31 / 10 by norm_num] at this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  exact (partial_sum hN).symm

/-- Erdős #270 (FC `erdos_270`): some `f → ∞` makes the series rational (here `31/10`). -/
theorem rational : type_of% @_root_.Erdos270.erdos_270 := by
  intro h
  have hs : Erdos270.series f = 31 / 10 := hasSum_f.tsum_eq
  have hirr := h f f_tendsto
  rw [hs] at hirr
  exact hirr ⟨31 / 10, by push_cast; norm_num⟩

end ErdosSwarm.Erdos270Rational
