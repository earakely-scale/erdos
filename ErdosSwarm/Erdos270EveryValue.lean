import ErdosSwarm.Erdos270Rational

/-!
# Erdős #270, every value: each `α > 0` is `∑ 1/((n+1)⋯(n+f(n)))` for some `f → ∞`

This reuses the levelled greedy of `ErdosSwarm.Erdos270Rational` (`t`, `V`, `pick`, `step`,
`Inv`, `stuck_false`), started from any state `(1, r₀)` at any `n₀` with `Inv n₀ (1, r₀)`,
i.e. `n₀ ≥ 4` and `0 < r₀ < 1/(n₀+1)`. The greedy tail from `n₀` then sums to `r₀`.

The prefix `m = 1, …, N` uses `f m = L` for `m ≤ 3` and `f m = 1` (harmonic terms) after that.
Its sum `Q L N` passes `α` in steps of `1/(N+2)`, so the last `N` with `Q L N < α` has
`α - 1/(N+2) ≤ Q L N`. On equality (a tie), moving `L` to `L + 1` lowers the prefix by less
than `1/(N+3)`, and `N + 1` works instead. The tail from `n₀ = N + 1` covers `r₀ = α - Q L N`.
-/

open Filter Finset Topology

namespace ErdosSwarm.Erdos270EveryValue

open ErdosSwarm.Erdos270Rational

/- ### The greedy started from `(1, r₀)` at `n₀` -/

/-- The states: `(1, r₀)` up to `n₀`, then the greedy. -/
noncomputable def S (n₀ : ℕ) (r₀ : ℝ) : ℕ → ℕ × ℝ
  | 0 => (1, r₀)
  | n + 1 => if n₀ ≤ n then step n (S n₀ r₀ n) else S n₀ r₀ n

section Tail

variable {n₀ : ℕ} {r₀ : ℝ}

lemma S_le {n : ℕ} (h : n ≤ n₀) : S n₀ r₀ n = (1, r₀) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S, if_neg (by omega), ih (by omega)]

lemma S_succ {n : ℕ} (h : n₀ ≤ n) : S n₀ r₀ (n + 1) = step n (S n₀ r₀ n) := by
  rw [S, if_pos h]

lemma inv_S (h₀ : Inv n₀ (1, r₀)) {n : ℕ} (h : n₀ ≤ n) : Inv n (S n₀ r₀ n) := by
  induction n, h using Nat.le_induction with
  | base => rw [S_le le_rfl]; exact h₀
  | succ n hn ih => rw [S_succ hn]; exact inv_step ih

lemma S_fst {n : ℕ} (h : n₀ ≤ n) : (S n₀ r₀ (n + 1)).1 =
    if (S n₀ r₀ n).2 - t n (pick n (S n₀ r₀ n).1 (S n₀ r₀ n).2) <
        V ((S n₀ r₀ n).1 + 1) (n + 1) ∧
      4 * ((S n₀ r₀ n).1 + 1) ^ 2 ≤ n then (S n₀ r₀ n).1 + 1 else (S n₀ r₀ n).1 := by
  rw [S_succ h]; rfl

lemma S_snd {n : ℕ} (h : n₀ ≤ n) :
    (S n₀ r₀ (n + 1)).2 = (S n₀ r₀ n).2 - t n (pick n (S n₀ r₀ n).1 (S n₀ r₀ n).2) := by
  rw [S_succ h]; rfl

lemma level_le_succ {n : ℕ} (h : n₀ ≤ n) : (S n₀ r₀ n).1 ≤ (S n₀ r₀ (n + 1)).1 := by
  rw [S_fst h]; split_ifs <;> omega

lemma level_mono {n m : ℕ} (h : n₀ ≤ n) (hm : n ≤ m) : (S n₀ r₀ n).1 ≤ (S n₀ r₀ m).1 := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (level_le_succ (by omega))

lemma progress (h₀ : Inv n₀ (1, r₀)) {n₁ : ℕ} (h : n₀ ≤ n₁) :
    ∃ n ≥ n₁, (S n₀ r₀ n₁).1 < (S n₀ r₀ n).1 := by
  by_contra hcon
  have hle : ∀ n ≥ n₁, (S n₀ r₀ n).1 ≤ (S n₀ r₀ n₁).1 :=
    fun n hn => not_lt.mp fun h' => hcon ⟨n, hn, h'⟩
  set K := (S n₀ r₀ n₁).1 with hKdef
  have hKeq : ∀ n ≥ n₁, (S n₀ r₀ n).1 = K :=
    fun n hn => le_antisymm (hle n hn) (level_mono h hn)
  have hK : 1 ≤ K := (inv_S h₀ h).1
  set n₂ := n₁ + 4 * (K + 1) ^ 2 + 1 with hn₂
  have hInvK : ∀ n ≥ n₁, Inv n (K, (S n₀ r₀ n).2) := fun n hn => by
    rw [← hKeq n hn]; exact inv_S h₀ (by omega)
  have hup : ∀ n, n₁ + 4 * (K + 1) ^ 2 ≤ n →
      V (K + 1) (n + 1) < (S n₀ r₀ (n + 1)).2 := by
    intro n hn
    have e1 := S_fst (r₀ := r₀) (n := n) (by omega : n₀ ≤ n)
    rw [hKeq n (by omega), hKeq (n + 1) (by omega)] at e1
    have hc : ¬ ((S n₀ r₀ n).2 - t n (pick n K (S n₀ r₀ n).2) < V (K + 1) (n + 1) ∧
        4 * (K + 1) ^ 2 ≤ n) := by
      intro hc; rw [if_pos hc] at e1; omega
    have e2 := S_snd (r₀ := r₀) (n := n) (by omega : n₀ ≤ n)
    rw [hKeq n (by omega)] at e2
    have hinv := hInvK n (by omega)
    obtain ⟨-, -, hne⟩ :=
      (pick_spec (K := K) (r := (S n₀ r₀ n).2) hinv.one_le_n hinv.2.2.1).1
    rw [e2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd ⟨hlt, by omega⟩ hc
    · exact hgt
  have hpos : ∀ n ≥ n₂, 0 < (S n₀ r₀ n).2 - V (K + 1) n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := hup m (by omega)
    linarith
  have hr : ∀ n ≥ n₂, 0 < (S n₀ r₀ n).2 ∧ (S n₀ r₀ n).2 < V K n := by
    intro n hn
    have hinv := hInvK n (by omega)
    exact ⟨hinv.2.2.1, hinv.2.2.2⟩
  apply stuck_false hK (by omega : 4 * (K + 1) ^ 2 ≤ n₂) (fun n => (S n₀ r₀ n).2)
    (fun n => (S n₀ r₀ n).2 - V (K + 1) n) (fun n => rfl) hpos _ hr
  intro n hn
  have hinv := hInvK n (by omega)
  have hn1 := hinv.one_le_n
  have hr0 : 0 < (S n₀ r₀ n).2 := hinv.2.2.1
  have hD := hpos n hn
  have e2 := S_snd (r₀ := r₀) (n := n) (by omega : n₀ ≤ n)
  rw [hKeq n (by omega)] at e2
  have hV1 := V_step (K := K + 1) (by omega) n
  have hV2 := V_pos (K := K + 1) (by omega) (n + 1)
  split_ifs with hc
  · -- the pick is `K + 1`
    have hg : Good n K (S n₀ r₀ n).2 (K + 1) := by
      refine ⟨le_rfl, ?_, ?_⟩
      · unfold b at hc; linarith [hc.1]
      · intro h'; apply hc.2; unfold a; linarith
    have hp := pick_eq hn1 hr0 hg (fun i hi hgi => by have := hgi.1; omega)
    rw [e2, hp]; unfold a; linarith
  · -- the pick is `K + 2`
    have hg : Good n K (S n₀ r₀ n).2 (K + 1 + 1) := by
      refine ⟨by omega, by linarith, ?_⟩
      intro h'; linarith
    have hp := pick_eq hn1 hr0 hg (fun i hi hgi => by
      have h1 := hgi.1
      obtain rfl : i = K + 1 := by omega
      apply hc
      refine ⟨by unfold b; linarith [hgi.2.1], fun h' => hgi.2.2 ?_⟩
      unfold a at h'; linarith)
    rw [e2, hp]; linarith

lemma level_unbounded (h₀ : Inv n₀ (1, r₀)) (B : ℕ) : ∃ n ≥ n₀, B ≤ (S n₀ r₀ n).1 := by
  induction B with
  | zero => exact ⟨n₀, le_rfl, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨n, hn, hB⟩ := ih
    obtain ⟨m, hm, hlt⟩ := progress h₀ hn
    exact ⟨m, by omega, by omega⟩

/-- The greedy choices from `n₀` on. -/
noncomputable def g (n₀ : ℕ) (r₀ : ℝ) (m : ℕ) : ℕ := pick m (S n₀ r₀ m).1 (S n₀ r₀ m).2

lemma g_ge (h₀ : Inv n₀ (1, r₀)) {m : ℕ} (h : n₀ ≤ m) : (S n₀ r₀ m).1 + 1 ≤ g n₀ r₀ m := by
  have hinv := inv_S h₀ h
  exact (pick_spec hinv.one_le_n hinv.2.2.1).1.1

lemma tail_sum (N : ℕ) :
    ∑ i ∈ range N, t (n₀ + i) (g n₀ r₀ (n₀ + i)) = r₀ - (S n₀ r₀ (n₀ + N)).2 := by
  induction N with
  | zero => simp [S_le (r₀ := r₀) (le_refl n₀)]
  | succ N ih =>
    rw [sum_range_succ, ih, ← add_assoc, S_snd (r₀ := r₀) (n := n₀ + N) (by omega), g]
    ring

lemma remainder_tendsto (h₀ : Inv n₀ (1, r₀)) :
    Tendsto (fun n => (S n₀ r₀ n).2) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (inv_S h₀ hn).2.2.1.le
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    have hinv := inv_S h₀ hn
    exact hinv.2.2.2.le.trans (V_le_t_one hinv.1 n)

/-- The greedy tail from `n₀` sums to `r₀`. -/
lemma hasSum_tail (h₀ : Inv n₀ (1, r₀)) :
    HasSum (fun i => t (n₀ + i) (g n₀ r₀ (n₀ + i))) r₀ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => (t_pos _ _).le)]
  have h := ((remainder_tendsto h₀).comp (tendsto_add_atTop_nat n₀)).const_sub r₀
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply, add_comm N n₀]
  exact (tail_sum N).symm

end Tail

/- ### The prefix -/

/-- The prefix sum over `m = 1, …, N` with `f m = L` for `m ≤ 3` and `f m = 1` after. -/
noncomputable def Q (L N : ℕ) : ℝ := ∑ i ∈ range N, t (i + 1) (if i + 1 < 4 then L else 1)

/-- The first three terms. -/
noncomputable def c (L : ℕ) : ℝ := t 1 L + t 2 L + t 3 L

lemma Q_three (L : ℕ) : Q L 3 = c L := by
  simp [Q, c, sum_range_succ]

lemma Q_succ (L : ℕ) {N : ℕ} (h : 3 ≤ N) : Q L (N + 1) = Q L N + 1 / ((N : ℝ) + 2) := by
  simp only [Q, sum_range_succ, if_neg (show ¬ N + 1 < 4 by omega), t_one]
  push_cast; ring

lemma Q_sub (L L' : ℕ) {N : ℕ} (h : 3 ≤ N) : Q L' N - Q L N = c L' - c L := by
  induction N, h using Nat.le_induction with
  | base => rw [Q_three, Q_three]
  | succ N hN ih => rw [Q_succ L' hN, Q_succ L hN]; linarith

lemma c_pos (L : ℕ) : 0 < c L := by
  unfold c; linarith [t_pos 1 L, t_pos 2 L, t_pos 3 L]

lemma c_succ_lt (L : ℕ) : c (L + 1) < c L := by
  unfold c
  linarith [t_succ_lt (n := 1) le_rfl L, t_succ_lt (n := 2) (by norm_num) L,
    t_succ_lt (n := 3) (by norm_num) L]

lemma c_le (L : ℕ) : c L ≤ 3 * (1 / 2 : ℝ) ^ L := by
  unfold c
  linarith [t_le_half_pow (n := 1) le_rfl L, t_le_half_pow (n := 2) (by norm_num) L,
    t_le_half_pow (n := 3) (by norm_num) L]

/-- With `L = 0` every term is at least the harmonic term `1/(i+2)`. -/
lemma Q_zero_unbounded (B : ℝ) : ∃ N ≥ 3, B ≤ Q 0 N := by
  obtain ⟨n, hn, h4⟩ := ((tendsto_atTop.1 Real.tendsto_sum_range_one_div_nat_succ_atTop
    (B + 1)).and (eventually_ge_atTop 4)).exists
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨k, by omega, ?_⟩
  rw [sum_range_succ'] at hn
  have hterm : ∀ i ∈ range k, 1 / (((i + 1 : ℕ) : ℝ) + 1) ≤
      t (i + 1) (if i + 1 < 4 then 0 else 1) := by
    intro i _
    have hp : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) + 1 := by positivity
    split_ifs
    · rw [t_zero, div_le_one hp]; push_cast; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    · rw [t_one]
  have := sum_le_sum hterm
  simp only [Nat.cast_zero, zero_add, div_one] at hn
  unfold Q
  linarith

/-- Some prefix lands strictly within `1/(N+2)` below `α`. -/
lemma exists_prefix {α : ℝ} (hα : 0 < α) :
    ∃ L N : ℕ, 3 ≤ N ∧ α - 1 / ((N : ℝ) + 2) < Q L N ∧ Q L N < α := by
  obtain ⟨N₁, hN₁, hQ₁⟩ := Q_zero_unbounded (α + 3)
  have hε : 0 < min α (1 / ((N₁ : ℝ) + 3)) := lt_min hα (by positivity)
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 3))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hcL : c L < min α (1 / ((N₁ : ℝ) + 3)) := by
    have := c_le L; linarith
  have hcα : c L < α := hcL.trans_le (min_le_left _ _)
  have hcN : c L < 1 / ((N₁ : ℝ) + 3) := hcL.trans_le (min_le_right _ _)
  have hQL : α ≤ Q L N₁ := by
    have := Q_sub 0 L hN₁
    have h0 : c 0 = 3 := by simp only [c, t_zero]; norm_num
    linarith [c_pos L]
  have hQ1 : α ≤ Q L (N₁ + 1) := by
    rw [Q_succ L hN₁]
    linarith [show (0 : ℝ) < 1 / ((N₁ : ℝ) + 2) by positivity]
  have hex : ∃ N, 3 ≤ N ∧ α ≤ Q L (N + 1) := ⟨N₁, hN₁, hQ1⟩
  classical
  obtain ⟨N, ⟨hN3, hNα⟩, hNmin⟩ : ∃ N, (3 ≤ N ∧ α ≤ Q L (N + 1)) ∧
      ∀ m < N, ¬ (3 ≤ m ∧ α ≤ Q L (m + 1)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hNle : N ≤ N₁ := by
    by_contra hc
    exact hNmin N₁ (by omega) ⟨hN₁, hQ1⟩
  have hQN : Q L N < α := by
    rcases Nat.eq_or_lt_of_le hN3 with h | h
    · rw [← h, Q_three]; exact hcα
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      have hm := hNmin m (by omega)
      simp only [not_and, not_le] at hm
      exact hm (by omega)
  rw [Q_succ L hN3] at hNα
  rcases lt_or_eq_of_le hNα with hlt | heq
  · exact ⟨L, N, hN3, by linarith, hQN⟩
  · have hd := Q_sub L (L + 1) (by omega : 3 ≤ N + 1)
    rw [Q_succ L hN3] at hd
    refine ⟨L + 1, N + 1, by omega, ?_, ?_⟩
    · have hcpos := c_pos (L + 1)
      have h1 : 1 / ((N₁ : ℝ) + 3) ≤ 1 / (((N + 1 : ℕ) : ℝ) + 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N : ℝ) ≤ N₁ := by exact_mod_cast hNle
        push_cast; linarith
      linarith
    · linarith [c_succ_lt L]

/-- Erdős #270, `variants.every_value` (Crmarić–Kovač): every `α > 0` is the sum of the series
for some `f → ∞`. -/
theorem every_value : type_of% @_root_.Erdos270.erdos_270.variants.every_value := by
  intro α hα
  obtain ⟨L, N, hN, hlo, hhi⟩ := exists_prefix hα
  set r₀ := α - Q L N with hr₀
  have h₀ : Inv (N + 1) (1, r₀) := by
    refine ⟨le_rfl, show 4 * 1 ^ 2 ≤ N + 1 by omega, ?_, ?_⟩
    · show 0 < r₀; linarith
    · show r₀ < V 1 (N + 1)
      simp only [V, t_one, Nat.cast_one, div_one]
      push_cast
      have : (N : ℝ) + 1 + 1 = N + 2 := by ring
      rw [this]; linarith
  let f : ℕ → ℕ := fun m => if N + 1 ≤ m then g (N + 1) r₀ m else if m < 4 then L else 1
  refine ⟨f, ?_, ?_⟩
  · refine tendsto_atTop.2 fun B => ?_
    obtain ⟨n, hn, hB⟩ := level_unbounded h₀ B
    filter_upwards [eventually_ge_atTop n] with m hm
    have h1 := level_mono (r₀ := r₀) hn hm
    have h2 := g_ge h₀ (m := m) (by omega)
    simp only [f, if_pos (show N + 1 ≤ m by omega)]
    omega
  · have e : (fun n : ℕ => (∏ i ∈ Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹) =
        fun n => t (n + 1) (f (n + 1)) := rfl
    rw [e, ← hasSum_nat_add_iff' N]
    have hpre : ∑ i ∈ range N, t (i + 1) (f (i + 1)) = Q L N := by
      unfold Q
      refine sum_congr rfl fun i hi => ?_
      have : ¬ N + 1 ≤ i + 1 := by simp only [mem_range] at hi; omega
      simp only [f, if_neg this]
    rw [hpre, ← hr₀]
    show HasSum (fun n => t (n + N + 1) (f (n + N + 1))) r₀
    have hfun : (fun n => t (n + N + 1) (f (n + N + 1))) =
        fun i => t (N + 1 + i) (g (N + 1) r₀ (N + 1 + i)) := by
      funext n
      have e2 : n + N + 1 = N + 1 + n := by ring
      simp only [e2, f, if_pos (Nat.le_add_right (N + 1) n)]
    rw [hfun]
    exact hasSum_tail h₀

end ErdosSwarm.Erdos270EveryValue
