import ErdosSwarm.Erdos530Marginal.Row
import ErdosSwarm.Erdos530Marginal.EndpointWeight
import ErdosSwarm.Erdos530Gap93.FinalRules
import ErdosSwarm.Erdos530Gap93.IncidencePacking
import ErdosSwarm.Erdos530Gap93.Width

/-!
# B: the terminal budget of the squared-marginal bound on Erdős #530

Every leaf of Gap93's final refinement at level `L = ⌈m^{1/8}⌉` of a container of at most
`24 m` sites has `TerminalPacking` with `(|U| + 2V + D)/M < ε²`, and record at most
`12·24/m^{1/8} · m` (brief B of `PLAN.md`; upper-push "Explicit finite rows").

Write `μ = m^{1/8} ≥ 2^64`, so `μ ≤ L ≤ 2μ`, `M = μ^16` and `|U| ≤ 24 μ^8`.
* The seed excess is at most `V = 2(|U| + 3Q₄)` (Gap93 `excess_le_quadruples`), and the final
  rules give `Q₄ ≤ 1024 |U| L³`.
* Gap93's `incidence_packing` at `K = 2`, `J = 32L² + 8L` (`reps`) and `H = μ^6 = m^{3/4}`
  discards at most `D = loss4(|U|, L, 2, J, H, P, Q₄)` incidences, with the progression count
  `P ≤ μ^13` from `progressions` at `n₀ = 24 m`.
* Then `|U| + 2V + D ≤ 145 μ^15`, so the ratio is at most `145/μ < 10⁻¹⁶`. The record bound of
  `final_rules` at `l = 0` gives `|F| ≤ 34 m / L ≤ 288 m / μ`.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds followT final_rules incidence_packing loss4
  recordFrac live_subset_of_mem_leavesT)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap96 (progCount)
open scoped Classical

noncomputable section

/-- B. The terminal budget at the final level `L = ⌈m^(1/8)⌉`: every leaf of Gap93's
final refinement of a `24 m` container has `TerminalPacking` with
`(|U| + 2V + D)/M < ε²` (upper-push "Explicit finite rows"; Gap93 `final_rules`,
`incidence_packing`). -/
def TerminalBudget : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 24 * m M →
    ∀ P ∈ Erdos530Gap93.leavesT C (Erdos530Gap93.Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
      ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
        ((P.live.card : ℝ) + 2 * V + D) / M < eps ^ 2 ∧
        (P.fixed.card : ℝ) ≤ 12 * 24 / m M ^ (1 / 8 : ℝ) * m M

namespace TerminalBudgetProof

/-- `μ = m^{1/8}`: `μ ≥ 2^64` and `μ^8 = m`. -/
theorem mu_facts {M : ℕ} (hm : LargeHost M) :
    (2 : ℝ) ^ 64 ≤ m M ^ (1 / 8 : ℝ) ∧ (m M ^ (1 / 8 : ℝ)) ^ 8 = m M := by
  have h8 : (m M ^ (1 / 8 : ℝ)) ^ 8 = m M := by
    rw [← Real.rpow_mul_natCast (Real.sqrt_nonneg _)]
    norm_num
  refine ⟨?_, h8⟩
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  rw [h8, ← pow_mul]
  exact hm

/-- `loss4` grows with the number of outsiders. -/
theorem loss4_mono {b n : ℝ} (hb : 0 ≤ b) (hbn : b ≤ n) (L : ℕ) {K J H : ℝ} (hJ : 0 ≤ J)
    (hH : 0 < H) {P Q : ℝ} (hX : 0 ≤ 1 + 300 * J + 2 * H) :
    loss4 b L K J H P Q ≤ loss4 n L K J H P Q := by
  unfold loss4
  have h2 : b ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hb hbn 2
  have h1 : 2 * K ^ 2 * b ^ 2 * J / H ≤ 2 * K ^ 2 * n ^ 2 * J / H := by
    apply div_le_div_of_nonneg_right _ hH.le
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * K ^ 2)
    nlinarith only [this, hJ]
  have h3 : b * L * (1 + 300 * J + 2 * H) ≤ n * L * (1 + 300 * J + 2 * H) := by
    apply mul_le_mul_of_nonneg_right _ hX
    exact mul_le_mul_of_nonneg_right hbn (Nat.cast_nonneg _)
  linarith only [h1, h3]

/-- The budget arithmetic: with `μ ≥ 2^64`, `μ ≤ L ≤ μ + 1`, `n ≤ 24 μ^8`, `Q ≤ 1024 n L³` and
`P² ≤ 39 (24 μ^8)³ L`, the terminal error is below `ε² M` with `M = μ^16`. -/
theorem budget_arith {x n Q P : ℝ} {L : ℕ} (hx : (2 : ℝ) ^ 64 ≤ x) (hL1 : x ≤ L)
    (hL2 : (L : ℝ) ≤ x + 1) (hn0 : 0 ≤ n) (hn : n ≤ 24 * x ^ 8)
    (hQ : Q ≤ 1024 * n * (L : ℝ) ^ 3) (hP0 : 0 ≤ P)
    (hP : P ^ 2 ≤ 39 * (24 * x ^ 8) ^ 3 * L) :
    (n + 2 * (2 * (n + 3 * Q)) +
        loss4 n L 2 (32 * (L : ℝ) ^ 2 + 8 * L) (x ^ 6) P Q) / (x ^ 8) ^ 2 < eps ^ 2 := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 < x := by linarith
  set l : ℝ := (L : ℝ) with hl
  have hl0 : 0 ≤ l := by linarith
  have hl2x : l ≤ 2 * x := by linarith
  -- J ≤ 144 x²
  set J := 32 * l ^ 2 + 8 * l with hJdef
  have hJ0 : 0 ≤ J := by positivity
  have hJ : J ≤ 144 * x ^ 2 := by nlinarith only [hl2x, hl0, hx1]
  -- powers of x
  have hp : ∀ k ≤ 14, x ^ k ≤ x ^ 14 := fun k hk => pow_le_pow_right₀ hx1 hk
  have h14 : (2 : ℝ) ^ 64 * x ^ 14 ≤ x ^ 15 := by
    rw [pow_succ x 14, mul_comm (x ^ 14) x]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  -- the four loss terms and the excess
  have t1 : 2 * 2 ^ 2 * n ^ 2 * J / x ^ 6 ≤ 663552 * x ^ 12 := by
    rw [div_le_iff₀ (by positivity)]
    have hn2 : n ^ 2 ≤ 576 * x ^ 16 := by nlinarith only [hn, hn0]
    have := mul_le_mul hn2 hJ hJ0 (by positivity)
    nlinarith only [this]
  have hx6 : 1 + 300 * J + 2 * x ^ 6 ≤ 3 * x ^ 6 := by
    have h2 : x ^ 2 * 2 ^ 64 ≤ x ^ 2 * x ^ 4 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (2 : ℝ) ^ 64 ≤ (2 ^ 64) ^ 4 := by norm_num
        _ ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    have h3 : (1 : ℝ) ≤ x ^ 2 := one_le_pow₀ hx1
    nlinarith only [h2, h3, hJ]
  have t2 : n * l * (1 + 300 * J + 2 * x ^ 6) ≤ 144 * x ^ 15 := by
    have hnl : n * l ≤ 24 * x ^ 8 * (2 * x) := mul_le_mul hn hl2x hl0 (by positivity)
    have := mul_le_mul hnl hx6 (by positivity) (by positivity)
    nlinarith only [this]
  have t3 : P ≤ x ^ 13 := by
    have hP' : P ^ 2 ≤ (x ^ 13) ^ 2 := by
      have hx25 : (1078272 : ℝ) * x ^ 25 ≤ x ^ 26 := by
        rw [pow_succ x 25, mul_comm (x ^ 25) x]
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hx) (by positivity)
      have : 39 * (24 * x ^ 8) ^ 3 * l ≤ 1078272 * x ^ 25 := by
        have := mul_le_mul_of_nonneg_left hl2x (by positivity : (0 : ℝ) ≤ 39 * (24 * x ^ 8) ^ 3)
        nlinarith only [this]
      nlinarith only [hP, this, hx25]
    exact (pow_le_pow_iff_left₀ hP0 (by positivity) two_ne_zero).mp hP'
  have hQ' : Q ≤ 196608 * x ^ 11 := by
    have hl3 : l ^ 3 ≤ 8 * x ^ 3 := by
      have := pow_le_pow_left₀ hl0 hl2x 3
      nlinarith only [this]
    have := mul_le_mul hn hl3 (by positivity) (by positivity)
    nlinarith only [this, hQ]
  have hlow : 663552 * x ^ 12 + 48 * x ^ 13 + 100 * (196608 * x ^ 11) +
      5 * (24 * x ^ 8) + 12 * (196608 * x ^ 11) ≤ x ^ 15 := by
    have := hp 12 (by norm_num); have := hp 13 (by norm_num); have := hp 11 (by norm_num)
    have := hp 8 (by norm_num)
    nlinarith only [h14, hp 12 (by norm_num), hp 13 (by norm_num), hp 11 (by norm_num),
      hp 8 (by norm_num)]
  have hnum : n + 2 * (2 * (n + 3 * Q)) + loss4 n L 2 J (x ^ 6) P Q ≤ 145 * x ^ 15 := by
    unfold loss4
    rw [← hl]
    nlinarith only [t1, t2, t3, hQ', hn, hlow]
  have hM : 0 < (x ^ 8) ^ 2 := by positivity
  rw [div_lt_iff₀ hM]
  calc _ ≤ 145 * x ^ 15 := hnum
    _ < eps ^ 2 * (x ^ 8) ^ 2 := by
      have h145 : 145 < eps ^ 2 * x := by
        have : eps ^ 2 * 2 ^ 64 ≤ eps ^ 2 * x := mul_le_mul_of_nonneg_left hx (by positivity)
        nlinarith only [this, show (145 : ℝ) < eps ^ 2 * 2 ^ 64 by norm_num [eps]]
      have hx15 : 0 < x ^ 15 := by positivity
      calc 145 * x ^ 15 < (eps ^ 2 * x) * x ^ 15 := mul_lt_mul_of_pos_right h145 hx15
        _ = eps ^ 2 * (x ^ 8) ^ 2 := by ring

/-- The record fraction at `l = 0` for a `24 m` container is at most `288/μ`. -/
theorem recordFrac_le {x : ℝ} (hx : 0 < x) {L : ℕ} (hL1 : x ≤ L) (hL : 1024 ≤ L) :
    recordFrac 24 0 L ≤ 12 * 24 / x := by
  have hL0 : (1024 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp : (0 : ℝ) < L := by linarith
  unfold recordFrac
  simp only
  have h2 : 2 / (L : ℝ) ≤ 1 := (div_le_one hLp).mpr (by linarith)
  have hnum : 24 - 0 + (3 * (24 - 0) + 0 / 2) / 8 +
      (24 * (24 - 0) + 8 * 0 / 3 + (2 + 2 / (L : ℝ)) * (3 * (24 - 0) + 0 / 2)) / 1024 ≤ 288 := by
    nlinarith only [h2]
  calc _ ≤ 288 / (L : ℝ) := div_le_div_of_nonneg_right hnum hLp.le
    _ ≤ 288 / x := div_le_div_of_nonneg_left (by norm_num) hx hL1
    _ = 12 * 24 / x := by norm_num

end TerminalBudgetProof

open TerminalBudgetProof in
/-- **B.** The terminal budget, with the exact statement of `Plan.lean`. -/
theorem terminal_budget : TerminalBudget := by
  intro M hm C hC hcard P hP
  obtain ⟨hμ, hμ8⟩ := mu_facts hm
  set x := m M ^ (1 / 8 : ℝ) with hx
  set L := ⌈x⌉₊ with hLdef
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hμ
  have hL1 : x ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
  have hL : 1024 ≤ L := by
    have : (1024 : ℝ) ≤ L := le_trans (le_trans (by norm_num) hμ) hL1
    exact_mod_cast this
  have hm0 : 0 < m M := by rw [← hμ8]; positivity
  have hMm : (M : ℝ) = (x ^ 8) ^ 2 := by
    rw [hμ8]; exact (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  have hcard' : (C.card : ℝ) ≤ 24 * m M := hcard
  have hLC := live_subset_of_mem_leavesT hP
  have hlive : (P.live.card : ℝ) ≤ 24 * x ^ 8 := by
    rw [hμ8]; exact le_trans (by exact_mod_cast card_le_card hLC) hcard
  set n : ℝ := (P.live.card : ℝ) with hn
  set Q : ℝ := ((edgeFreeQuadruples P.graph P.live).card : ℝ) with hQ
  set Pc : ℝ := (progCount P.live : ℝ) with hPc
  set J : ℝ := 32 * (L : ℝ) ^ 2 + 8 * L with hJ
  have hJ0 : 0 ≤ J := by positivity
  have hH : (0 : ℝ) < x ^ 6 := by positivity
  have hX : 0 ≤ 1 + 300 * J + 2 * x ^ 6 := by positivity
  refine ⟨2 * (n + 3 * Q), loss4 n L 2 J (x ^ 6) Pc Q, ?_, ?_, ?_⟩
  · intro S hSU hind
    refine ⟨?_, ?_⟩
    · have h := Erdos530Gap93.WidthProof.excess_le_quadruples M hSU hind
      have hS : (S.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast card_le_card hSU
      linarith only [h, hS]
    · have hB : ((P.live \ S).card : ℝ) ≤ n := by
        rw [hn]; exact_mod_cast card_le_card sdiff_subset
      have hH1 : (1 : ℝ) ≤ x ^ 6 := one_le_pow₀ (le_trans (by norm_num) hμ)
      have hpack : 2 * ((P.live \ S).card : ℝ) * J / (2 - 1) ≤ (x ^ 6) ^ 2 := by
        have hJx : J ≤ 144 * x ^ 2 := by
          have hl2x : (L : ℝ) ≤ 2 * x := by linarith
          have hx1 : 1 ≤ x := le_trans (by norm_num) hμ
          have hl0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
          nlinarith only [hl2x, hl0, hx1]
        have hx2 : (6912 : ℝ) ≤ x ^ 2 := by
          have : (2 : ℝ) ^ 128 ≤ x ^ 2 := by
            rw [show (2 : ℝ) ^ 128 = (2 ^ 64) ^ 2 by norm_num]
            exact pow_le_pow_left₀ (by norm_num) hμ 2
          linarith only [this, show (6912 : ℝ) ≤ 2 ^ 128 by norm_num]
        have h1 := mul_le_mul (hB.trans hlive) hJx hJ0 (by positivity)
        have h2 : (24 * x ^ 8) * (144 * x ^ 2) * 2 ≤ (x ^ 6) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ x ^ 10)
          nlinarith only [this]
        norm_num
        nlinarith only [h1, h2]
      obtain ⟨A, g, hmat, hD⟩ := incidence_packing hSU hind (subset_refl _)
        (final_rules.reps hL hP hSU hind) (final_rules.degree hL hP)
        (by norm_num : (1 : ℝ) < 2) hH1 hpack
      exact ⟨A, g, hmat, hD.trans (loss4_mono (Nat.cast_nonneg _) hB L hJ0 hH hX)⟩
  · have hQb : Q ≤ 1024 * n * (L : ℝ) ^ 3 := final_rules.quadruples hL hP (subset_refl _)
    have h1024 : 1024 * (L : ℝ) ^ 2 ≤ 24 * x ^ 8 := by
      have hl2x : (L : ℝ) ≤ 2 * x := by linarith
      have hl0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have hx1 : 1 ≤ x := le_trans (by norm_num) hμ
      have hx6 : (4096 : ℝ) ≤ x ^ 6 := by
        have : (2 : ℝ) ^ 64 ≤ x ^ 6 := le_trans hμ (le_self_pow₀ hx1 (by norm_num))
        linarith only [this, show (4096 : ℝ) ≤ 2 ^ 64 by norm_num]
      have hL2' : (L : ℝ) ^ 2 ≤ 4 * x ^ 2 := by nlinarith only [hl2x, hl0]
      have := mul_le_mul_of_nonneg_left hx6 (by positivity : (0 : ℝ) ≤ x ^ 2)
      nlinarith only [this, hL2']
    have hPb : Pc ^ 2 ≤ 39 * (24 * x ^ 8) ^ 3 * L :=
      final_rules.progressions hL hP (subset_refl _) hlive h1024
    rw [hMm]
    exact budget_arith hμ hL1 hL2 (Nat.cast_nonneg _) hlive hQb (Nat.cast_nonneg _) hPb
  · obtain ⟨I, hI, rfl⟩ := mem_image.mp hP
    obtain ⟨hI, hsid⟩ := mem_filter.mp hI
    have hIC := mem_powerset.mp hI
    have hrec : (((followT C (Thresholds.final L) I).1.fixed.card : ℕ) : ℝ) ≤
        recordFrac 24 0 L * m M :=
      final_rules.record hL hm0 hcard' le_rfl hIC hsid (by simp)
    exact hrec.trans (mul_le_mul_of_nonneg_right (recordFrac_le hx0 hL1 hL) hm0.le)

end

end ErdosSwarm.Erdos530Marginal
