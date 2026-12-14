import ErdosSwarm.Erdos530Marginal.TerminalBudget
import ErdosSwarm.Erdos530Marginal.LeafCount

/-!
# S3: the terminal budget and the leaf count for any cap `A` and window error `ε`

`TerminalBudget.lean` (cap `24`, `ε = 10⁻⁸`, `m = √M ≥ 2^512`) and `LeafCount.lean`
(cap `24`, rate `3/400000000`) are locked to the 0.82 row. This module proves both for every
cap `A > 0`, window error `ε > 0` and tail rate `ρ > 0`, eventually in `M` (S3 of the split of
t-460c5d2fe7).

Write `μ = m^{1/8}`, `L = ⌈μ⌉` and `a = A + 1`. The proof of `terminal_budget` goes through
with `24` replaced by `a`; only the thresholds move.
* `terminal_budget_eventually` (i): once `μ ≥ 2^64`, `μ ≥ 300 a³` and `7 a² < ε² μ`, every final
  leaf `P` of a container `C ⊆ host M` with `|C| ≤ A m` has `TerminalPacking` with
  `(|U| + 2V + D)/M ≤ 7 a² μ^15 / μ^16 < ε²`, and record `|F| ≤ 12 A / μ · m`.
  `tendsto_record_rate` shows the record rate `12 A / μ` tends to `0`.
* `leaf_count_eventually` (ii): for any `cost` with `cost M / m → 0`, the records of (i) and
  `leaf_count_of_records` at `r = 12/μ` bound the leaves by `exp(12 A μ^7 (1 + log μ))`.
  Since `log μ = o(μ)` and `log (M + 1) ≤ 1 + 16 log μ`, eventually
  `exp(cost M) · #leaves · exp(−ρ m) < 1/(M + 1)`.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset Filter Topology ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds followT final_rules incidence_packing loss4
  recordFrac live_subset_of_mem_leavesT)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap96 (progCount)
open scoped Classical

noncomputable section

namespace TerminalBudgetA

/-- `μ = m^{1/8}` tends to infinity with `M`. -/
theorem tendsto_mu : Tendsto (fun M : ℕ => m M ^ (1 / 8 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- `μ^8 = m`. -/
theorem mu_pow_eight (M : ℕ) : (m M ^ (1 / 8 : ℝ)) ^ 8 = m M := by
  rw [← Real.rpow_mul_natCast (Real.sqrt_nonneg _)]
  norm_num

/-- The budget arithmetic for a cap `a ≥ 1`: with `μ = x ≥ 2^64`, `300 a³ ≤ x`,
`7 a² < ε² x`, `x ≤ L ≤ x + 1`, `n ≤ a x^8`, `Q ≤ 1024 n L³` and `P² ≤ 39 (a x^8)³ L`, the
terminal error is below `ε² M` with `M = x^16`. -/
theorem budget_arith_cap {a ε x n Q P : ℝ} {L : ℕ} (ha : 1 ≤ a) (hx : (2 : ℝ) ^ 64 ≤ x)
    (hxa : 300 * a ^ 3 ≤ x) (hε : 7 * a ^ 2 < ε ^ 2 * x) (hL1 : x ≤ L)
    (hL2 : (L : ℝ) ≤ x + 1) (hn0 : 0 ≤ n) (hn : n ≤ a * x ^ 8)
    (hQ : Q ≤ 1024 * n * (L : ℝ) ^ 3) (hP0 : 0 ≤ P)
    (hP : P ^ 2 ≤ 39 * (a * x ^ 8) ^ 3 * L) :
    (n + 2 * (2 * (n + 3 * Q)) +
        loss4 n L 2 (32 * (L : ℝ) ^ 2 + 8 * L) (x ^ 6) P Q) / (x ^ 8) ^ 2 < ε ^ 2 := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 < x := by linarith
  have ha0 : 0 ≤ a := by linarith
  have ha2 : a ≤ a ^ 2 := by nlinarith
  have ha21 : 1 ≤ a ^ 2 := by nlinarith
  have ha3 : 1 ≤ a ^ 3 := one_le_pow₀ ha
  set l : ℝ := (L : ℝ) with hl
  have hl0 : 0 ≤ l := by linarith
  have hl2x : l ≤ 2 * x := by linarith
  set J := 32 * l ^ 2 + 8 * l with hJdef
  have hJ0 : 0 ≤ J := by positivity
  have hJ : J ≤ 144 * x ^ 2 := by nlinarith only [hl2x, hl0, hx1]
  have hp : ∀ k ≤ 14, x ^ k ≤ x ^ 14 := fun k hk => pow_le_pow_right₀ hx1 hk
  have h14 : (2 : ℝ) ^ 64 * x ^ 14 ≤ x ^ 15 := by
    rw [pow_succ x 14, mul_comm (x ^ 14) x]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have t1 : 2 * 2 ^ 2 * n ^ 2 * J / x ^ 6 ≤ 1152 * a ^ 2 * x ^ 12 := by
    rw [div_le_iff₀ (by positivity)]
    have hn2 : n ^ 2 ≤ a ^ 2 * x ^ 16 := by
      have := pow_le_pow_left₀ hn0 hn 2
      nlinarith only [this]
    have := mul_le_mul hn2 hJ hJ0 (by positivity)
    nlinarith only [this]
  have hx6 : 1 + 300 * J + 2 * x ^ 6 ≤ 3 * x ^ 6 := by
    have h2 : x ^ 2 * 2 ^ 64 ≤ x ^ 2 * x ^ 4 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (2 : ℝ) ^ 64 ≤ (2 ^ 64) ^ 4 := by norm_num
        _ ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    have h3 : (1 : ℝ) ≤ x ^ 2 := one_le_pow₀ hx1
    nlinarith only [h2, h3, hJ]
  have t2 : n * l * (1 + 300 * J + 2 * x ^ 6) ≤ 6 * a ^ 2 * x ^ 15 := by
    have hnl : n * l ≤ a * x ^ 8 * (2 * x) := mul_le_mul hn hl2x hl0 (by positivity)
    have := mul_le_mul hnl hx6 (by positivity) (by positivity)
    have h' : a * x ^ 15 ≤ a ^ 2 * x ^ 15 := mul_le_mul_of_nonneg_right ha2 (by positivity)
    nlinarith only [this, h']
  have t3 : P ≤ x ^ 13 := by
    have hP' : P ^ 2 ≤ (x ^ 13) ^ 2 := by
      have hx25 : 78 * a ^ 3 * x ^ 25 ≤ x ^ 26 := by
        rw [pow_succ x 25, mul_comm (x ^ 25) x]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have : 39 * (a * x ^ 8) ^ 3 * l ≤ 78 * a ^ 3 * x ^ 25 := by
        have := mul_le_mul_of_nonneg_left hl2x (by positivity : (0 : ℝ) ≤ 39 * (a * x ^ 8) ^ 3)
        nlinarith only [this]
      nlinarith only [hP, this, hx25]
    exact (pow_le_pow_iff_left₀ hP0 (by positivity) two_ne_zero).mp hP'
  have hQ' : Q ≤ 8192 * a * x ^ 11 := by
    have hl3 : l ^ 3 ≤ 8 * x ^ 3 := by
      have := pow_le_pow_left₀ hl0 hl2x 3
      nlinarith only [this]
    have := mul_le_mul hn hl3 (by positivity) (by positivity)
    nlinarith only [this, hQ]
  have e12 : a ^ 2 * x ^ 12 ≤ a ^ 2 * x ^ 14 :=
    mul_le_mul_of_nonneg_left (hp 12 (by norm_num)) (by positivity)
  have e13 : x ^ 13 ≤ a ^ 2 * x ^ 14 := by
    have := mul_le_mul ha21 (hp 13 (by norm_num)) (by positivity) (by positivity)
    linarith only [this]
  have e11 : a * x ^ 11 ≤ a ^ 2 * x ^ 14 :=
    mul_le_mul ha2 (hp 11 (by norm_num)) (by positivity) (by positivity)
  have e8 : a * x ^ 8 ≤ a ^ 2 * x ^ 14 :=
    mul_le_mul ha2 (hp 8 (by norm_num)) (by positivity) (by positivity)
  have e15 : (2 : ℝ) ^ 64 * (a ^ 2 * x ^ 14) ≤ a ^ 2 * x ^ 15 := by
    have := mul_le_mul_of_nonneg_left h14 (by positivity : (0 : ℝ) ≤ a ^ 2)
    linarith only [this]
  have hlow : 1152 * a ^ 2 * x ^ 12 + 48 * x ^ 13 + 100 * (8192 * a * x ^ 11) +
      5 * (a * x ^ 8) + 12 * (8192 * a * x ^ 11) ≤ a ^ 2 * x ^ 15 := by
    have h0 : 0 ≤ a ^ 2 * x ^ 14 := by positivity
    nlinarith only [e12, e13, e11, e8, e15, h0]
  have hn8 : n ≤ a * x ^ 8 := hn
  have hnum : n + 2 * (2 * (n + 3 * Q)) + loss4 n L 2 J (x ^ 6) P Q ≤ 7 * a ^ 2 * x ^ 15 := by
    unfold loss4
    rw [← hl]
    nlinarith only [t1, t2, t3, hQ', hn8, hlow]
  have hM : 0 < (x ^ 8) ^ 2 := by positivity
  rw [div_lt_iff₀ hM]
  calc _ ≤ 7 * a ^ 2 * x ^ 15 := hnum
    _ < (ε ^ 2 * x) * x ^ 15 := mul_lt_mul_of_pos_right hε (by positivity)
    _ = ε ^ 2 * (x ^ 8) ^ 2 := by ring

/-- The record fraction at `l = 0` for an `A m` container is at most `12 A / μ`. -/
theorem recordFrac_le_cap {A x : ℝ} (hA : 0 ≤ A) (hx : 0 < x) {L : ℕ} (hL1 : x ≤ L)
    (hL : 1024 ≤ L) : recordFrac A 0 L ≤ 12 * A / x := by
  have hL0 : (1024 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp : (0 : ℝ) < L := by linarith
  unfold recordFrac
  simp only
  have h2 : 2 / (L : ℝ) ≤ 1 := (div_le_one hLp).mpr (by linarith)
  have hnum : A - 0 + (3 * (A - 0) + 0 / 2) / 8 +
      (24 * (A - 0) + 8 * 0 / 3 + (2 + 2 / (L : ℝ)) * (3 * (A - 0) + 0 / 2)) / 1024 ≤
        12 * A := by
    nlinarith only [h2, hA]
  calc _ ≤ 12 * A / (L : ℝ) := div_le_div_of_nonneg_right hnum hLp.le
    _ ≤ 12 * A / x := div_le_div_of_nonneg_left (by positivity) hx hL1

end TerminalBudgetA

/-- The record rate `12 A / m^(1/8)` of `terminal_budget_eventually` tends to `0`. -/
theorem tendsto_record_rate (A : ℝ) :
    Tendsto (fun M : ℕ => 12 * A / m M ^ (1 / 8 : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop TerminalBudgetA.tendsto_mu

open TerminalBudgetA in
/-- **S3 (i).** For every cap `A > 0` and window error `ε > 0`, eventually in `M`: every final
leaf `P` (level `⌈m^(1/8)⌉`) of a container `C ⊆ host M` with `|C| ≤ A m` has `TerminalPacking`
with `(|U| + 2V + D)/M < ε²`, and at most `12 A / m^(1/8) · m` fixed sites
(`tendsto_record_rate`: the rate tends to `0`). -/
theorem terminal_budget_eventually {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
          ((P.live.card : ℝ) + 2 * V + D) / M < ε ^ 2 ∧
          (P.fixed.card : ℝ) ≤ 12 * A / m M ^ (1 / 8 : ℝ) * m M := by
  set a := A + 1 with hadef
  have ha : 1 ≤ a := by linarith
  filter_upwards [tendsto_mu.eventually_ge_atTop ((2 : ℝ) ^ 64),
    tendsto_mu.eventually_ge_atTop (300 * a ^ 3),
    tendsto_mu.eventually_gt_atTop (7 * a ^ 2 / ε ^ 2)] with M hμ hμa hμε
  intro C _ hcard P hP
  have hμ8 := mu_pow_eight M
  set x := m M ^ (1 / 8 : ℝ) with hx
  have hε' : 7 * a ^ 2 < ε ^ 2 * x := by
    rw [div_lt_iff₀ (by positivity)] at hμε
    linarith only [hμε]
  set L := ⌈x⌉₊ with hLdef
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hμ
  have hx1 : 1 ≤ x := le_trans (by norm_num) hμ
  have hL1 : x ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
  have hL : 1024 ≤ L := by
    have : (1024 : ℝ) ≤ L := le_trans (le_trans (by norm_num) hμ) hL1
    exact_mod_cast this
  have hm0 : 0 < m M := by rw [← hμ8]; positivity
  have hMm : (M : ℝ) = (x ^ 8) ^ 2 := by
    rw [hμ8]; exact (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  have hLC := live_subset_of_mem_leavesT hP
  have hAa : A * x ^ 8 ≤ a * x ^ 8 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlive : (P.live.card : ℝ) ≤ a * x ^ 8 := by
    rw [hμ8] at hAa
    rw [hμ8]
    exact le_trans (le_trans (by exact_mod_cast card_le_card hLC) hcard) hAa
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
      have hH1 : (1 : ℝ) ≤ x ^ 6 := one_le_pow₀ hx1
      have hpack : 2 * ((P.live \ S).card : ℝ) * J / (2 - 1) ≤ (x ^ 6) ^ 2 := by
        have hJx : J ≤ 144 * x ^ 2 := by
          have hl2x : (L : ℝ) ≤ 2 * x := by linarith
          have hl0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
          nlinarith only [hl2x, hl0, hx1]
        have ha3 : a ≤ a ^ 3 := by nlinarith
        have hx2 : 288 * a ≤ x ^ 2 := by
          have : x ≤ x ^ 2 := by nlinarith
          linarith only [this, hμa, ha3, ha]
        have h1 := mul_le_mul (hB.trans hlive) hJx hJ0 (by positivity)
        have h2 : (a * x ^ 8) * (144 * x ^ 2) * 2 ≤ (x ^ 6) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ x ^ 10)
          nlinarith only [this]
        norm_num
        nlinarith only [h1, h2]
      obtain ⟨A', g, hmat, hD⟩ := incidence_packing hSU hind (subset_refl _)
        (final_rules.reps hL hP hSU hind) (final_rules.degree hL hP)
        (by norm_num : (1 : ℝ) < 2) hH1 hpack
      exact ⟨A', g, hmat, hD.trans
        (TerminalBudgetProof.loss4_mono (Nat.cast_nonneg _) hB L hJ0 hH hX)⟩
  · have hQb : Q ≤ 1024 * n * (L : ℝ) ^ 3 := final_rules.quadruples hL hP (subset_refl _)
    have h1024 : 1024 * (L : ℝ) ^ 2 ≤ a * x ^ 8 := by
      have hl2x : (L : ℝ) ≤ 2 * x := by linarith
      have hl0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have hx6 : (4096 : ℝ) ≤ x ^ 6 := by
        have : (2 : ℝ) ^ 64 ≤ x ^ 6 := le_trans hμ (le_self_pow₀ hx1 (by norm_num))
        linarith only [this, show (4096 : ℝ) ≤ 2 ^ 64 by norm_num]
      have hL2' : (L : ℝ) ^ 2 ≤ 4 * x ^ 2 := by nlinarith only [hl2x, hl0]
      have := mul_le_mul_of_nonneg_left hx6 (by positivity : (0 : ℝ) ≤ x ^ 2)
      have h8 : x ^ 8 ≤ a * x ^ 8 := le_mul_of_one_le_left (by positivity) ha
      nlinarith only [this, hL2', h8]
    have hPb : Pc ^ 2 ≤ 39 * (a * x ^ 8) ^ 3 * L :=
      final_rules.progressions hL hP (subset_refl _) hlive h1024
    rw [hMm]
    exact budget_arith_cap ha hμ hμa hε' hL1 hL2 (Nat.cast_nonneg _) hlive hQb
      (Nat.cast_nonneg _) hPb
  · obtain ⟨I, hI, rfl⟩ := mem_image.mp hP
    obtain ⟨hI, hsid⟩ := mem_filter.mp hI
    have hIC := mem_powerset.mp hI
    have hrec : (((followT C (Thresholds.final L) I).1.fixed.card : ℕ) : ℝ) ≤
        recordFrac A 0 L * m M :=
      final_rules.record hL hm0 hcard le_rfl hIC hsid (by simp)
    exact hrec.trans
      (mul_le_mul_of_nonneg_right (recordFrac_le_cap hA.le hx0 hL1 hL) hm0.le)

open TerminalBudgetA in
/-- **S3 (ii).** For every cap `A > 0`, tail rate `ρ > 0` and cost with `cost M / m → 0`,
eventually in `M`: for every container `C ⊆ host M` with `|C| ≤ A m`, the cost, the number of
final leaves (level `⌈m^(1/8)⌉`) and the tail `exp(−ρ m)` multiply to less than `1/(M + 1)`. -/
theorem leaf_count_eventually {A ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) {cost : ℕ → ℝ}
    (hcost : Tendsto (fun M => cost M / m M) atTop (𝓝 0)) :
    ∀ᶠ M : ℕ in atTop, ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ A * m M →
      Real.exp (cost M) * ((leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊)).card : ℝ) *
        Real.exp (-ρ * m M) < 1 / ((M : ℝ) + 1) := by
  set a := A + 1 with hadef
  have ha : 1 ≤ a := by linarith
  have hlog := Real.isLittleO_log_id_atTop.bound (c := ρ / (112 * a)) (by positivity)
  filter_upwards [terminal_budget_eventually hA one_pos,
    tendsto_mu.eventually_ge_atTop ((2 : ℝ) ^ 64),
    tendsto_mu.eventually_gt_atTop (52 * a / ρ), tendsto_mu.eventually hlog,
    hcost.eventually (gt_mem_nhds (half_pos hρ))] with M hTB hμ hμρ hμlog hcM
  intro C hC hcard
  have hμ8 := mu_pow_eight M
  set x := m M ^ (1 / 8 : ℝ) with hxdef
  set s := m M with hs
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hμ
  have hx1 : 1 ≤ x := le_trans (by norm_num) hμ
  have hsx : s = x ^ 8 := hμ8.symm
  have hs0 : 0 < s := by rw [hsx]; positivity
  set ℓ := Real.log x with hℓdef
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have hℓ : ℓ ≤ ρ / (112 * a) * x := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hℓ0, abs_of_pos hx0] using hμlog
  have hρx : 52 * a < ρ * x := by
    rw [div_lt_iff₀ hρ] at hμρ
    linarith only [hμρ]
  have hcost' : cost M < ρ / 2 * x ^ 8 := by
    rw [div_lt_iff₀ hs0] at hcM
    rw [← hsx]
    linarith only [hcM]
  -- The records of (i), and the leaf count at `r = 12 / x`.
  have hr0 : (0 : ℝ) < 12 / x := by positivity
  have hr1 : 12 / x ≤ 1 := by
    rw [div_le_one hx0]
    exact le_trans (by norm_num) hμ
  have hF : 12 * A / x * s = 12 * A * x ^ 7 := by
    rw [hsx]
    field_simp
  have hrec : ∀ P ∈ leavesT C (Thresholds.final ⌈x⌉₊),
      (P.fixed.card : ℝ) ≤ 12 * A * x ^ 7 := by
    intro P hP
    obtain ⟨_, _, _, _, h⟩ := hTB hC hcard P hP
    exact hF ▸ h
  have hcount := leaf_count_of_records (F := 12 * A * x ^ 7) hr0 hr1 (by
      rw [← hF]
      calc (C.card : ℝ) * (12 / x) ≤ A * s * (12 / x) := mul_le_mul_of_nonneg_right hcard hr0.le
        _ = 12 * A / x * s := by ring) hrec
  have hlogr : Real.log (12 / x) = Real.log 12 - ℓ := Real.log_div (by norm_num) hx0.ne'
  have hlog12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have hcount' : ((leavesT C (Thresholds.final ⌈x⌉₊)).card : ℝ) ≤
      Real.exp (12 * A * x ^ 7 * (1 + ℓ)) := by
    refine hcount.trans (Real.exp_le_exp.mpr ?_)
    rw [hlogr]
    have h := mul_nonneg (by positivity : (0 : ℝ) ≤ 12 * A * x ^ 7) hlog12
    linarith only [h]
  -- `log (M + 1) ≤ 1 + 16 log x`.
  have hM1 : Real.log ((M : ℝ) + 1) ≤ 1 + 16 * ℓ := by
    have hMs : (M : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
    have hx16 : (1 : ℝ) ≤ x ^ 16 := one_le_pow₀ hx1
    have hle : (M : ℝ) + 1 ≤ 2 * x ^ 16 := by
      rw [hMs, hsx]
      nlinarith only [hx16]
    calc Real.log ((M : ℝ) + 1) ≤ Real.log (2 * x ^ 16) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + 16 * ℓ := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ 1 + 16 * ℓ := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  -- The exponent arithmetic.
  have hx7 : (1 : ℝ) ≤ x ^ 7 := one_le_pow₀ hx1
  have hA7 : 12 * A * x ^ 7 + 1 ≤ 13 * a * x ^ 7 := by nlinarith only [hx7, hadef, ha]
  have hfirst : 13 * a * x ^ 7 < ρ / 4 * x ^ 8 := by
    have := mul_lt_mul_of_pos_left hρx (by positivity : (0 : ℝ) < x ^ 7)
    nlinarith only [this]
  have hℓ7 : 12 * A * x ^ 7 * ℓ + 16 * ℓ ≤ 28 * a * x ^ 7 * ℓ := by
    have h1 : 16 * ℓ ≤ 16 * (x ^ 7 * ℓ) := by nlinarith only [hx7, hℓ0]
    have h2 : 12 * A * x ^ 7 * ℓ ≤ 12 * a * x ^ 7 * ℓ := by
      have : 0 ≤ x ^ 7 * ℓ := by positivity
      nlinarith only [this, hadef]
    have h3 : 16 * (x ^ 7 * ℓ) ≤ 16 * a * x ^ 7 * ℓ := by
      have : 0 ≤ x ^ 7 * ℓ := by positivity
      nlinarith only [this, ha]
    linarith only [h1, h2, h3]
  have hsecond : 28 * a * x ^ 7 * ℓ ≤ ρ / 4 * x ^ 8 := by
    have h := mul_le_mul_of_nonneg_left hℓ (by positivity : (0 : ℝ) ≤ 28 * a * x ^ 7)
    have hcalc : 28 * a * x ^ 7 * (ρ / (112 * a) * x) = ρ / 4 * x ^ 8 := by
      field_simp
      ring
    linarith only [h, hcalc]
  have harith : cost M + 12 * A * x ^ 7 * (1 + ℓ) + -ρ * s < -(1 + 16 * ℓ) := by
    rw [hsx]
    nlinarith only [hcost', hA7, hfirst, hℓ7, hsecond]
  calc _ ≤ Real.exp (cost M) * Real.exp (12 * A * x ^ 7 * (1 + ℓ)) * Real.exp (-ρ * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount' (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp (cost M + 12 * A * x ^ 7 * (1 + ℓ) + -ρ * s) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (-Real.log ((M : ℝ) + 1)) := by
        refine Real.exp_lt_exp.mpr ?_
        linarith only [harith, hM1]
    _ = 1 / ((M : ℝ) + 1) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

end

end ErdosSwarm.Erdos530Marginal
