import ErdosSwarm.Erdos530Marginal.PopularClique

/-!
# Discarding ordered pairs on final leaves for Erdős #530

See §4 of the two-clique argument in the paper draft for t-b90d515265.
Use x = M^(1/32), L = ⌈x²⌉ and popularity threshold θ = ⌈x¹³⌉. With n live sites
and e ordered edges the comparison term e·θ costs O(x³¹), while bad centres
cost O(x¹⁴) sites, hence O(x³⁰) ordered pairs. Both costs are o(M) uniformly
at each fixed container cap. The estimate includes the diagonal contribution.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset Filter ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds final_degree final_rules
  live_subset_of_mem_leavesT)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap96 (progCount)
open scoped Classical

/-- Numeric bound, with X bad centres, p progressions and q edge-free quadruples. -/
private theorem distance_arith {x a n e X p q L θ : ℝ} (hx : 1 ≤ x) (ha : 1 ≤ a)
    (hn0 : 0 ≤ n) (hX0 : 0 ≤ X) (hL0 : 0 ≤ L) (hL : L ≤ 2 * x ^ 2)
    (ht : x ^ 13 ≤ θ) (ht' : θ ≤ 2 * x ^ 13)
    (hn : n ≤ a * x ^ 16) (he : e ≤ n * L) (hX : θ ^ 2 * X ≤ 560 * n ^ 2 * L ^ 4)
    (hp : p ^ 2 ≤ 39 * (a * x ^ 16) ^ 3 * L) (hq : q ≤ 1024 * n * L ^ 3) :
    n + 2 * (4 * e * (140 * L ^ 2 + θ) + X * n + e + p + q * 16) ≤
      300000 * a ^ 3 * x ^ 31 := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < θ := lt_of_lt_of_le (by positivity) ht
  have he' : e ≤ 2 * a * x ^ 18 := calc
    e ≤ n * L := he
    _ ≤ a * x ^ 16 * (2 * x ^ 2) := by gcongr
    _ = _ := by ring
  have hX' : X ≤ 8960 * a ^ 2 * x ^ 14 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (x ^ 13) ^ 2)
    calc
      _ ≤ θ ^ 2 * X := by gcongr
      _ ≤ 560 * n ^ 2 * L ^ 4 := hX
      _ ≤ 560 * (a * x ^ 16) ^ 2 * (2 * x ^ 2) ^ 4 := by gcongr
      _ = _ := by ring
  have hp' : p ≤ 9 * a ^ 2 * x ^ 25 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ 39 * (a * x ^ 16) ^ 3 * (2 * x ^ 2) := hp.trans (by gcongr)
      _ = 78 * a ^ 3 * x ^ 50 := by ring
      _ ≤ 81 * a ^ 4 * x ^ 50 := by gcongr <;> norm_num
      _ = _ := by ring
  have hq' : q ≤ 8192 * a * x ^ 22 := calc
    _ ≤ 1024 * (a * x ^ 16) * (2 * x ^ 2) ^ 3 := hq.trans (by gcongr)
    _ = _ := by ring
  have hcharge : 4 * e * (140 * L ^ 2 + θ) ≤ 4496 * a * x ^ 31 := calc
    _ ≤ 4 * (2 * a * x ^ 18) * (140 * (2 * x ^ 2) ^ 2 + 2 * x ^ 13) := by gcongr
    _ = 8 * a * x ^ 18 * (560 * x ^ 4 + 2 * x ^ 13) := by ring
    _ ≤ 8 * a * x ^ 18 * (560 * x ^ 13 + 2 * x ^ 13) := by
      gcongr
      norm_num
    _ = _ := by ring
  have hbad : X * n ≤ 8960 * a ^ 3 * x ^ 30 := calc
    _ ≤ 8960 * a ^ 2 * x ^ 14 * (a * x ^ 16) := by gcongr
    _ = _ := by ring
  calc
    _ ≤ a * x ^ 16 + 2 * (4496 * a * x ^ 31 + 8960 * a ^ 3 * x ^ 30 +
        2 * a * x ^ 18 + 9 * a ^ 2 * x ^ 25 + 8192 * a * x ^ 22 * 16) := by
      linarith only [hn, hcharge, hbad, he', hp', hq']
    _ ≤ a ^ 3 * x ^ 31 + 2 * (4496 * a ^ 3 * x ^ 31 + 8960 * a ^ 3 * x ^ 31 +
        2 * a ^ 3 * x ^ 31 + 9 * a ^ 3 * x ^ 31 + 8192 * a ^ 3 * x ^ 31 * 16) := by
      have ha3 : a ≤ a ^ 3 := le_self_pow₀ ha (by norm_num)
      gcongr <;> norm_num
    _ ≤ _ := by
      linarith only [show 0 ≤ a ^ 3 * x ^ 31 by positivity]

/-- The ordered pairs charged to exceptional comparisons, centres and configurations. -/
noncomputable def distanceCost (P : Leaf) (L θ : ℕ) : ℕ :=
  let G := P.graph
  let U := P.live
  let e := #(adjPairs G U)
  2 * (4 * e * (140 * L ^ 2 + θ) + #(popularBad G U θ) * U.card +
    e + progCount U + #(edgeFreeQuadruples G U) * 16)

/-- At every fixed cap, the diagonal and discard together cost o(M). -/
theorem distance_budget_eventually {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ {C : Finset ℕ}, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ((P.live.card : ℝ) + distanceCost P ⌈m M ^ (1 / 8 : ℝ)⌉₊
          ⌈(Real.sqrt (m M ^ (1 / 8 : ℝ))) ^ 13⌉₊) / M < ε ^ 2 := by
  let a := A + 1
  have ha : 1 ≤ a := by unfold a; linarith
  have ht := Real.tendsto_sqrt_atTop.comp TerminalBudgetA.tendsto_mu
  filter_upwards [ht.eventually_ge_atTop 64, ht.eventually_gt_atTop (300000 * a ^ 3 / ε ^ 2)]
    with M hx64 hεx
  intro C hC P hP
  set x := Real.sqrt (m M ^ (1 / 8 : ℝ)) with hxdef
  change 64 ≤ x at hx64
  change 300000 * a ^ 3 / ε ^ 2 < x at hεx
  have hx : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h2 : x ^ 2 = m M ^ (1 / 8 : ℝ) := Real.sq_sqrt (by positivity)
  have h16 : x ^ 16 = m M := by
    rw [show 16 = 2 * 8 from rfl, pow_mul, h2, TerminalBudgetA.mu_pow_eight]
  have h32 : x ^ 32 = (M : ℝ) := by
    rw [show 32 = 16 * 2 from rfl, pow_mul, h16]
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  set L := ⌈m M ^ (1 / 8 : ℝ)⌉₊
  set θ := ⌈x ^ 13⌉₊
  have hL1 : x ^ 2 ≤ (L : ℝ) := h2.le.trans (Nat.le_ceil _)
  have hx2 : 4096 ≤ x ^ 2 := by nlinarith
  have hL : 1024 ≤ L := by
    exact_mod_cast (show (1024 : ℝ) ≤ L by linarith)
  have hL2 : (L : ℝ) ≤ 2 * x ^ 2 := by
    unfold L
    rw [← h2]
    linarith only [Nat.ceil_lt_add_one (sq_nonneg x), hx2]
  have hθ1 : x ^ 13 ≤ θ := Nat.le_ceil _
  have hθ2 : (θ : ℝ) ≤ 2 * x ^ 13 := by
    unfold θ
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ x ^ 13),
      one_le_pow₀ hx (n := 13)]
  have hn : (P.live.card : ℝ) ≤ a * x ^ 16 := by
    rw [h16]
    refine (le_trans (by exact_mod_cast card_le_card (live_subset_of_mem_leavesT hP)) hC).trans ?_
    exact mul_le_mul_of_nonneg_right (by unfold a; linarith) (Real.sqrt_nonneg _)
  have hcap : 1024 * (L : ℝ) ^ 2 ≤ a * x ^ 16 := calc
    _ ≤ 1024 * (2 * x ^ 2) ^ 2 := by gcongr
    _ = 4096 * x ^ 4 := by ring
    _ ≤ x ^ 2 * x ^ 4 := by gcongr
    _ = x ^ 6 := by ring
    _ ≤ x ^ 16 := pow_le_pow_right₀ hx (by norm_num)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) ha
  have he : #(adjPairs P.graph P.live) ≤ #P.live * L := by
    have e : #(adjPairs P.graph P.live) = ∑ v ∈ P.live, #(P.live.filter (P.graph.Adj v)) := by
      simp only [adjPairs, card_eq_sum_ones, sum_filter, sum_product]
    rw [e]
    exact sum_le_card_nsmul _ _ _ (final_degree hL hP)
  have hX := sq_mul_card_popularBad_le hL hP θ
  have hp := final_rules.progressions hL hP (subset_refl _) hn hcap
  have hq := final_rules.quadruples hL hP (subset_refl _)
  rw [div_lt_iff₀ (by rw [← h32]; positivity)]
  calc
    _ ≤ 300000 * a ^ 3 * x ^ 31 := by
      simp only [distanceCost, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      exact distance_arith hx ha (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) hL2 hθ1 hθ2 hn (by exact_mod_cast he) (by exact_mod_cast hX) hp hq
    _ < (x * ε ^ 2) * x ^ 31 :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hεx) (by positivity)
    _ = _ := by rw [← h32]; ring

end ErdosSwarm.Erdos530Marginal
