import ErdosSwarm.Erdos530HeavyLabel
import ErdosSwarm.Erdos530Marginal.LargeLeaf

/-!
# Erdős #530 P9ev: only leaves with a heavy edge label matter for the conditional `1/√2` theorem

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, Theorems 1, 3 and 4, for
the refiner's final leaves themselves. The label of an edge `x < y` is its sum `x + y` or its
difference `y - x`. Write `m = √M` and `L = ⌈m^(1/8)⌉`.

**Lean-checked here:**
* `card_live_le_of_labels`: eventually in `M`, if no sum and no difference is shared by more than
  `κ m / L` edges of a final leaf, then the leaf has at most `(8 κ + 6) m` live sites. The constant
  does not depend on `K`.
* `limsup_le_of_deletion_heavy_label`: the deletion hypothesis of `limsup_le_of_deletion_heavy` is
  needed only for leaves that also have a sum or a difference shared by more than `κ m / L` edges.

**Proof.** `exists_heavy_label_of_mem_leavesT` with `θ = ⌊κ m / L⌋`, since `L³` is small against `m`.
A leaf of bounded size is small once `δ √K` passes the bound.

**Not Lean-checked:** the deletion hypothesis for the remaining leaves, which is open. No
unconditional bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap Refinement.Accounting
  ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- More than `t` edges of the leaf share a sum, or more than `t` share a difference. -/
def HasHeavyLabel (P : Leaf) (t : ℝ) : Prop :=
  (∃ c, t < ({p ∈ edgePairs (leafGraph P) (leafLive P) | p.1 + p.2 = c}.ncard : ℝ)) ∨
    ∃ c, t < ({p ∈ edgePairs (leafGraph P) (leafLive P) | p.2 - p.1 = c}.ncard : ℝ)

/-- **Light labels force a small leaf.** Eventually in `M`: a final leaf without a label shared by
more than `κ m / L` edges, `L = ⌈m^(1/8)⌉`, has at most `(8 κ + 6) m` live sites. -/
theorem card_live_le_of_labels {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᶠ M : ℕ in atTop, ∀ C ⊆ host M,
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ¬ HasHeavyLabel P (κ * m M / ⌈m M ^ (1 / 8 : ℝ)⌉₊) →
        (P.live.card : ℝ) ≤ (8 * κ + 6) * m M := by
  filter_upwards [TerminalBudgetA.tendsto_mu.eventually_ge_atTop ((2 : ℝ) ^ 64)]
    with M hμ C hC P hP hlight
  have hμ8 := TerminalBudgetA.mu_pow_eight M
  set x := m M ^ (1 / 8 : ℝ) with hx
  set L := ⌈x⌉₊ with hLdef
  have hx1 : 1 ≤ x := le_trans (by norm_num) hμ
  have hL1 : x ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le
    linarith
  have hL : 1024 ≤ L := by
    have : (1024 : ℝ) ≤ L := le_trans (le_trans (by norm_num) hμ) hL1
    exact_mod_cast this
  have hL0 : (0 : ℝ) < L := by linarith
  have hM2 : m M ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg M)
  have hsmall : 8 * (2147 * (L : ℝ) ^ 3) ≤ m M := by
    have a : (L : ℝ) ^ 3 ≤ 8 * x ^ 3 := by
      have := pow_le_pow_left₀ hL0.le hL2 3
      linarith [mul_pow 2 x 3]
    have b : (137408 : ℝ) ≤ x ^ 5 :=
      le_trans (le_trans (by norm_num) hμ) (le_self_pow₀ hx1 (by norm_num))
    have c : 137408 * x ^ 3 ≤ x ^ 8 := by
      rw [show x ^ 8 = x ^ 5 * x ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right b (by positivity)
    rw [← hμ8]
    linarith
  have hm1 : 1 ≤ m M := by rw [← hμ8]; exact one_le_pow₀ hx1
  set a := m M with ha
  set θ := ⌊κ * a / L⌋₊ with hθ
  have hθL : (L : ℝ) * θ ≤ κ * a := by
    have := Nat.floor_le (by positivity : 0 ≤ κ * a / L)
    rw [le_div_iff₀ hL0] at this
    linarith
  by_contra hbig
  push Not at hbig
  have hn1 : (1 : ℝ) ≤ P.live.card := by nlinarith
  refine hlight ?_
  have key := exists_heavy_label_of_mem_leavesT (M := M) (θ := θ) hL hP
    ((Erdos530Gap93.live_subset_of_mem_leavesT hP).trans hC) ?_
  · exact key.imp (fun ⟨c, hc⟩ => ⟨c, (Nat.floor_lt (by positivity)).1 hc⟩)
      fun ⟨c, hc⟩ => ⟨c, (Nat.floor_lt (by positivity)).1 hc⟩
  · have hn1' : 1 ≤ P.live.card := by exact_mod_cast hn1
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast [Nat.cast_sub hn1']
    rw [← hM2]
    generalize (P.live.card : ℝ) = n at *
    have h1 : 8 * a ^ 2 * L * (θ + 2147 * (L : ℝ) ^ 2) ≤ (8 * κ + 1) * a ^ 3 := by
      have := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hθL
        (by norm_num : (0 : ℝ) ≤ 8)) hsmall) (sq_nonneg a)
      linarith
    have h2 : (8 * κ + 5) * a ≤ n - 1 := by linarith
    have ha0 : 0 < a := by linarith
    generalize hk : n - 1 = k at *
    have hkn : k ≤ n := by linarith
    have h3 : 5 * a ≤ k := le_trans (by nlinarith) h2
    have h4 : 25 * a ^ 2 ≤ k ^ 2 := by nlinarith
    have hk0 : 0 < k := by linarith
    calc 8 * a ^ 2 * L * (θ + 2147 * (L : ℝ) ^ 2) + 4 * a ^ 2 * k
        ≤ (8 * κ + 1) * a ^ 3 + 4 * a ^ 2 * k := by linarith
      _ < (8 * κ + 5) * a * a ^ 2 + 4 * a ^ 2 * k := by nlinarith [pow_pos ha0 3]
      _ ≤ k * a ^ 2 + 4 * a ^ 2 * k := by gcongr
      _ = k * (5 * a ^ 2) := by ring
      _ ≤ k * k ^ 2 := by gcongr; nlinarith
      _ ≤ n * k ^ 2 := by gcongr

/-- **Only large leaves with a heavy edge and a heavy label matter.** As
`limsup_le_of_deletion_heavy`, but the deletion hypothesis is asked only of leaves that also have a
sum or a difference shared by more than `κ m / L` edges, `L = ⌈m^(1/8)⌉`, for any fixed `κ`. -/
theorem limsup_le_of_deletion_heavy_label {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        δ * Real.sqrt K * m M < P.live.card →
        (∃ v ∈ P.live, ∃ w ∈ P.live, P.graph.Adj v w ∧
          κ * m M < (⌈m M ^ (1 / 8 : ℝ)⌉₊ : ℝ) * (incident (quads P.live) {v, w}).card) →
        HasHeavyLabel P (κ * m M / ⌈m M ^ (1 / 8 : ℝ)⌉₊) →
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ δ * Real.sqrt K * m M ∧
          CliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ)))
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_heavy hκ fun δ hδ => ?_
  have hlarge : ∀ᶠ K : ℕ in atTop, (8 * κ + 6) / δ ≤ Real.sqrt K :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ((h δ hδ).and_eventually hlarge).mono fun K ⟨hK, hKl⟩ A hA => ?_
  rw [div_le_iff₀ hδ] at hKl
  filter_upwards [hK A hA, card_live_le_of_labels hκ] with M hM hl C hC hcard P hP hs he
  refine hM C hC hcard P hP hs he ?_
  by_contra hno
  have h1 := hl C hC P hP hno
  have h2 := mul_le_mul_of_nonneg_right hKl (Real.sqrt_nonneg (M : ℝ))
  change (8 * κ + 6) * m M ≤ _ * m M at h2
  linarith

end ErdosSwarm.Erdos530Marginal
