import ErdosSwarm

/-!
# Fixture for Erdős #886 `variants.rosenfeld_bound`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports.

It also checks the instance `n = 9! = 362880`, `C = 2`. Here `602 < √n < 603` and
`24 ≤ n^(1/4)`, so the window `[√n, √n + 2 n^(1/4)] ⊇ [603, 650]` contains the divisors
`630`, `640` and `648` (cofactors `576`, `567`, `560`). `card_window_le` bounds the count by
`1 + 2² = 5`. The integers `d + n/d` of the window's divisors all lie in `[1205, 1208]`
(`window_bounds`); the three above give `1206`, `1207` and `1208`. `add_div_lt_add_div` is
checked on `630 < 640`.
-/

/-- The Results entry. -/
example : type_of% @_root_.Erdos886.erdos_886.variants.rosenfeld_bound :=
  ErdosSwarm.Results.erdos_886_variants_rosenfeld_bound

-- The literal FC statement (FC 886.lean:71-75, `open Nat Filter`, `namespace Erdos886`).

open Nat Filter

namespace Erdos886

example :
    ∀ C > 0, ∀ᶠ (n : ℕ) in atTop,
    ((divisors n).filter (fun (d : ℕ) =>
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ))).card
      ≤ 1 + C ^ 2 :=
  ErdosSwarm.Erdos886.rosenfeld_bound

example :
    ∀ C > 0, ∀ᶠ (n : ℕ) in atTop,
    ((divisors n).filter (fun (d : ℕ) =>
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ))).card
      ≤ 1 + C ^ 2 :=
  ErdosSwarm.Results.erdos_886_variants_rosenfeld_bound

end Erdos886

namespace ErdosSwarm.Erdos886

/-- The window `[√n, √n + C n^(1/4)]` of FC's statement. -/
noncomputable abbrev W (n : ℕ) (C : ℝ) : Finset ℕ :=
  (Nat.divisors n).filter (fun (d : ℕ) =>
    (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ))

theorem r_gt : (602 : ℝ) < ((362880 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]
  norm_num

theorem r_lt : ((362880 : ℕ) : ℝ) ^ (1 / 2 : ℝ) < 1205 / 2 := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
  norm_num

theorem q_ge : (24 : ℝ) ≤ ((362880 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  have h : (24 : ℝ) = ((331776 : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [show (331776 : ℝ) = (24 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h]
  exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)

theorem mem_W {d : ℕ} (hd : d ∣ 362880) (h1 : 603 ≤ d) (h2 : d ≤ 650) : d ∈ W 362880 2 := by
  rw [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨hd, by norm_num⟩, ?_, ?_⟩
  · have : (603 : ℝ) ≤ d := by exact_mod_cast h1
    linarith [r_lt]
  · have : (d : ℝ) ≤ 650 := by exact_mod_cast h2
    linarith [r_gt, q_ge]

example : 630 ∈ W 362880 2 := mem_W ⟨576, by norm_num⟩ (by norm_num) (by norm_num)
example : 640 ∈ W 362880 2 := mem_W ⟨567, by norm_num⟩ (by norm_num) (by norm_num)
example : 648 ∈ W 362880 2 := mem_W ⟨560, by norm_num⟩ (by norm_num) (by norm_num)

/-- At `n = 9!`, `C = 2` the window holds between `3` and `1 + 2² = 5` divisors. -/
example : 3 ≤ (W 362880 2).card ∧ (W 362880 2).card ≤ 5 := by
  constructor
  · have hsub : ({630, 640, 648} : Finset ℕ) ⊆ W 362880 2 := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact mem_W ⟨576, by norm_num⟩ (by norm_num) (by norm_num)
      · exact mem_W ⟨567, by norm_num⟩ (by norm_num) (by norm_num)
      · exact mem_W ⟨560, by norm_num⟩ (by norm_num) (by norm_num)
    exact (Finset.card_le_card hsub).trans' (by decide)
  · have h := card_window_le 362880 2
    norm_num at h
    exact_mod_cast h

/-- Every divisor in the window has `d + n/d ∈ [1205, 1208]`. -/
example : ∀ d ∈ W 362880 2, 1205 ≤ d + 362880 / d ∧ d + 362880 / d ≤ 1208 := by
  intro d hd
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdn, hn⟩, h1, h2⟩ := hd
  obtain ⟨-, hlo, hhi⟩ := window_bounds hdn hn h1 h2
  have := r_gt
  have := r_lt
  constructor
  · have : (1204 : ℝ) < ((d + 362880 / d : ℕ) : ℝ) := by linarith
    have : 1204 < d + 362880 / d := by exact_mod_cast this
    omega
  · have : ((d + 362880 / d : ℕ) : ℝ) < 1209 := by linarith
    have : d + 362880 / d < 1209 := by exact_mod_cast this
    omega

example : 630 + 362880 / 630 = 1206 ∧ 640 + 362880 / 640 = 1207 ∧ 648 + 362880 / 648 = 1208 := by
  decide

example : 630 + 362880 / 630 < 640 + 362880 / 640 :=
  add_div_lt_add_div ⟨576, by norm_num⟩ ⟨567, by norm_num⟩ (by norm_num) (by norm_num)

end ErdosSwarm.Erdos886

/-- info: 'ErdosSwarm.Erdos886.add_div_lt_add_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos886.add_div_lt_add_div

/-- info: 'ErdosSwarm.Erdos886.window_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos886.window_bounds

/-- info: 'ErdosSwarm.Erdos886.card_window_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos886.card_window_le

/-- info: 'ErdosSwarm.Erdos886.rosenfeld_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos886.rosenfeld_bound

/-- info: 'ErdosSwarm.Results.erdos_886_variants_rosenfeld_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_886_variants_rosenfeld_bound
