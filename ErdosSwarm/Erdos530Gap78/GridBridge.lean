import ErdosSwarm.Erdos530Gap78.GridScore
import ErdosSwarm.Erdos530Gap78.GridDecode
import ErdosSwarm.Erdos530Gap103.GridBridge

/-!
# Soundness of a box-witness comparison

`grid_plane_of_check78` turns a passing centre interval into an ordinary
supporting plane for each admissible peak. Under the same check,
`grid_lower_of_check78` bounds the quadratic energy strictly above 32.015
for every nonnegative real mass vector of total mass at least 31 − 10⁻⁵.
The checker subtracts savings only at offsets inside the host for every
centre in the interval.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset
open ErdosSwarm.Erdos530Gap428.Packed (digit)

/-- Soundness of (3) for one witness and one peak. H gives the expanded row
heights in units of 1/1024, L the level in units of 1/6144000. X bounds the
positive parts before scoring. Y and z are lower bounds for X and the scaled
score at the common offsets. All quantities in the final test are natural
numbers, including the truncated subtraction in the residual. -/
theorem grid_plane_of_box_test78 {ι : Type*} (offsets : Finset ι) (node : ι → ℕ)
    (hinj : Set.InjOn node ↑offsets) (hmem : ∀ t ∈ offsets, node t ∈ range 769)
    {i : ℕ} (hi : i ≤ 384) (peak : Option (Bool × ℤ))
    (H X : ℕ → ℕ) (Y z : ι → ℕ) (L E : ℕ)
    (hE : ∑ v ∈ range 888, H v ^ 2 ≤ E)
    (hX : ∀ j ∈ range 769, L ≤ 7 * (∑ v ∈ Ico j (j + 120), H v) + X j)
    (hY : ∀ t ∈ offsets, Y t ≤ X (node t))
    (hz : ∀ t ∈ offsets, (z t : ℝ) ≤ 6144000 * (sCoef * nodeScore i peak (node t)))
    (htest : 6403 * (100000 * 6000 * 43200 * 1024 ^ 2) +
      200 * 100000 * (7 * 43200 * E + (∑ j ∈ range 769, X j ^ 2) +
        ∑ t ∈ offsets, (Y t - z t) ^ 2) <
      200 * (2 * 3099999 * 43200 * 1024 * L + 100000 * ∑ t ∈ offsets, Y t ^ 2))
    : ∃ a : ℤ → ℝ,
      (∀ j ∈ Icc (0 : ℤ) 768, (L : ℝ) / 6144000 ≤ sCoef * nodeScore i peak j +
        ∑ k ∈ Icc (0 : ℤ) 768, gridWeight (j - k) * a k) ∧
      32 + 15 / 1000 < 2 * (31 - 1 / 10 ^ 5) * ((L : ℝ) / 6144000) -
        ∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768, a j * a k * gridWeight (j - k) := by
  let Z (j : ℕ) := 6144000 * (sCoef * nodeScore i peak j)
  have hZ (j : ℕ) : 0 ≤ Z j :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num [sCoef]) (nodeScore_nonneg78 hi peak j))
  obtain ⟨a, hlev, henergy⟩ := exists_box_supporting_plane78 (fun v => (H v : ℝ)) Z L
  have hres : (∑ j ∈ range 769,
      max 0 ((L : ℝ) - 7 * (∑ v ∈ Ico j (j + 120), (H v : ℝ)) - Z j) ^ 2) ≤
      ∑ j ∈ range 769, max 0 ((X j : ℝ) - Z j) ^ 2 := by
    refine sum_le_sum fun j hj => pow_le_pow_left₀ (le_max_left (0 : ℝ) _) (max_le_max_left 0 ?_) 2
    have h : (L : ℝ) ≤ 7 * (∑ v ∈ Ico j (j + 120), (H v : ℝ)) + X j := by
      exact_mod_cast hX j hj
    linarith only [h]
  have hsave := box_residual_le78 offsets node hinj hmem (fun j => (X j : ℝ)) Z
    (fun t => (Y t : ℝ)) (fun t => (z t : ℝ)) (fun j _ => Nat.cast_nonneg _)
    (fun j _ => hZ j) (fun t ht => ⟨Nat.cast_nonneg _, by exact_mod_cast hY t ht⟩)
    (fun t ht => ⟨Nat.cast_nonneg _, hz t ht⟩)
  simp only [← cast_box_sub78] at hsave
  have hcost : ∑ v ∈ range 888, (H v : ℝ) ^ 2 ≤ E := by exact_mod_cast hE
  have hnum : (6403 : ℝ) * (100000 * 6000 * 43200 * 1024 ^ 2) +
      200 * 100000 * (7 * 43200 * E + (∑ j ∈ range 769, (X j : ℝ) ^ 2) +
        ∑ t ∈ offsets, ((Y t - z t : ℕ) : ℝ) ^ 2) <
      200 * (2 * 3099999 * 43200 * 1024 * L + 100000 * ∑ t ∈ offsets, (Y t : ℝ) ^ 2) := by
    exact_mod_cast htest
  refine ⟨fun j => a j.toNat / 1024, ?_, ?_⟩
  · intro j hj
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (mem_Icc.mp hj).1
    have h := hlev n (mem_range.mpr (by have := (mem_Icc.mp hj).2; omega))
    simp only [Erdos530Gap103.sum_nodes, Int.toNat_natCast]
    have he : (∑ k ∈ range 769, gridWeight ((n : ℤ) - k) * (a k / 1024)) =
        (∑ k ∈ range 769, gridWeight ((n : ℤ) - k) * a k) / 1024 := by
      rw [sum_div]
      exact sum_congr rfl fun _ _ => by ring
    rw [he]
    dsimp only [Z] at h
    linarith only [h]
  · simp only [Erdos530Gap103.sum_nodes, Int.toNat_natCast]
    have he : (∑ j ∈ range 769, ∑ k ∈ range 769,
        a j / 1024 * (a k / 1024) * gridWeight ((j : ℤ) - k)) =
        (∑ j ∈ range 769, ∑ k ∈ range 769, a j * a k * gridWeight ((j : ℤ) - k)) / 1024 ^ 2 := by
      simp only [sum_div]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [he]
    linarith only [hnum, hcost, hres, hsave, henergy]

/-- The ordinary supporting-plane inequality (3) for the 77/78 grid.
The quadratic estimate is shared with the 102/103 proof. -/
theorem grid_supporting_plane_lower78 (u a Z : ℤ → ℝ) {A l : ℝ}
    (hu : ∀ j ∈ Icc (0 : ℤ) 768, 0 ≤ u j) (hl : 0 ≤ l)
    (hmass : A ≤ ∑ j ∈ Icc (0 : ℤ) 768, u j)
    (hlev : ∀ j ∈ Icc (0 : ℤ) 768, l ≤ Z j + ∑ k ∈ Icc (0 : ℤ) 768, gridWeight (j - k) * a k) :
    2 * A * l - ∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768, a j * a k * gridWeight (j - k) ≤
      (∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768, u j * u k * gridWeight (j - k)) +
      2 * ∑ j ∈ Icc (0 : ℤ) 768, u j * Z j := by
  have hsym (j k : ℤ) : gridWeight (j - k) = gridWeight (k - j) := by
    simp only [gridWeight, kernel, Int.cast_sub, abs_div, abs_sub_comm (j : ℝ) (k : ℝ)]
  have hpos (x : ℤ → ℝ) : 43200 / 6000 * (∑ j ∈ Icc (0 : ℤ) 768, x j ^ 2) ≤
      ∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768, x j * x k * gridWeight (j - k) := by
    simp only [Erdos530Gap103.sum_nodes]
    have he := gridEnergy_box78 (fun j : ℕ => x j)
    have hw := sum_nonneg (s := range 888) fun v _ =>
      sq_nonneg (∑ j ∈ range 769, boxEntry78 v j * x j)
    linarith only [he, hw]
  simpa using Erdos530Gap103.quadratic_lower (Icc (0 : ℤ) 768) (fun j k => gridWeight (j - k))
    (β := 43200 / 6000) (by norm_num) hsym hpos Z (fun _ => 0) hu hl hmass hlev 0

private theorem boxSum78_eq_window (H j : ℕ) :
    boxSum78 H j = ∑ v ∈ Ico j (j + 120), digit 16 H (v / 8) := by
  simp only [window_box_blocks78, boxSum78, knot78, Nat.add_right_comm (j / 8) 1]

/-- A passing centre interval supplies an ordinary supporting plane at the
level of one of its witnesses for each admissible peak. The second inequality
is strict because the checker uses a strict integer comparison. -/
theorem grid_plane_of_check78 {first last i : ℕ} {ws left right : List (ℕ × ℕ)}
    (hcheck : gridCheck78 first last ws left right = true) (hfirst : first ≤ i) (hil : i ≤ last)
    {peak : Option (Bool × ℤ)} (hpeak : Admissible i peak) :
    ∃ w ∈ ws, 0 < w.2 ∧ ∃ a : ℤ → ℝ,
      (∀ j ∈ Icc (0 : ℤ) 768, (w.2 : ℝ) / 6144000 ≤ sCoef * nodeScore i peak j +
        ∑ k ∈ Icc (0 : ℤ) 768, gridWeight (j - k) * a k) ∧
      32 + 15 / 1000 < 2 * (31 - 1 / 10 ^ 5) * ((w.2 : ℝ) / 6144000) -
        ∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768, a j * a k * gridWeight (j - k) := by
  obtain ⟨σ, p, hp, hscore⟩ := admissible_peak_represented78 hpeak
  obtain ⟨_, hlast, facts⟩ := facts_of_check78 hcheck
  obtain ⟨⟨H, L⟩, hw, l, e, hL, _, hlp, hpe, _, htest⟩ := facts σ p hp
  let lo := lo78 first
  let n := cnt78 first last
  let node (s : ℕ) := i - lo + s
  let X := x78 H L
  let Y := y78 first last lo H L
  let z := z78 lo (node78 (last + 1)) l e σ
  let E := 8 * ∑ v ∈ range 111, digit 16 H v ^ 2
  have hlo : lo ≤ first := by simp [lo, lo78_eq]
  have hmem (s : ℕ) (hs : s ∈ range n) : node s ∈ range 769 := by
    simp only [mem_range, n, cnt78_eq] at hs
    simp only [node, mem_range, lo, lo78_eq]
    omega
  have hz (s : ℕ) (_ : s ∈ range n) : (z s : ℝ) ≤ 6144000 * (sCoef * nodeScore i peak (node s)) := by
    have hn : (node s : ℤ) = (i : ℤ) + ((s : ℤ) - lo) := by dsimp [node]; omega
    rw [hn, hscore]
    exact z78_le_score hil hlast lo s σ hlp hpe
  change 20000000 * ∑ s ∈ range n, (Y s - z s) ^ 2 <
    400 * 3099999 * 43200 * 1024 * L + 20000000 * (∑ s ∈ range n, Y s ^ 2) -
      (6403 * (100000 * 6000 * 43200 * 1024 ^ 2) +
        20000000 * (7 * 43200 * E + ∑ j ∈ range 769, X j ^ 2)) at htest
  refine ⟨(H, L), hw, hL, grid_plane_of_box_test78 (range n) node
    (fun _ _ _ _ h => Nat.add_left_cancel h) hmem (hil.trans hlast) peak
    (fun v => digit 16 H (v / 8)) X Y z L E (norm_box_blocks78 (digit 16 H)).le ?_
    (fun s _ => y78_le hlo hfirst hil H L s) hz ?_⟩
  · intro j _
    rw [← boxSum78_eq_window]
    dsimp only [X, x78]
    omega
  · linarith only [Nat.lt_sub_iff_add_lt.mp htest]

/-- Inequality (3) for every admissible peak at every centre of a passing
interval, including the zero-profile row and peaks beyond the tabulated range. -/
theorem grid_lower_of_check78 {first last i : ℕ} {ws left right : List (ℕ × ℕ)}
    (hcheck : gridCheck78 first last ws left right = true) (hfirst : first ≤ i) (hil : i ≤ last)
    {peak : Option (Bool × ℤ)} (hpeak : Admissible i peak)
    (u : ℤ → ℝ) (hu : ∀ j ∈ Icc (0 : ℤ) 768, 0 ≤ u j)
    (hmass : 31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 768, u j) :
    32 + 15 / 1000 <
      (∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768, u j * u k * gridWeight (j - k)) +
        2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768, u j * nodeScore i peak j := by
  obtain ⟨w, _, _, a, hlev, hstrict⟩ := grid_plane_of_check78 hcheck hfirst hil hpeak
  have hlower := grid_supporting_plane_lower78 u a (fun j => sCoef * nodeScore i peak j)
    hu (by positivity) hmass hlev
  have hdot : ∑ j ∈ Icc (0 : ℤ) 768, u j * (sCoef * nodeScore i peak j) =
      sCoef * ∑ j ∈ Icc (0 : ℤ) 768, u j * nodeScore i peak j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hdot, ← mul_assoc] at hlower
  exact hstrict.trans_le hlower

end ErdosSwarm.Erdos530Gap78
