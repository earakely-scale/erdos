import ErdosSwarm.Erdos1084Line

/-!
# Erdős Problem 1084: `f₂(n) < 3n`

FC's `Erdos1084.f d n` is the largest number of unit-distance pairs among `n` points of `ℝ^d`
whose pairwise distances are at least `1`. FC's `erdos_1084.variants.easy_upper_d2` says
`f₂(n) < 3n` for `n ≠ 0`. We prove the slightly stronger `f₂(n) ≤ 3(n - 1)`.

* Identify `ℝ^2` with `ℂ` (`toC`). Call a nonzero `z` *up* if `0 < im z`, or `im z = 0` and
  `0 < re z`; exactly one of `z`, `-z` is up, and an up vector has argument in `[0, π)`.
* Orient every unit pair `{a, b}` from `low` to `high` so that `high - low` is up.
* At most three unit vectors that are up have pairwise distance at least `1`
  (`card_up_neighbours_le_three`): two unit vectors whose arguments differ by less than `π/3` are
  less than `1` apart (`norm_sub_lt_one`), so the bins `⌊arg / (π/3)⌋ ∈ {0, 1, 2}` separate them.
* The topmost point `t` (largest `(y₁, y₀)` lexicographically) is never a `low` endpoint. So each
  unit pair is determined by its `low ∈ s \ {t}` and one of at most three `high`s, and
  `unitDistNum s ≤ 3 (#s - 1)` (`unitDistNum_le_plane`).
-/

namespace ErdosSwarm.Erdos1084

open Finset Real
open scoped EuclideanGeometry

/-- A point of the plane as a complex number. -/
def toC (v : ℝ^2) : ℂ := ⟨v 0, v 1⟩

theorem toC_sub (v w : ℝ^2) : toC (v - w) = toC v - toC w := by
  apply Complex.ext <;> simp [toC]

theorem norm_toC (v : ℝ^2) : ‖toC v‖ = ‖v‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [toC, Real.norm_eq_abs, sq]

theorem dist_eq_norm_toC (v w : ℝ^2) : dist v w = ‖toC v - toC w‖ := by
  rw [dist_eq_norm, ← norm_toC, toC_sub]

/-- `z` points into the open upper half-plane or along the positive real axis. -/
def Up (z : ℂ) : Prop := 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)

/-- An up vector has argument in `[0, π)`. -/
theorem arg_mem_of_up {z : ℂ} (h : Up z) : 0 ≤ Complex.arg z ∧ Complex.arg z < π := by
  refine ⟨Complex.arg_nonneg_iff.2 ?_, Complex.arg_lt_pi_iff.2 ?_⟩
  · rcases h with h | ⟨h, -⟩
    · exact h.le
    · exact h.ge
  · rcases h with h | ⟨-, h⟩
    · exact Or.inr h.ne'
    · exact Or.inl h.le

/-- One of `z`, `-z` is up when `z ≠ 0`. -/
theorem up_or_up_neg {z : ℂ} (hz : z ≠ 0) : Up z ∨ Up (-z) := by
  unfold Up
  simp only [Complex.neg_im, Complex.neg_re]
  rcases lt_trichotomy z.im 0 with h | h | h
  · exact Or.inr (Or.inl (by linarith))
  · rcases lt_trichotomy z.re 0 with h' | h' | h'
    · exact Or.inr (Or.inr ⟨by rw [h]; simp, by linarith⟩)
    · exact absurd (Complex.ext h' h) hz
    · exact Or.inl (Or.inr ⟨h, h'⟩)
  · exact Or.inl (Or.inl h)

/-- Two unit vectors whose arguments differ by less than `π / 3` are less than `1` apart. -/
theorem norm_sub_lt_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : |Complex.arg u - Complex.arg v| < π / 3) : ‖u - v‖ < 1 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have cu := Complex.cos_arg hu0
  have su := Complex.sin_arg u
  have cv := Complex.cos_arg hv0
  have sv := Complex.sin_arg v
  rw [hu, div_one] at cu su
  rw [hv, div_one] at cv sv
  have hcos : 1 / 2 < Real.cos (Complex.arg u - Complex.arg v) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h
  rw [Real.cos_sub] at hcos
  have hsq : ‖u - v‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    rw [← cu, ← su, ← cv, ← sv]
    nlinarith [Real.sin_sq_add_cos_sq (Complex.arg u), Real.sin_sq_add_cos_sq (Complex.arg v)]
  by_contra hc
  have hc' := not_lt.1 hc
  nlinarith

open scoped Classical in
/-- In a `1`-separated set, at most three points lie at distance `1` from `x` in an up
direction. -/
theorem card_up_neighbours_le_three {s : Finset (ℝ^2)}
    (hs : Metric.IsSeparated' 1 (s : Set (ℝ^2))) (x : ℝ^2) :
    #{y ∈ s | dist y x = 1 ∧ Up (toC y - toC x)} ≤ 3 := by
  classical
  have h3 : 0 < π / 3 := by positivity
  let bin : ℝ^2 → ℕ := fun y => ⌊Complex.arg (toC y - toC x) / (π / 3)⌋₊
  calc #{y ∈ s | dist y x = 1 ∧ Up (toC y - toC x)} ≤ #(range 3) := by
        refine card_le_card_of_injOn bin (fun y hy => ?_) (fun y hy y' hy' he => ?_)
        · rw [mem_coe, mem_filter] at hy
          obtain ⟨h0, hπ⟩ := arg_mem_of_up hy.2.2
          rw [mem_coe, mem_range]
          apply (Nat.floor_lt (div_nonneg h0 h3.le)).2
          rw [div_lt_iff₀ h3]
          push_cast
          linarith
        · rw [mem_coe, mem_filter] at hy hy'
          by_contra hne
          have hsep : 1 ≤ edist y y' := hs (mem_coe.2 hy.1) (mem_coe.2 hy'.1) hne
          rw [edist_dist, ENNReal.one_le_ofReal] at hsep
          obtain ⟨a0, -⟩ := arg_mem_of_up hy.2.2
          obtain ⟨b0, -⟩ := arg_mem_of_up hy'.2.2
          set a := Complex.arg (toC y - toC x)
          set b := Complex.arg (toC y' - toC x)
          have ha := Nat.floor_le (div_nonneg a0 h3.le)
          have ha' := Nat.lt_floor_add_one (a / (π / 3))
          have hb := Nat.floor_le (div_nonneg b0 h3.le)
          have hb' := Nat.lt_floor_add_one (b / (π / 3))
          have he' : (⌊a / (π / 3)⌋₊ : ℝ) = ⌊b / (π / 3)⌋₊ := by exact_mod_cast he
          have hab : |a / (π / 3) - b / (π / 3)| < 1 := by
            rw [abs_lt]
            constructor <;> linarith
          have hab' : |a - b| < π / 3 := by
            rw [← sub_div, abs_div, abs_of_pos h3, div_lt_one h3] at hab
            exact hab
          have hu : ‖toC y - toC x‖ = 1 := by rw [← dist_eq_norm_toC]; exact hy.2.1
          have hv : ‖toC y' - toC x‖ = 1 := by rw [← dist_eq_norm_toC]; exact hy'.2.1
          have hlt := norm_sub_lt_one hu hv hab'
          rw [sub_sub_sub_cancel_right, ← dist_eq_norm_toC] at hlt
          linarith
    _ = 3 := card_range 3

/-- A `1`-separated finite set in the plane has at most `3 (#s - 1)` unit-distance pairs. -/
theorem unitDistNum_le_plane (s : Finset (ℝ^2)) (hs : Metric.IsSeparated' 1 (s : Set (ℝ^2))) :
    unitDistNum s ≤ 3 * (#s - 1) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [unitDistNum]
  obtain ⟨t, hts, htmax⟩ := s.exists_max_image (fun y : ℝ^2 => toLex (y 1, y 0)) hne
  let low : Sym2 (ℝ^2) → ℝ^2 := fun z =>
    if Up (toC z.out.2 - toC z.out.1) then z.out.1 else z.out.2
  let high : Sym2 (ℝ^2) → ℝ^2 := fun z =>
    if Up (toC z.out.2 - toC z.out.1) then z.out.2 else z.out.1
  have hlh : ∀ z : Sym2 (ℝ^2), s(low z, high z) = z := by
    intro z
    simp only [low, high]
    split_ifs
    · exact mk_out z
    · rw [Sym2.eq_swap]
      exact mk_out z
  have hdist : ∀ z : Sym2 (ℝ^2), dist (high z) (low z) = dist z.out.1 z.out.2 := by
    intro z
    simp only [low, high]
    split_ifs
    · exact dist_comm _ _
    · rfl
  have hup : ∀ z : Sym2 (ℝ^2), dist z.out.1 z.out.2 = 1 →
      Up (toC (high z) - toC (low z)) := by
    intro z hz
    simp only [low, high]
    split_ifs with h
    · exact h
    · have hne : toC z.out.2 - toC z.out.1 ≠ 0 := by
        intro h0
        rw [dist_comm, dist_eq_norm_toC, h0, norm_zero] at hz
        exact zero_ne_one hz
      rcases up_or_up_neg hne with h' | h'
      · exact absurd h' h
      · rwa [neg_sub] at h'
  have hmem : ∀ z ∈ s.sym2, low z ∈ s ∧ high z ∈ s := by
    intro z hz
    rw [Finset.mem_sym2_iff] at hz
    have h1 := hz _ (Sym2.out_fst_mem z)
    have h2 := hz _ (Sym2.out_snd_mem z)
    simp only [low, high]
    split_ifs <;> exact ⟨by assumption, by assumption⟩
  have htop : ∀ y ∈ s, ¬ Up (toC y - toC t) := by
    intro y hy h
    have hle := htmax y hy
    rw [Prod.Lex.le_iff] at hle
    simp only [Up, toC, Complex.sub_im, Complex.sub_re] at h
    simp only [ofLex_toLex] at hle
    rcases hle with h1 | ⟨h1, h2⟩ <;> rcases h with h | ⟨h, h'⟩ <;> linarith
  unfold unitDistNum
  calc #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1} ≤ 3 * #(s.erase t) := by
        refine card_le_mul_card_image_of_maps_to (f := low) (fun z hz => ?_) 3
          (fun x _ => ?_)
        · rw [mem_filter] at hz
          obtain ⟨h1, h2⟩ := hmem z hz.1
          refine mem_erase.2 ⟨fun h => htop _ h2 ?_, h1⟩
          rw [← h]
          exact hup z hz.2
        · calc #{z ∈ {p ∈ s.sym2 | dist p.out.1 p.out.2 = 1} | low z = x}
              ≤ #{y ∈ s | dist y x = 1 ∧ Up (toC y - toC x)} := by
                refine card_le_card_of_injOn high (fun z hz => ?_)
                  (fun z1 hz1 z2 hz2 he => ?_)
                · rw [mem_coe, mem_filter, mem_filter] at hz
                  rw [mem_coe, mem_filter]
                  obtain ⟨⟨hz1, hz2⟩, hzx⟩ := hz
                  refine ⟨(hmem z hz1).2, ?_, ?_⟩
                  · rw [← hzx, hdist]
                    exact hz2
                  · rw [← hzx]
                    exact hup z hz2
                · rw [mem_coe, mem_filter] at hz1 hz2
                  rw [← hlh z1, ← hlh z2, hz1.2, hz2.2, he]
            _ ≤ 3 := card_up_neighbours_le_three hs x
    _ = 3 * (#s - 1) := by rw [card_erase_of_mem hts]

/-- `f₂(n) ≤ 3 (n - 1)`. -/
theorem f_two_le (n : ℕ) : _root_.Erdos1084.f 2 n ≤ 3 * (n - 1) := by
  unfold _root_.Erdos1084.f
  refine ciSup_le' fun s => ciSup_le' fun hs => ciSup_le' fun hsep => ?_
  rw [← hs]
  exact unitDistNum_le_plane s hsep

/-- `f₂(n) < 3n` for `n ≠ 0`: FC's `erdos_1084.variants.easy_upper_d2`. -/
theorem f_two_lt {n : ℕ} (hn : n ≠ 0) : _root_.Erdos1084.f 2 n < 3 * n := by
  have := f_two_le n
  omega

end ErdosSwarm.Erdos1084
