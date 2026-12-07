import FormalConjectures.ErdosProblems.«1084»

/-!
# Erdős Problem 1084: `f₁(n) = n - 1`

FC's `Erdos1084.f d n` is the largest number of unit-distance pairs among `n` points of `ℝ^d`
whose pairwise distances are at least `1`. On the line (`d = 1`) it equals `n - 1`
(`erdos_1084.variants.upper_d1`).

* Upper bound (`unitDistNum_le`, for every finite `s ⊆ ℝ^1`, separated or not): send a unit pair
  to its lower endpoint. The upper endpoint is the unique point one unit above it, so this is
  injective, and the topmost point of `s` is never a lower endpoint. Hence at most `#s - 1`.
* Lower bound: the points `0, 1, …, n - 1` are `1`-separated and have the `n - 1` unit pairs
  `{i, i + 1}`.
-/

namespace ErdosSwarm.Erdos1084

open Finset
open scoped EuclideanGeometry

/-- In `ℝ^1`, distance is the absolute difference of the coordinates. -/
theorem dist_eq_abs (x y : ℝ^1) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, Real.sqrt_sq_eq_abs]

/-- A point of `ℝ^1` is determined by its coordinate. -/
theorem eq_of_coord_eq {x y : ℝ^1} (h : x 0 = y 0) : x = y := by
  ext i
  fin_cases i
  exact h

/-- An unordered pair is the pair of the two components of its representative. -/
theorem mk_out {X : Type*} (z : Sym2 X) : s(z.out.1, z.out.2) = z := Quot.out_eq z

/-- The distance between the two components of the representative of `s(a, b)`. -/
theorem dist_out_mk {X : Type*} [MetricSpace X] (a b : X) :
    dist (s(a, b)).out.1 (s(a, b)).out.2 = dist a b := by
  rcases Sym2.eq_iff.1 (mk_out s(a, b)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

/-- On the line, any finite set has at most `#s - 1` unit-distance pairs. -/
theorem unitDistNum_le (s : Finset (ℝ^1)) : unitDistNum s ≤ #s - 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [unitDistNum]
  obtain ⟨t, hts, htmax⟩ := s.exists_max_image (fun x : ℝ^1 => x 0) hne
  let low : Sym2 (ℝ^1) → ℝ^1 := fun z => if z.out.1 0 ≤ z.out.2 0 then z.out.1 else z.out.2
  let high : Sym2 (ℝ^1) → ℝ^1 := fun z => if z.out.1 0 ≤ z.out.2 0 then z.out.2 else z.out.1
  have hlh : ∀ z : Sym2 (ℝ^1), s(low z, high z) = z := by
    intro z
    simp only [low, high]
    split_ifs
    · exact mk_out z
    · rw [Sym2.eq_swap]
      exact mk_out z
  have hunit : ∀ z : Sym2 (ℝ^1), dist z.out.1 z.out.2 = 1 → high z 0 = low z 0 + 1 := by
    intro z hz
    rw [dist_eq_abs] at hz
    simp only [low, high]
    split_ifs with h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hz
      linarith
    · rw [abs_of_nonneg (by linarith)] at hz
      linarith
  have hmem : ∀ z ∈ s.sym2, low z ∈ s ∧ high z ∈ s := by
    intro z hz
    rw [Finset.mem_sym2_iff] at hz
    have h1 := hz _ (Sym2.out_fst_mem z)
    have h2 := hz _ (Sym2.out_snd_mem z)
    simp only [low, high]
    split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hcard : unitDistNum s ≤ #(s.erase t) := by
    unfold unitDistNum
    refine Finset.card_le_card_of_injOn low (fun z hz => ?_) (fun z1 hz1 z2 hz2 he => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hz
      obtain ⟨h1, h2⟩ := hmem z hz.1
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => ?_, h1⟩)
      have e := hunit z hz.2
      have m := htmax _ h2
      rw [h] at e
      linarith
    · rw [Finset.mem_coe, Finset.mem_filter] at hz1 hz2
      have e1 := hunit z1 hz1.2
      have e2 := hunit z2 hz2.2
      have hh : high z1 = high z2 := eq_of_coord_eq (by rw [e1, e2, he])
      rw [← hlh z1, ← hlh z2, he, hh]
  rwa [Finset.card_erase_of_mem hts] at hcard

/-- The point `i` of the line. -/
noncomputable def pt (i : ℕ) : ℝ^1 := EuclideanSpace.single 0 (i : ℝ)

@[simp] theorem pt_apply (i : ℕ) : pt i 0 = i := by simp [pt]

theorem dist_pt (i j : ℕ) : dist (pt i) (pt j) = |(i : ℝ) - j| := by
  rw [dist_eq_abs, pt_apply, pt_apply]

theorem pt_injective : Function.Injective pt := fun i j h => by
  have := congrArg (fun x : ℝ^1 => x 0) h
  simpa using this

/-- The `n` points `0, 1, …, n - 1` of the line. -/
noncomputable def line (n : ℕ) : Finset (ℝ^1) := (range n).image pt

theorem card_line (n : ℕ) : #(line n) = n := by
  rw [line, card_image_of_injective _ pt_injective, card_range]

theorem isSeparated_line (n : ℕ) : Metric.IsSeparated' 1 (line n : Set (ℝ^1)) := by
  intro x hx y hy hxy
  simp only [line, coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx hy
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨j, -, rfl⟩ := hy
  have hij : i ≠ j := fun h => hxy (h ▸ rfl)
  rw [edist_dist, dist_pt, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The points `0, 1, …, n - 1` have the `n - 1` unit pairs `{i, i + 1}`. -/
theorem le_unitDistNum_line (n : ℕ) : n - 1 ≤ unitDistNum (line n) := by
  classical
  have h : #(range (n - 1)) ≤ unitDistNum (line n) := by
    unfold unitDistNum
    refine card_le_card_of_injOn (fun i => s(pt i, pt (i + 1))) (fun i hi => ?_)
      (fun i _ j _ h => ?_)
    · rw [mem_coe, mem_range] at hi
      rw [mem_coe, mem_filter, mem_sym2_iff]
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [Sym2.mem_iff] at ha
        rcases ha with rfl | rfl <;> exact mem_image_of_mem _ (mem_range.2 (by omega))
      · rw [dist_out_mk, dist_pt]
        push_cast
        norm_num
    · rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact pt_injective h1
      · have := pt_injective h1
        have := pt_injective h2
        omega
  simpa using h

/-- `f₁(n) = n - 1`: FC's `erdos_1084.variants.upper_d1`. -/
theorem f_one (n : ℕ) : _root_.Erdos1084.f 1 n = n - 1 := by
  have hle : ∀ s : Finset (ℝ^1),
      (⨆ (_ : #s = n) (_ : Metric.IsSeparated' 1 (s : Set (ℝ^1))), unitDistNum s) ≤ n - 1 := by
    intro s
    refine ciSup_le' fun hs => ciSup_le' fun _ => ?_
    rw [← hs]
    exact unitDistNum_le s
  unfold _root_.Erdos1084.f
  refine le_antisymm (ciSup_le' hle) ?_
  refine le_ciSup_of_le ⟨n - 1, ?_⟩ (line n) ?_
  · rintro _ ⟨s, rfl⟩
    exact hle s
  refine le_ciSup_of_le (Set.finite_range _).bddAbove (card_line n) ?_
  refine le_ciSup_of_le (Set.finite_range _).bddAbove (isSeparated_line n) ?_
  exact le_unitDistNum_line n

end ErdosSwarm.Erdos1084
