import FormalConjectures.ErdosProblems.«652»

/-!
# The trivial case `R(x₁) = 1` of Erdős problem 652

Formal Conjectures states `erdos_652.variants.first`: for every `n ≥ 2` some set of `n` points
in the plane has a point that determines exactly one distance to the other points. Its docstring
calls this trivial. We take the origin together with `n - 1` distinct points
`(cos (1 / (k + 1)), sin (1 / (k + 1)))` of the unit circle, `k < n - 1`. The angles
`1 / (k + 1)` lie in `[0, π]`, where the cosine is injective, so the points are distinct. Every
one of them has distance `1` from the origin.
-/

namespace ErdosSwarm.Erdos652

open scoped EuclideanGeometry

/-- The point of the unit circle at angle `1 / (k + 1)`. -/
noncomputable def circlePt (k : ℕ) : ℝ² :=
  !₂[Real.cos (1 / ((k : ℝ) + 1)), Real.sin (1 / ((k : ℝ) + 1))]

theorem norm_circlePt (k : ℕ) : ‖circlePt k‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [circlePt, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

theorem angle_mem_Icc (k : ℕ) : 1 / ((k : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
  refine ⟨by positivity, ?_⟩
  have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  linarith [Real.pi_gt_three]

theorem circlePt_injective : Function.Injective circlePt := by
  intro a b h
  have h0 : Real.cos (1 / ((a : ℝ) + 1)) = Real.cos (1 / ((b : ℝ) + 1)) := by
    simpa [circlePt] using congrArg (fun p : ℝ² => p 0) h
  have h1 := Real.injOn_cos (angle_mem_Icc a) (angle_mem_Icc b) h0
  simpa using h1

/-- `erdos_652.variants.first`: for `n ≥ 2` there are `n` points in the plane, one of which
determines exactly one distance to the others. -/
theorem first (n : ℕ) (hn : 2 ≤ n) :
    ∃ points : Finset ℝ², points.card = n ∧
      ∃ point ∈ points, distinctDistancesFrom points point = 1 := by
  set T : Finset ℝ² := (Finset.range (n - 1)).map ⟨circlePt, circlePt_injective⟩ with hTdef
  have h0 : (0 : ℝ²) ∉ T := by
    intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_map.1 h
    have := norm_circlePt k
    rw [show circlePt k = 0 from hk, norm_zero] at this
    exact zero_ne_one this
  have hT : T.Nonempty := by
    rw [hTdef, Finset.map_nonempty, Finset.nonempty_range_iff]
    omega
  refine ⟨insert 0 T, ?_, 0, Finset.mem_insert_self _ _, ?_⟩
  · rw [Finset.card_insert_of_notMem h0, hTdef, Finset.card_map, Finset.card_range]
    omega
  · have hconst : T.image (fun x => dist x (0 : ℝ²)) = T.image (fun _ => (1 : ℝ)) := by
      refine Finset.image_congr fun x hx => ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hx
      simp [dist_zero_right, norm_circlePt]
    have key : (T.image fun x => dist x (0 : ℝ²)).card = 1 := by
      rw [hconst, Finset.image_const hT, Finset.card_singleton]
    -- `distinctDistancesFrom` erases with a classical `DecidableEq` instance.
    unfold distinctDistancesFrom
    convert key using 3
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hx, h | h⟩
      · exact absurd h hx
      · exact h
    · intro h
      exact ⟨fun hx => h0 (hx ▸ h), Or.inr h⟩

end ErdosSwarm.Erdos652
