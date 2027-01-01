import ErdosSwarm.Erdos20FaceTags
import ErdosSwarm.Erdos20Growth

/-!
# A cubic lower bound for the growth rate with four petals

At step n the three entries have ranks n+2, n+1 and n. Attaching
faces and singletons updates the first entry. Adding a disjoint
star updates the second. The last entry records the previous second
entry. For the large root of r(r−1)(r−3) = 4 the vector
(r(r−1), r, 1) grows by a factor r at each step.
-/

namespace ErdosSwarm.Erdos20

open _root_.Erdos20 (f)
open Filter
open scoped ENNReal Topology

/-- Counts for the face construction, starting with seven edges,
three singletons and the empty set. -/
def faceCounts : ℕ → ℕ × ℕ × ℕ
  | 0 => (7, 3, 1)
  | n + 1 =>
    let p := faceCounts n
    (3*p.1 + 4*p.2.2, p.1 + p.2.1, p.2.1)

theorem faceCounts_pack (n : ℕ) :
    Pack 4 2 (n+2) (faceCounts n).1 ∧ Pack 4 3 (n+1) (faceCounts n).2.1 ∧
      Pack 4 3 n (faceCounts n).2.2 := by
  induction n with
  | zero => exact ⟨Pack.seven, Pack.singletons (by decide), Pack.empty (by decide) (by decide)⟩
  | succ n ih =>
    exact ⟨Pack.faceTags ih.1 ih.2.2, Pack.star (s := 3) (by decide) ih.1 ih.2.1, ih.2.1⟩

theorem faceCounts_lt_f {n : ℕ} (hn : 1 ≤ n) : (faceCounts n).2.2 < f n 4 :=
  (faceCounts_pack n).2.2.lt_f hn (by decide)

private theorem root_exists :
    ∃ r : ℝ, 3.4675 < r ∧ r < 3.47 ∧ r*(r-1)*(r-3) = 4 := by
  let p (x : ℝ) := x*(x-1)*(x-3)
  have h : Continuous p := by unfold p; fun_prop
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc (show (3.4675 : ℝ) ≤ 3.47 by norm_num)
    h.continuousOn (show (4 : ℝ) ∈ Set.Icc (p 3.4675) (p 3.47) by norm_num [p])
  refine ⟨r, hr.1.lt_of_ne ?_, hr.2.lt_of_ne ?_, e⟩
  · rintro rfl
    norm_num [p] at e
  · rintro rfl
    norm_num [p] at e

private theorem counts_lower {r : ℝ} (lo : 3.4675 < r) (hi : r < 3.47)
    (eq : r*(r-1)*(r-3) = 4) (n : ℕ) :
    4*r^n ≤ 5*(faceCounts n).2.2 := by
  have aux (k : ℕ) :
      4*r^k*(r*(r-1)) ≤ 5*(faceCounts k).1 ∧
      4*r^k*r ≤ 5*(faceCounts k).2.1 ∧
      4*r^k ≤ 5*(faceCounts k).2.2 := by
    induction k with
    | zero =>
      norm_num [faceCounts]
      constructor
      · nlinarith
      · linarith
    | succ k ih =>
      obtain ⟨a,b,c⟩ := ih
      rw [faceCounts, pow_succ]
      dsimp only
      push_cast
      exact ⟨by linarith only [a, c, congrArg (fun x => 4*r^k*x) eq],
        by linarith only [a,b], by linarith only [b]⟩
  exact (aux n).2.2

private theorem growth_lower {r : ℝ} (lo : 3.4675 < r)
    (lower : ∀ n : ℕ, 4*r^n ≤ 5*(faceCounts n).2.2) :
    ENNReal.ofReal r ≤ growthRate 4 := by
  have pos : 0 < r := by linarith
  have lim : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [sub_div, div_self (by positivity : (n : ℝ) ≠ 0)]
  have root := ENNReal.tendsto_ofReal
    ((tendsto_const_nhds (x := r)).rpow lim (.inl pos.ne'))
  rw [Real.rpow_one] at root
  apply le_of_tendsto root
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply le_trans _ (rankRoot_le_growthRate 4 hn)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h : (faceCounts (m+1)).2.2 ≤ f (m+1) 4 - 1 := by
    have := faceCounts_lt_f (n := m+1) hn
    omega
  have big : r^m ≤ (↑(f (m+1) 4 - 1 : ℕ) : ℝ) := by
    have b := lower (m+1)
    rw [pow_succ] at b
    have c := mul_le_mul_of_nonneg_left (show 5 ≤ 4*r by linarith) (pow_nonneg pos.le m)
    linarith only [b, c, (Nat.cast_le (α := ℝ)).mpr h]
  rw [rankRoot, Nat.cast_succ, add_sub_cancel_right, ← mul_one_div,
    Real.rpow_natCast_mul pos.le, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  simpa using ENNReal.ofReal_le_ofReal big

/-- Simultaneous finite-rank and asymptotic lower bounds for four petals. -/
theorem exists_face_rate :
    ∃ r : ℝ, 3.4675 < r ∧ r < 3.47 ∧ r*(r-1)*(r-3) = 4 ∧
      (∀ n : ℕ, 4*r^n ≤ 5*(faceCounts n).2.2) ∧ ENNReal.ofReal r ≤ growthRate 4 := by
  obtain ⟨r,lo,hi,e⟩ := root_exists
  have h := counts_lower lo hi e
  exact ⟨r,lo,hi,e,h,growth_lower lo h⟩

theorem face_rate_lt_growthRate_four : ENNReal.ofReal 3.4675 < growthRate 4 := by
  obtain ⟨r,lo,_,_,_,h⟩ := exists_face_rate
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr lo |>.trans_le h

end ErdosSwarm.Erdos20
