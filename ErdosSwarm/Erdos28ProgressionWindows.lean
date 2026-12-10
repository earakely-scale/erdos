import ErdosSwarm.Erdos28FiniteObstruction
import ErdosSwarm.Erdos28Windows

/-!
# An interval and a progression as a witness for Erdős #28

Take the integers below `d` together with the progression `H, H + d, H + 2d, …`,
where `d ≥ 1` and `H ≥ 2d - 1`. For each `n ≥ H`, division of `n - H` by `d`
gives one mixed pair in each order. Two progression terms can sum to
`n = 2H + td` in exactly `t + 1` orders. Thus for `B ≥ 2` this witness first
exceeds the cap at `2H + (B - 2)d` on the window starting at `H`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- The initial interval below `d` together with the progression from `H` of step `d`. -/
def intervalProgression (H d : ℕ) : Set ℕ :=
  Set.Iio d ∪ Set.range (fun k : ℕ => H + k * d)

private theorem sumRep_intervalProgression_eq_add_two {H d n : ℕ}
    (hd : 0 < d) (hH : 2 * d - 1 ≤ H) (hn : H ≤ n) :
    sumRep (intervalProgression H d) n = sumRep (Set.range (fun k : ℕ => H + k * d)) n + 2 := by
  classical
  let P := Set.range (fun k : ℕ => H + k * d)
  let r := (n - H) % d
  let s := H + (n - H) / d * d
  have hr : r < d := Nat.mod_lt _ hd
  have hs : s ∈ P := ⟨(n - H) / d, rfl⟩
  have hrs : r + s = n := by
    have h := Nat.mod_add_div' (n - H) d
    dsimp [r, s]
    omega
  have mixed {a b : ℕ} (ha : a < d) (hb : b ∈ P) (hab : a + b = n) : a = r ∧ b = s := by
    obtain ⟨k, rfl⟩ := hb
    change a + (H + k * d) = n at hab
    have hdiff : n - H = a + k * d := by omega
    have hra : r = a := by simp [r, hdiff, Nat.mod_eq_of_lt ha]
    exact ⟨hra.symm, by change H + k * d = s; omega⟩
  have hrP : r ∉ P := by
    rintro ⟨k, hk⟩
    change H + k * d = r at hk
    omega
  let Q := (antidiagonal n).filter (fun p : ℕ × ℕ => p.1 ∈ P ∧ p.2 ∈ P)
  have hpairs : (antidiagonal n).filter
      (fun p : ℕ × ℕ => p.1 ∈ intervalProgression H d ∧ p.2 ∈ intervalProgression H d) =
      insert (r, s) (insert (s, r) Q) := by
    ext ⟨a, b⟩
    simp only [Q, mem_filter, HasAntidiagonal.mem_antidiagonal, mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, ha | ha, hb | hb⟩
      · change a < d at ha
        change b < d at hb
        omega
      · exact Or.inl (mixed ha hb hab)
      · exact Or.inr (Or.inl (mixed hb ha ((Nat.add_comm b a).trans hab)).symm)
      · exact Or.inr (Or.inr ⟨hab, ha, hb⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hab, ha, hb⟩)
      · exact ⟨hrs, Or.inl hr, Or.inr hs⟩
      · exact ⟨(Nat.add_comm s r).trans hrs, Or.inr hs, Or.inl hr⟩
      · exact ⟨hab, Or.inr ha, Or.inr hb⟩
  have hsrQ : (s, r) ∉ Q := fun h => hrP (mem_filter.mp h).2.2
  have hrsQ : (r, s) ∉ insert (s, r) Q := by
    intro h
    rcases mem_insert.mp h with heq | hQ
    · exact hrP ((Prod.mk.inj heq).1 ▸ hs)
    · exact hrP (mem_filter.mp hQ).2.1
  rw [sumRep_def, hpairs, card_insert_of_notMem hrsQ, card_insert_of_notMem hsrQ, sumRep_def]

private theorem sumRep_progression_at (H t : ℕ) {d : ℕ} (hd : 0 < d) :
    sumRep (Set.range (fun k : ℕ => H + k * d)) (2 * H + t * d) = t + 1 := by
  classical
  let f (i : ℕ) := H + i * d
  have hf : Function.Injective f := fun _ _ h => Nat.mul_right_cancel hd (Nat.add_left_cancel h)
  rw [sumRep_def, ← Finset.Nat.card_antidiagonal t]
  symm
  refine card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    have hsum : i + j = t := mem_antidiagonal.mp hij
    refine mem_filter.mpr ⟨mem_antidiagonal.mpr ?_, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    change H + i * d + (H + j * d) = 2 * H + t * d
    rw [← hsum, Nat.add_mul]
    omega
  · intro p _ q _ heq
    exact Prod.ext (hf (Prod.mk.inj heq).1) (hf (Prod.mk.inj heq).2)
  · rintro ⟨a, b⟩ h
    obtain ⟨hab, ⟨i, rfl⟩, ⟨j, rfl⟩⟩ := mem_filter.mp h
    refine ⟨(i, j), mem_antidiagonal.mpr ?_, rfl⟩
    have hsum : H + i * d + (H + j * d) = 2 * H + t * d := mem_antidiagonal.mp hab
    change i + j = t
    apply Nat.mul_right_cancel hd
    rw [Nat.add_mul]
    omega

/-- At `2 * H + t * d`, the progression contributes `t + 1` pairs in addition to the mixed two. -/
theorem sumRep_intervalProgression_at {H d : ℕ} (hd : 0 < d) (hH : 2 * d - 1 ≤ H) (t : ℕ) :
    sumRep (intervalProgression H d) (2 * H + t * d) = t + 3 := by
  rw [sumRep_intervalProgression_eq_add_two hd hH (by omega), sumRep_progression_at H t hd]

/-- The ordered representation count at every target from `H` onwards. -/
theorem sumRep_intervalProgression {H d n : ℕ} (hd : 0 < d) (hH : 2 * d - 1 ≤ H) (hn : H ≤ n) :
    sumRep (intervalProgression H d) n =
      if 2 * H ≤ n ∧ d ∣ n - 2 * H then (n - 2 * H) / d + 3 else 2 := by
  split_ifs with hex
  · have heq : n = 2 * H + (n - 2 * H) / d * d := by
      rw [Nat.div_mul_cancel hex.2]
      omega
    exact (congrArg (sumRep (intervalProgression H d)) heq).trans
      (sumRep_intervalProgression_at hd hH _)
  · rw [sumRep_intervalProgression_eq_add_two hd hH hn]
    suffices hz : sumRep (Set.range (fun k : ℕ => H + k * d)) n = 0 by rw [hz]
    apply (Erdos28.sumRep_eq_zero_iff_not_mem_add _ _).mpr
    rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hab⟩
    change H + i * d + (H + j * d) = n at hab
    apply hex
    refine ⟨by omega, i + j, ?_⟩
    rw [Nat.mul_add, Nat.mul_comm d i, Nat.mul_comm d j]
    omega

/-- The first target from `H` where this witness exceeds the cap `B ≥ 2` has `B + 1` pairs. -/
theorem sumRep_intervalProgression_endpoint {H d B : ℕ} (hd : 0 < d) (hH : 2 * d - 1 ≤ H)
    (hB : 2 ≤ B) :
    sumRep (intervalProgression H d) (2 * H + (B - 2) * d) = B + 1 := by
  rw [sumRep_intervalProgression_at hd hH]
  omega

/-- Truncating the interval and progression to `[0,N]` gives a witness for every window ending
strictly before `2 * H + (B - 2) * d`, including empty windows. -/
theorem feasible_intervalProgression {H d B N : ℕ} (hd : 0 < d) (hH : 2 * d - 1 ≤ H)
    (hB : 2 ≤ B) (hN : N < 2 * H + (B - 2) * d) : Feasible H B N := by
  classical
  let S := (range (N + 1)).filter (· ∈ intervalProgression H d)
  refine ⟨S, filter_subset _ _, fun n hn hnN => ?_⟩
  have hagree (a : ℕ) (ha : a ≤ n) : a ∈ (S : Set ℕ) ↔ a ∈ intervalProgression H d := by
    simp [S, ha.trans hnN]
  rw [Erdos28.sumRep_congr_Iic hagree, sumRep_intervalProgression hd hH hn]
  split_ifs with hex
  · have hlt : (n - 2 * H) / d * d < (B - 2) * d := by
      rw [Nat.div_mul_cancel hex.2]
      omega
    have hq := (Nat.mul_lt_mul_right hd).mp hlt
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), by omega⟩
  · omega

/-- Taking the largest admissible step `(H + 1) / 2` gives a window bound in `H` and `B`. -/
theorem feasible_of_lt_progression_bound {H B N : ℕ} (hH : 1 ≤ H) (hB : 2 ≤ B)
    (hN : N < 2 * H + (B - 2) * ((H + 1) / 2)) : Feasible H B N :=
  feasible_intervalProgression (by omega) (by omega) hB hN

/-- Every infeasible end, and hence the first one if it exists, is at least this large. -/
theorem progression_bound_le_of_not_feasible {H B N : ℕ} (hH : 1 ≤ H) (hB : 2 ≤ B)
    (hN : ¬ Feasible H B N) : 2 * H + (B - 2) * ((H + 1) / 2) ≤ N :=
  le_of_not_gt fun hlt => hN (feasible_of_lt_progression_bound hH hB hlt)

end ErdosSwarm.Erdos28Windows
