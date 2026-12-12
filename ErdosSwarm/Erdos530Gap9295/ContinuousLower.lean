import ErdosSwarm.Erdos530Gap9295.Data
import ErdosSwarm.Erdos530Gap93.ContinuousLower

/-!
# G4′–G5′ at the even lengths `n ≥ 300` (Erdős #530, 0.9295 row)

Brief G4′–G5′ of `Erdos530Gap9295/PLAN.md`: `continuous_lower : AllRows → ContinuousLower`,
against `Data.lean` (gain `β = 2721/10000`, `300 ≤ n`, `2 ∣ n`, `R = n/240`).

This is Gap93's `ContinuousLower.lean`. Its proof uses the rows of one length `n` only through
the cost bound `rowCost n i s c ≤ n − 240β`, and passes `288 ≤ n`, `8 ∣ n` through to
`AllRows`. Here the three steps that read the rows are stated for one length and any gain
`g` (`RowsAt n g`): `row_bound` (rescaling and reflection), `phase_lower` (the row
inequality at one phase) and `continuous_lower_at` (averaging over the phase). Everything
else is Gap93's `ContinuousLowerProof`, used unchanged: `row_lower` (6) with the positive
semidefinite broad part, `localRow_rev`, `phaseWeight_eq_localRow`, `fiber_sum`,
`integral_kernel_floor` and `intervalIntegrable_phaseWeight`.
-/

namespace ErdosSwarm.Erdos530Gap9295

open Finset MeasureTheory
open ErdosSwarm.Erdos530Gap93 (Nodes K W rowCost localRow localWeight node phaseWeight)
open ErdosSwarm.Erdos530Gap93.ContinuousLowerProof (row_lower localRow_rev dist_rev node_mem
  phaseCenter phaseCenter_le phaseWeight_eq_localRow ndx ndx_val fiber_sum
  integral_kernel_floor intervalIntegrable_phaseWeight)

namespace ContinuousLowerProof

noncomputable section

/-- Rows of length `n` with gain `g` at every center `2 i ≤ n` and image center `s ≤ n`. -/
def RowsAt (n : ℕ) (g : ℝ) : Prop :=
  ∀ i s : ℕ, 2 * i ≤ n → s ≤ n → ∃ c : Nodes n → ℝ, rowCost n i s c ≤ n - 240 * g

theorem rowsAt_of_allRows (hr : AllRows) {n : ℕ} (hn : 300 ≤ n) (h2 : 2 ∣ n) :
    RowsAt n beta :=
  fun i s hi hs => hr n i s hn h2 hi hs

/-- Gap93's `row_bound` for one length `n` and gain `g`: the rows rescaled to node masses
`X` (`R = n/240`), at every center. -/
theorem row_bound {n : ℕ} {g : ℝ} (hr : RowsAt n g) {i s : ℕ} (hi : i ≤ n) (hs : s ≤ n)
    (X : Nodes n → ℝ) (hX : ∀ j, 0 ≤ X j) :
    2 * ∑ j, X j - n / 240 + g ≤
      240 * (∑ j : Nodes n, ∑ k : Nodes n, X j * X k * K (Nat.dist j.val k.val)) +
        ∑ j, localRow n i s j * X j := by
  have key : ∀ i s : ℕ, 2 * i ≤ n → s ≤ n → ∀ X : Nodes n → ℝ, (∀ j, 0 ≤ X j) →
      2 * ∑ j, X j - n / 240 + g ≤
        240 * (∑ j : Nodes n, ∑ k : Nodes n, X j * X k * K (Nat.dist j.val k.val)) +
          ∑ j, localRow n i s j * X j := by
    intro i s hi hs X hX
    obtain ⟨c, hc⟩ := hr i s hi hs
    have h := row_lower n i s c (fun j => 240 * X j) (fun j => by have := hX j; positivity)
    have e1 : ∑ j, (240 : ℝ) * X j = 240 * ∑ j, X j := by rw [mul_sum]
    have e2 : ∑ j : Nodes n, ∑ k : Nodes n, 240 * X j * (240 * X k) * K (Nat.dist j.val k.val) =
        240 * 240 * ∑ j : Nodes n, ∑ k : Nodes n, X j * X k * K (Nat.dist j.val k.val) := by
      simp only [mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    have e3 : ∑ j, localRow n i s j * (240 * X j) = 240 * ∑ j, localRow n i s j * X j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e1, e2, e3] at h
    linarith
  by_cases h2 : 2 * i ≤ n
  · exact key i s h2 hs X hX
  · have h := key (n - i) (n - s) (by omega) (Nat.sub_le _ _) (fun j => X (Fin.rev j))
      (fun j => hX _)
    have e1 : ∑ j : Nodes n, X (Fin.rev j) = ∑ j, X j := Equiv.sum_comp Fin.revPerm X
    have e2 : ∑ j : Nodes n, ∑ k : Nodes n, X (Fin.rev j) * X (Fin.rev k) *
        K (Nat.dist j.val k.val) = ∑ j : Nodes n, ∑ k : Nodes n, X j * X k *
          K (Nat.dist j.val k.val) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp Fin.revPerm]
      refine sum_congr rfl fun k _ => ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev, dist_rev]
    have e3 : ∑ j : Nodes n, localRow n (n - i) (n - s) j * X (Fin.rev j) =
        ∑ j, localRow n i s j * X j := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine sum_congr rfl fun j _ => ?_
      simp only [Fin.revPerm_apply, Fin.rev_rev, localRow_rev hi hs]
    rw [e1, e2, e3] at h
    exact h

/-- Gap93's `phase_lower` for one length `n` and gain `g`: the row inequality at one phase
`v`, for the rounded masses. -/
theorem phase_lower {n : ℕ} {g : ℝ} (hr : RowsAt n g) {neg : Bool}
    {c v y : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (hy : y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240))
    (hgy : Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240))
    (hy' : neg = true → ((⌊240 * y + v⌋ : ℤ) : ℝ) ≠ 240 * y + v)
    {S : Finset ℕ} {z mass : ℕ → ℝ} (hz : ∀ j ∈ S, z j ∈ Set.Icc 0 ((n : ℝ) / 240))
    (hm : ∀ j ∈ S, 0 ≤ mass j)
    (hz' : ∀ j ∈ S, neg = true → ((⌊240 * z j + v⌋ : ℤ) : ℝ) ≠ 240 * z j + v) :
    2 * (∑ j ∈ S, mass j) - (n : ℝ) / 240 + g ≤
      (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) +
        ∑ j ∈ S, mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j) := by
  set f : ℕ → Nodes n := fun j => ndx n v (z j) with hf
  set X : Nodes n → ℝ := fun p => ∑ j ∈ S, if f j = p then mass j else 0 with hX
  have hX0 : ∀ p, 0 ≤ X p := fun p => sum_nonneg fun j hj => by
    split_ifs
    exacts [hm j hj, le_rfl]
  have hfv : ∀ j ∈ S, ((f j).val : ℤ) = node v (z j) := fun j hj =>
    ndx_val (node_mem hv0 hv1 (hz j hj).1 (hz j hj).2)
  obtain ⟨hi0, hin⟩ := node_mem hv0 hv1 hy.1 hy.2
  have h := row_bound hr (i := (node v y).toNat) (s := phaseCenter n neg c v y)
    (by omega) (phaseCenter_le n neg hgy) X hX0
  have e1 : ∑ p, X p = ∑ j ∈ S, mass j := by
    have := fiber_sum S f mass (fun _ => 1)
    simpa using this
  have e2 : ∑ p : Nodes n, ∑ q : Nodes n, X p * X q * K (Nat.dist p.val q.val) =
      ∑ j ∈ S, ∑ k ∈ S, mass j * mass k * K (node v (z j) - node v (z k)).natAbs := by
    have step1 : ∀ p : Nodes n, ∑ q : Nodes n, X p * X q * K (Nat.dist p.val q.val) =
        (∑ k ∈ S, mass k * K (Nat.dist p.val (f k).val)) * X p := by
      intro p
      rw [← fiber_sum S f mass (fun q => K (Nat.dist p.val q.val)), sum_mul]
      exact sum_congr rfl fun q _ => by ring
    simp_rw [step1]
    rw [fiber_sum S f mass (fun p => ∑ k ∈ S, mass k * K (Nat.dist p.val (f k).val))]
    refine sum_congr rfl fun j hj => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hjk : Nat.dist (f j).val (f k).val = (node v (z j) - node v (z k)).natAbs := by
      have := hfv j hj
      have := hfv k hk
      unfold Nat.dist
      omega
    rw [hjk]
    ring
  have e3 : ∑ p, localRow n (node v y).toNat (phaseCenter n neg c v y) p * X p =
      ∑ j ∈ S, mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j) := by
    rw [fiber_sum S f mass]
    refine sum_congr rfl fun j hj => ?_
    rw [phaseWeight_eq_localRow hv0 hv1 hy hgy hy' (hz' j hj) (f j) (hfv j hj)]
  have e4 : ∑ j ∈ S, ∑ k ∈ S, mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs) =
      240 * ∑ j ∈ S, ∑ k ∈ S, mass j * mass k * K (node v (z j) - node v (z k)).natAbs := by
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [e1, e2, e3] at h
  rw [e4]
  exact h

/-- Gap93's `continuous_lower_of_rows` for one length `n` and gain `g`: averaging the phase
inequality over `v ∈ [0, 1]` gives (5) at `R = n/240`. -/
theorem continuous_lower_at {n : ℕ} {g : ℝ} (hr : RowsAt n g) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240)) {neg : Bool} {c : ℝ}
    (hgy : Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240)) {S : Finset ℕ}
    {z mass : ℕ → ℝ} (hz : ∀ j ∈ S, z j ∈ Set.Icc 0 ((n : ℝ) / 240))
    (hm : ∀ j ∈ S, 0 ≤ mass j) :
    2 * (∑ j ∈ S, mass j) - (n : ℝ) / 240 + g ≤
      (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
        ∑ j ∈ S, mass j * localWeight ((n : ℝ) / 240) neg c y (z j) := by
  have hE : ∀ j k, IntervalIntegrable
      (fun v => mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) volume 0 1 :=
    fun j k => (integral_kernel_floor (z j) (z k)).1.const_mul _
  have hP : ∀ j, IntervalIntegrable
      (fun v => mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j)) volume 0 1 :=
    fun j => (intervalIntegrable_phaseWeight _ neg c y (z j) 0 1).const_mul _
  have hE1 : ∀ j, IntervalIntegrable (fun v => ∑ k ∈ S,
      mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) volume 0 1 :=
    fun j => Erdos530Gap75.intervalIntegrable_sum' S fun k _ => hE j k
  have hEi : IntervalIntegrable (fun v => ∑ j ∈ S, ∑ k ∈ S,
      mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) volume 0 1 :=
    Erdos530Gap75.intervalIntegrable_sum' S fun j _ => hE1 j
  have hPi : IntervalIntegrable (fun v => ∑ j ∈ S,
      mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j)) volume 0 1 :=
    Erdos530Gap75.intervalIntegrable_sum' S fun j _ => hP j
  have hint : ∫ v in (0 : ℝ)..1, ((∑ j ∈ S, ∑ k ∈ S,
      mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) +
        ∑ j ∈ S, mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j)) =
      (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
        ∑ j ∈ S, mass j * localWeight ((n : ℝ) / 240) neg c y (z j) := by
    rw [intervalIntegral.integral_add hEi hPi]
    congr 1
    · rw [intervalIntegral.integral_finsetSum (f := fun j v => ∑ k ∈ S,
        mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) fun j _ => hE1 j]
      refine sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum (f := fun k v =>
        mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) fun k _ => hE j k]
      refine sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, (integral_kernel_floor (z j) (z k)).2]
    · rw [intervalIntegral.integral_finsetSum (f := fun j v =>
        mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j)) fun j _ => hP j]
      refine sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      rfl
  -- the phases where a point lands on the grid
  set B : Set ℝ := {1} ∪ ⋃ k : ℤ, ({(k : ℝ) - 240 * y} ∪ ⋃ j ∈ S, {(k : ℝ) - 240 * z j})
    with hBdef
  have hB : B.Countable :=
    (Set.countable_singleton _).union (Set.countable_iUnion fun k =>
      (Set.countable_singleton _).union (S.countable_toSet.biUnion fun j _ =>
        Set.countable_singleton _))
  have hnot : ∀ᵐ v ∂(volume : Measure ℝ), v ∉ B :=
    measure_eq_zero_iff_ae_notMem.mp (hB.measure_zero volume)
  have hae : (fun _ : ℝ => 2 * (∑ j ∈ S, mass j) - (n : ℝ) / 240 + g) ≤ᵐ[volume.restrict
      (Set.Icc (0 : ℝ) 1)] fun v => (∑ j ∈ S, ∑ k ∈ S,
        mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) +
          ∑ j ∈ S, mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hnot] with v hv hvB
    have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun e => hvB (Or.inl e)
    refine phase_lower hr hv.1 hv1 hy hgy (fun _ heq => hvB (Or.inr ?_)) hz hm
      (fun j hj _ heq => hvB (Or.inr ?_))
    · exact Set.mem_iUnion.mpr ⟨⌊240 * y + v⌋, Or.inl (Set.mem_singleton_iff.mpr (by linarith))⟩
    · exact Set.mem_iUnion.mpr ⟨⌊240 * z j + v⌋, Or.inr (Set.mem_biUnion hj
        (Set.mem_singleton_iff.mpr (by linarith)))⟩
  have hmono := intervalIntegral.integral_mono_ae_restrict zero_le_one intervalIntegrable_const
    (hEi.add hPi) hae
  rw [hint, intervalIntegral.integral_const] at hmono
  simpa using hmono

end

end ContinuousLowerProof

/-- **G4′–G5′** (slope2 Lemma 4) at the even lengths `n ≥ 300` and gain `β = 2721/10000`:
the row certificates (6) give the continuous lower bound (5) for every nonnegative atomic
measure on `[0, R]`, `R = n/240`. -/
theorem continuous_lower (hr : AllRows) : ContinuousLower := by
  intro n hn h2
  dsimp only
  intro y hy neg c hgy S z mass hz hm
  exact ContinuousLowerProof.continuous_lower_at
    (ContinuousLowerProof.rowsAt_of_allRows hr hn h2) hy hgy hz hm

end ErdosSwarm.Erdos530Gap9295
