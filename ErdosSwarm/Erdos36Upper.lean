import ErdosSwarm.Erdos36Lower

/-!
# Erdős Problem 36: Erdős's upper bound `1/2` for the minimum overlap problem

FC's research-solved variant `Erdos36.minimum_overlap.variants.upper.erdos_1955`
(`limsup M(N) / N ≤ 1 / 2`). The lower bound `1/4` is in `ErdosSwarm.Erdos36Lower`.

Take `s = n / 2`, `A = {s + 1, …, s + n}` (the middle block) and `B` its complement
`{1, …, s} ∪ {s + n + 1, …, 2n}`. A pair `(a, b)` with `a - b = k ≥ 0` has `b ≤ a ≤ s + n`, so
`b ≤ s`; with `k < 0` it has `b > a > s`, so `b > s + n`. Either way `b` lies in a block of size at
most `n - s`, and `b` determines the pair. So `M n ≤ n - n / 2` (`M_le_sub_half`), hence
`M n / n ≤ 1/2 + 1/(2n)` (`minOverlapQuotient_le`), and the limsup is at most `1/2`.
-/

namespace ErdosSwarm.Erdos36

open Filter Finset _root_.Erdos36

/-- The middle block `{n / 2 + 1, …, n / 2 + n}`. -/
def middle (n : ℕ) : Finset ℤ := Finset.Icc ((n / 2 : ℕ) + 1 : ℤ) ((n / 2 : ℕ) + n)

/-- The complement of `middle n` in `{1, …, 2n}`. -/
def ends (n : ℕ) : Finset ℤ :=
  Finset.Icc 1 ((n / 2 : ℕ) : ℤ) ∪ Finset.Icc ((n / 2 : ℕ) + n + 1 : ℤ) (2 * n)

lemma middle_splitting (n : ℕ) :
    Disjoint (middle n) (ends n) ∧ middle n ∪ ends n = Finset.Icc (1 : ℤ) (2 * n) ∧
      (middle n).card = (ends n).card := by
  have hs : ((n / 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun x hx hy => ?_
    simp only [middle, ends, Finset.mem_union, Finset.mem_Icc] at hx hy
    omega
  · ext x
    simp only [middle, ends, Finset.mem_union, Finset.mem_Icc]
    omega
  · rw [ends, Finset.card_union_of_disjoint]
    · simp only [middle, Int.card_Icc]
      omega
    · refine Finset.disjoint_left.mpr fun x hx hy => ?_
      simp only [Finset.mem_Icc] at hx hy
      omega

/-- Every overlap of the middle block with its complement is at most `n - n / 2`. -/
lemma overlap_middle_le (n : ℕ) (k : ℤ) : Overlap (middle n) (ends n) k ≤ n - n / 2 := by
  have hs : ((n / 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
  have h2 : 2 * ((n / 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
  -- the block the second coordinate lies in
  set T : Finset ℤ := if 0 ≤ k then Finset.Icc 1 ((n / 2 : ℕ) : ℤ)
    else Finset.Icc ((n / 2 : ℕ) + n + 1 : ℤ) (2 * n) with hT
  have hTcard : T.card ≤ n - n / 2 := by
    rw [hT]
    split_ifs
    · simp only [Int.card_Icc]
      omega
    · simp only [Int.card_Icc]
      omega
  refine le_trans ?_ hTcard
  unfold Overlap
  refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp q hq h => ?_)
  · obtain ⟨hab, hk⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    simp only [middle, ends, Finset.mem_union, Finset.mem_Icc] at ha hb
    simp only at hk
    show p.2 ∈ T
    rw [hT]
    split_ifs with hk0
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_Icc]
      omega
  · obtain ⟨-, hpk⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hqk⟩ := Finset.mem_filter.mp hq
    exact Prod.ext (by simp only at hpk hqk; omega) h

/-- Erdős's construction: `M n ≤ n - n / 2`. -/
theorem M_le_sub_half (n : ℕ) : M n ≤ n - n / 2 := by
  obtain ⟨h1, h2, h3⟩ := middle_splitting n
  have hle : M n ≤ MaxOverlap (middle n) (ends n) := by
    unfold M
    exact Nat.sInf_le ⟨middle n, ends n, h1, h2, h3, rfl⟩
  exact hle.trans (ciSup_le fun k => overlap_middle_le n k)

theorem minOverlapQuotient_le (n : ℕ) :
    MinOverlapQuotient n ≤ 1 / 2 + (1 / 2 : ℝ) / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [MinOverlapQuotient]
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h := M_le_sub_half n
  have h' : 2 * M n ≤ n + 1 := by omega
  have h'' : 2 * (M n : ℝ) ≤ n + 1 := by exact_mod_cast h'
  rw [MinOverlapQuotient, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
  linarith

/-- **Erdős (1955).** `limsup M(N) / N ≤ 1 / 2`. -/
theorem upper_erdos_1955 : atTop.limsup MinOverlapQuotient ≤ (1 : ℝ) / 2 := by
  have hv : Tendsto (fun n : ℕ => 1 / 2 + (1 / 2 : ℝ) / n) atTop (nhds (1 / 2)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).const_add (1 / 2 : ℝ)
  calc atTop.limsup MinOverlapQuotient
      ≤ atTop.limsup (fun n : ℕ => 1 / 2 + (1 / 2 : ℝ) / n) :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall minOverlapQuotient_le)
          (isCoboundedUnder_le_of_le atTop fun n =>
            div_nonneg (Nat.cast_nonneg (M n)) (Nat.cast_nonneg n))
          hv.isBoundedUnder_le
    _ = 1 / 2 := hv.limsup_eq

end ErdosSwarm.Erdos36
