import ErdosSwarm.Erdos28
import ErdosSwarm.Erdos30Turan
import Mathlib.Order.Interval.Set.Nat

/-!
# Sidon tails for Erdős Problem 28

An eventual upper bound of two ordered representations gives a Sidon tail,
so the Erdős–Turán estimate bounds the size of each initial segment.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset

/-- If every sum from `M` onwards has at most two ordered representations, the
elements of `A` from `M` onwards form a Sidon set. -/
theorem isSidon_tail_of_sumRep_le_two {A : Set ℕ} {M : ℕ}
    (h : ∀ n ≥ M, sumRep A n ≤ 2) : IsSidon (A ∩ Set.Ici M) := by
  classical
  intro a ha c hc b hb d hd heq
  let reps := (antidiagonal (a + b)).filter fun p : ℕ × ℕ ↦ p.1 ∈ A ∧ p.2 ∈ A
  have hcard : reps.card ≤ 2 := by
    simpa only [sumRep_def] using h (a + b) (ha.2.trans (Nat.le_add_right a b))
  have mem_reps {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i + j = a + b) :
      (i, j) ∈ reps := by simp [reps, hi, hj, hij]
  have repeats {x y z : ℕ × ℕ} (hx : x ∈ reps) (hy : y ∈ reps) (hz : z ∈ reps) :
      x = y ∨ x = z ∨ y = z := by
    by_contra! hne
    exact hcard.not_gt (two_lt_card_iff.mpr ⟨x, y, z, hx, hy, hz, hne.1, hne.2⟩)
  have hab := mem_reps ha.1 hb.1 rfl
  have hcd := mem_reps hc.1 hd.1 heq.symm
  -- Swap each pair in turn so that a diagonal on either side is covered.
  have hswap_ab := repeats hab (mem_reps hb.1 ha.1 (Nat.add_comm b a)) hcd
  have hswap_cd := repeats hcd (mem_reps hd.1 hc.1 ((Nat.add_comm d c).trans heq.symm)) hab
  simp only [Prod.mk.injEq] at hswap_ab hswap_cd
  omega

/-- Apply the Erdős–Turán bound above `M`. At most `M + 1` elements lie at or below
`M`, including the possible element zero. -/
theorem initialSegment_le_of_sumRep_le_two {A : Set ℕ} {M : ℕ}
    (h : ∀ n ≥ M, sumRep A n ≤ 2) (N : ℕ) (hN : 1 ≤ N) :
    ((A ∩ Set.Iic N).ncard : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ (4⁻¹ : ℝ) + (M : ℝ) + 2 := by
  classical
  let S := (Ioc M N).filter (· ∈ A)
  have mem_S {n : ℕ} : n ∈ S ↔ (M < n ∧ n ≤ N) ∧ n ∈ A := by simp [S]
  have hinterval : S ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨⟨hMn, hnN⟩, _⟩ := mem_S.mp hn
    exact mem_Icc.mpr ⟨by omega, hnN⟩
  have hsidon : IsSidon (S : Set ℕ) := by
    apply Set.IsSidon.subset (isSidon_tail_of_sumRep_le_two h)
    intro n hn
    obtain ⟨⟨hMn, _⟩, hnA⟩ := mem_S.mp hn
    exact ⟨hnA, hMn.le⟩
  have hcover : A ∩ Set.Iic N ⊆ Set.Iic M ∪ (S : Set ℕ) := by
    rintro n ⟨hnA, hnN⟩
    rcases le_or_gt n M with hnM | hMn
    · exact Or.inl hnM
    · exact Or.inr (mem_S.mpr ⟨⟨hMn, hnN⟩, hnA⟩)
  have hcount := (Set.ncard_le_ncard hcover ((Set.finite_Iic M).union S.finite_toSet)).trans
    (Set.ncard_union_le _ _)
  simp only [Set.ncard_Iic_nat, Set.ncard_coe_finset] at hcount
  have hcount_real : ((A ∩ Set.Iic N).ncard : ℝ) ≤ M + 1 + (S.card : ℝ) := by
    exact_mod_cast hcount
  linarith [Erdos30.card_le_sqrt_add_quarter_of_pos hN hinterval hsidon]

end ErdosSwarm.Erdos28
