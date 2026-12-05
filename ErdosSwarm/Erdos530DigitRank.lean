import ErdosSwarm.Erdos530DigitTuple
import ErdosSwarm.Erdos530RankMoments
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Dependent subsets of the eight-digit box

A rank-`d` subset with more than `d + 1` points contains an ordered affine
basis whose span meets the box outside the basis. Such a basis is exceptional
in the sense of `Erdos530DigitTuple`. The box bound gives at most `8 ^ d`
choices for each further point. This proves the unordered version of (1)
in §1 of `experiments/erdos530/lower-middle-energy2/box-occupancy/POISSON.md`.
-/

namespace ErdosSwarm.Erdos530DigitRank

open Finset Filter Erdos530DigitTuple Erdos530RankMoments Erdos530BoxSpan
open scoped Classical

variable {r p j d k : ℕ}

private def rowSet (p : ℕ) (a : Fin k → Fin r → Fin 8) : Finset (Fin r → ZMod p) :=
  univ.image fun i => modRow p (a i)

private theorem coe_rowSet (p : ℕ) (a : Fin k → Fin r → Fin 8) :
    (rowSet p a : Set (Fin r → ZMod p)) = Set.range fun i => modRow p (a i) := by
  simp [rowSet]

private theorem exists_exceptional_basis [Fact p.Prime] (hp : max 49 j < p) (hd : d + 1 < j)
    {X : Finset (Fin r → Fin 8)} {T : Finset (Fin r → ZMod p)}
    (hTX : T ⊆ X.image (modRow p)) (hcard : T.card = j) (hrank : affineRank (ZMod p) T = d) :
    ∃ a ∈ exceptionalTuples (d + 1) X, rowSet p a ⊆ T ∧ (rowSet p a).card = d + 1 ∧
      ∀ ⦃x⦄, x ∈ T → x ∈ affineSpan (ZMod p) (rowSet p a : Set (Fin r → ZMod p)) := by
  obtain ⟨s, hs, hspan, hind⟩ :=
    exists_affineIndependent (ZMod p) (Fin r → ZMod p) (T : Set (Fin r → ZMod p))
  have hne : T.Nonempty := card_pos.mp (by omega)
  have hsne : s.Nonempty := (affineSpan_nonempty (ZMod p)).mp
    (hspan.symm ▸ (coe_nonempty.mpr hne).affineSpan (ZMod p))
  let : Fintype s := (T.finite_toSet.subset hs).fintype
  let : Nonempty s := hsne.to_subtype
  have hdim := hind.finrank_vectorSpan_add_one
  rw [Subtype.range_coe, ← direction_affineSpan, hspan, direction_affineSpan] at hdim
  have hscard : Fintype.card s = d + 1 := hdim.symm.trans (congrArg (· + 1) hrank)
  let e : Fin (d + 1) ≃ s := (Fintype.equivFinOfCardEq hscard).symm
  have hpre (i : Fin (d + 1)) := mem_image.mp (hTX (hs (e i).property))
  choose a ha he using hpre
  have hrows : (rowSet p a : Set (Fin r → ZMod p)) = s := by
    rw [coe_rowSet, show (fun i => modRow p (a i)) = Subtype.val ∘ e from funext he,
      e.surjective.range_comp, Subtype.range_coe]
  have hsize : (rowSet p a).card = d + 1 := by
    rw [← Set.ncard_coe_finset, hrows, ← Set.fintypeCard_eq_ncard, hscard]
  have hTspan : ∀ ⦃x⦄, x ∈ T → x ∈ affineSpan (ZMod p) (rowSet p a : Set (Fin r → ZMod p)) := by
    rw [hrows, hspan]
    exact subset_affineSpan _ _
  refine ⟨a, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ha, ?_⟩, ?_, hsize, hTspan⟩
  · intro hgood
    have hbox : (T : Set (Fin r → ZMod p)) ⊆ Set.range (modRow p) := by
      intro x hx
      obtain ⟨y, _, hy⟩ := mem_image.mp (hTX hx)
      exact ⟨y, hy⟩
    rw [coe_rowSet] at hTspan
    have hsub : T ⊆ rowSet p a := by
      rw [← coe_subset, coe_rowSet, ← affineSpan_inter_box_eq (by omega : 49 < p)
        (by omega : d + 1 < p) hgood]
      exact Set.subset_inter hTspan hbox
    have := card_le_card hsub
    omega
  · rwa [← coe_subset, hrows]

private theorem card_span_points_le [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (a : Fin (d + 1) → Fin r → Fin 8) :
    ((X.image (modRow p)).filter fun x =>
      x ∈ affineSpan (ZMod p) (↑(rowSet p a) : Set _)).card ≤ 8 ^ d := by
  refine (card_filter_affineSubspace_le _ _ (by decide : 0 < 8) ?_).trans
    (Nat.pow_le_pow_right (by decide) ?_)
  · intro i
    calc
      _ ≤ (univ.image fun t : Fin 8 => (t.val : ZMod p)).card := by
        apply card_le_card
        rintro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        obtain ⟨row, _, rfl⟩ := mem_image.mp hx
        exact mem_image_of_mem _ (mem_univ (row i))
      _ ≤ (univ : Finset (Fin 8)).card := card_image_le
      _ = 8 := by simp
  · rw [direction_affineSpan, coe_rowSet]
    exact finrank_vectorSpan_range_le (ZMod p) _ (Fintype.card_fin _)

/-- Number of unordered dependent subsets of a given rank. For each
exceptional ordered basis, only the remaining `j - d - 1` points are counted. -/
theorem rankCount_le_exceptionalTuples [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (hp : max 49 j < p) (hd : d + 1 < j) :
    rankCount (ZMod p) (X.image (modRow p)) j d ≤
      (exceptionalTuples (d + 1) X).card * (8 ^ d) ^ (j - d - 1) := by
  let A := X.image (modRow p)
  let points (a : Fin (d + 1) → Fin r → Fin 8) :=
    A.filter fun x => x ∈ affineSpan (ZMod p) (↑(rowSet p a) : Set _)
  let completions (a : Fin (d + 1) → Fin r → Fin 8) :=
    ((points a).powersetCard (j - d - 1)).image (rowSet p a ∪ ·)
  let E := exceptionalTuples (d + 1) X
  have hcover : ((A.powersetCard j).filter fun T => affineRank (ZMod p) T = d) ⊆
      E.biUnion completions := by
    intro T hT
    obtain ⟨hTj, hr⟩ := mem_filter.mp hT
    obtain ⟨hTA, hj⟩ := mem_powersetCard.mp hTj
    obtain ⟨a, ha, hsub, hsize, hspan⟩ := exists_exceptional_basis hp hd hTA hj hr
    refine mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨T \ rowSet p a, mem_powersetCard.mpr
      ⟨?_, ?_⟩, union_sdiff_of_subset hsub⟩⟩
    · intro x hx
      have hxt := (mem_sdiff.mp hx).1
      exact mem_filter.mpr ⟨hTA hxt, hspan hxt⟩
    · rw [card_sdiff_of_subset hsub, hj, hsize, Nat.sub_add_eq]
  have hbound (a) : (completions a).card ≤ (8 ^ d) ^ (j - d - 1) := by
    calc
      _ ≤ ((points a).powersetCard (j - d - 1)).card := card_image_le
      _ = (points a).card.choose (j - d - 1) := card_powersetCard _ _
      _ ≤ (points a).card ^ (j - d - 1) := Nat.choose_le_pow _ _
      _ ≤ _ := Nat.pow_le_pow_left (card_span_points_le X a) _
  calc
    _ ≤ (E.biUnion completions).card := card_le_card hcover
    _ ≤ ∑ a ∈ E, (completions a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ E, (8 ^ d) ^ (j - d - 1) := sum_le_sum fun a _ => hbound a
    _ = _ := by simp [E]

/-- For a fixed density multiplier, the count of rank-`d` subsets remains
`o(n^(d+1))` uniformly in the prime and sample. -/
theorem eventually_rankCount_lt_of_density_mul (C j d : ℕ) (hd : d + 1 < j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], max 49 j < p →
      ∀ X : Finset (Fin r → Fin 8), 8 ^ r ≤ C * (49 * r + 1) * X.card →
        (rankCount (ZMod p) (X.image (modRow p)) j d : ℝ) < ε * (X.card : ℝ) ^ (d + 1) := by
  let K : ℝ := (8 ^ d) ^ (j - d - 1)
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [eventually_exceptional_fraction_lt (d + 1) (C * 49) 1 C (div_pos hε hK)] with r hr
  intro p _ hp X hX
  have hn : 0 < X.card := by
    by_contra! h
    simp [show X.card = 0 by omega] at hX
  have hn' : 0 < (X.card : ℝ) ^ (d + 1) := pow_pos (by exact_mod_cast hn) _
  have he := (div_lt_iff₀ hn').mp (hr X (by
    simpa only [pow_one, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] using hX))
  calc
    _ ≤ (exceptionalTuples (d + 1) X).card * K := by
      dsimp [K]
      exact_mod_cast rankCount_le_exceptionalTuples X hp hd
    _ < (ε / K * (X.card : ℝ) ^ (d + 1)) * K := mul_lt_mul_of_pos_right he hK
    _ = _ := by field_simp

/-- For fixed `j,d` the threshold in the dimension works simultaneously for
every eligible prime and every sample of density at least `1 / (49r + 1)`. -/
theorem eventually_rankCount_lt (j d : ℕ) (hd : d + 1 < j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], max 49 j < p →
      ∀ X : Finset (Fin r → Fin 8), 8 ^ r ≤ (49 * r + 1) * X.card →
        (rankCount (ZMod p) (X.image (modRow p)) j d : ℝ) < ε * (X.card : ℝ) ^ (d + 1) := by
  simpa only [one_mul] using eventually_rankCount_lt_of_density_mul 1 j d hd hε

end ErdosSwarm.Erdos530DigitRank
