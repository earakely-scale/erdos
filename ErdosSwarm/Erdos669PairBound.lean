import FormalConjectures.ErdosProblems.«669»

/-!
# Counting pairs by the number of points on their line

Each two-element subset of a finite planar set spans one line. A line containing
`r` points accounts for exactly `r.choose 2` such subsets. Grouping first by line
and then by `r` gives the pair-counting identity for Erdős problems 588 and 669.
-/

open EuclideanGeometry Filter
open scoped Finset Topology

namespace ErdosSwarm.Erdos669

private noncomputable def pointSpan (P : Finset ℝ²) : AffineSubspace ℝ ℝ² :=
  affineSpan ℝ (P : Set ℝ²)

private noncomputable def spannedLines (S : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) := by
  classical
  exact (S.powersetCard 2).image pointSpan

private theorem mem_spannedLines {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ spannedLines S ↔ ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  classical
  constructor
  · intro hL
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨p, hsub (by simp), q, hsub (by simp), hpq, by simp [pointSpan]⟩
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨{p, q}, Finset.mem_powersetCard.mpr ⟨?_, by simp [hpq]⟩, by simp [pointSpan]⟩
    exact Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩

private noncomputable def pointsOn (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := by
  classical
  exact S.filter (· ∈ L)

private theorem card_pointsOn (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    #(pointsOn S L) = ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
  have h : (↑(pointsOn S L) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    simp [pointsOn, and_comm]
  rw [← h, Set.ncard_coe_finset]

private theorem pointsOn_card_mem {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ spannedLines S) : #(pointsOn S L) ∈ Finset.Icc 2 #S := by
  classical
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_spannedLines.mp hL
  refine Finset.mem_Icc.mpr ⟨Finset.one_lt_card.mpr ⟨p, ?_, q, ?_, hpq⟩,
    Finset.card_le_card (Finset.filter_subset ..)⟩
  · simp [pointsOn, hp, left_mem_affineSpan_pair]
  · simp [pointsOn, hq, right_mem_affineSpan_pair]

open Classical in
private theorem span_fiber {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ spannedLines S) :
    (S.powersetCard 2).filter (pointSpan · = L) = (pointsOn S L).powersetCard 2 := by
  classical
  obtain ⟨p, _, q, _, _, rfl⟩ := mem_spannedLines.mp hL
  ext P
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, heq⟩
    refine ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨hsub hx, ?_⟩, hcard⟩
    rw [← heq]
    exact subset_affineSpan ℝ (P : Set ℝ²) hx
  · rintro ⟨hsub, hcard⟩
    refine ⟨⟨hsub.trans (Finset.filter_subset ..), hcard⟩, ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : a ∈ line[ℝ, p, q] := (Finset.mem_filter.mp (hsub (by simp))).2
    have hb : b ∈ line[ℝ, p, q] := (Finset.mem_filter.mp (hsub (by simp))).2
    simpa [pointSpan] using affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

private theorem sum_choose_two_spannedLines (S : Finset ℝ²) :
    ∑ L ∈ spannedLines S, (#(pointsOn S L)).choose 2 = (#S).choose 2 := by
  classical
  calc
    _ = ∑ L ∈ spannedLines S, #((S.powersetCard 2).filter (pointSpan · = L)) := by
      exact Finset.sum_congr rfl fun L hL ↦ by rw [span_fiber hL, Finset.card_powersetCard]
    _ = #(S.powersetCard 2) := (Finset.card_eq_sum_card_image pointSpan _).symm
    _ = _ := Finset.card_powersetCard 2 S

private theorem coe_lines_exactly (S : Finset ℝ²) (r : ℕ) :
    (↑((spannedLines S).filter (fun L ↦ #(pointsOn S L) = r)) : Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor r (S : Set ℝ²) := by
  ext L
  simp only [Finset.mem_coe, Finset.mem_filter, mem_spannedLines, card_pointsOn]
  simp [linesWithPointsFor]

/-- The pairs of a finite planar set, partitioned by the multiplicity of their spanned line. -/
theorem sum_choose_two_mul_ncard_linesWithPointsFor (S : Finset ℝ²) :
    ∑ r ∈ Finset.Icc 2 #S, r.choose 2 * (linesWithPointsFor r (S : Set ℝ²)).ncard =
      (#S).choose 2 := by
  classical
  calc
    _ = ∑ r ∈ Finset.Icc 2 #S, ∑ L ∈ spannedLines S with #(pointsOn S L) = r, r.choose 2 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← coe_lines_exactly, Set.ncard_coe_finset, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ L ∈ spannedLines S, (#(pointsOn S L)).choose 2 :=
      Finset.sum_fiberwise_of_maps_to' (fun _ hL ↦ pointsOn_card_mem hL) (fun r : ℕ ↦ r.choose 2)
    _ = _ := sum_choose_two_spannedLines S

/-- Each determined line with at least `k` points uses at least `k.choose 2` pairs. -/
theorem choose_two_mul_ncard_linesWithAtLeastPointsFor_le (S : Finset ℝ²) (k : ℕ) :
    k.choose 2 * (_root_.Erdos669.linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard ≤
      (#S).choose 2 := by
  classical
  let rich := (spannedLines S).filter fun L ↦ k ≤ #(pointsOn S L)
  have hcoe : (rich : Set (AffineSubspace ℝ ℝ²)) =
      _root_.Erdos669.linesWithAtLeastPointsFor k (S : Set ℝ²) := by
    ext L
    simp only [rich, Finset.mem_coe, Finset.mem_filter, mem_spannedLines, card_pointsOn]
    simp [_root_.Erdos669.linesWithAtLeastPointsFor]
  rw [← hcoe, Set.ncard_coe_finset, ← sum_choose_two_spannedLines S]
  calc
    _ = ∑ _L ∈ rich, k.choose 2 := by simp [mul_comm]
    _ ≤ ∑ L ∈ rich, (#(pointsOn S L)).choose 2 :=
      Finset.sum_le_sum fun _ hL ↦ Nat.choose_le_choose 2 (Finset.mem_filter.mp hL).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

/-- The unrestricted maximum number of lines with at least `k` points satisfies the pair bound. -/
theorem choose_two_mul_maxLinesAtLeast_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    k.choose 2 * _root_.Erdos669.maxLinesAtLeast k n ≤ n.choose 2 := by
  rw [mul_comm, ← Nat.le_div_iff_mul_le (Nat.choose_pos hk)]
  apply csSup_le'
  rintro _ ⟨S, rfl, rfl⟩
  rw [Nat.le_div_iff_mul_le (Nat.choose_pos hk), mul_comm]
  exact choose_two_mul_ncard_linesWithAtLeastPointsFor_le S k

theorem upper_bound : type_of% @_root_.Erdos669.erdos_669.variants.upper_bound := by
  intro k n hk
  have hpos : (0 : ℝ) < k.choose 2 := by exact_mod_cast Nat.choose_pos hk
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm]
  exact_mod_cast choose_two_mul_maxLinesAtLeast_le hk n

theorem limit_le : type_of% @_root_.Erdos669.erdos_669.variants.limit_le := by
  intro k hk L hL
  apply le_of_tendsto hL
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_div_iff₀ (sq_pos_of_pos hn') (mul_pos (by linarith) (by linarith))).mpr
  have hbound : (k.choose 2 : ℝ) * (_root_.Erdos669.maxLinesAtLeast k n : ℝ) ≤ n.choose 2 := by
    exact_mod_cast choose_two_mul_maxLinesAtLeast_le hk n
  rw [Nat.cast_choose_two, Nat.cast_choose_two] at hbound
  nlinarith only [hbound, hn'.le]

end ErdosSwarm.Erdos669
