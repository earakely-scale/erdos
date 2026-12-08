import ErdosSwarm.Erdos28MeshLimit
import ErdosSwarm.Erdos28WeakSidonDeletion
import ErdosSwarm.WeakSidonTuran

/-!
# A square-root bound for the first-moment deficit in Erdős problem 28

Let `M(X)` count the ordered pairs from the basis whose sum is below `X`,
`F(N)` its elements below `N`, and `H` the missing sums. For positive `N`,
weak Sidon deletion and the interval bound `weak_sidon_card_le_sqrt_add` give
`4N + F(N) ≤ M(2N) + 2H + 2√N + 6N^(1/4) + 14`. The unordered pair cover
gives `√(2N) ≤ F(N) + H + 1` at all cutoffs. The quarter-circle mesh gives
denser prefixes infinitely often.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset Real
open scoped Classical Pointwise

private theorem sqrt_two_mul_le_prefixCount_add (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (N : ℕ) :
    √2 * √(N : ℝ) ≤ (prefixCount A N : ℝ) + ((A + A)ᶜ.ncard : ℝ) + 1 := by
  have hsize : N ≤ (prefixCount A N + 1).choose 2 + (A + A)ᶜ.ncard := by
    cases N with
    | zero => exact Nat.zero_le _
    | succ n =>
      simpa only [prefixCount, Nat.succ_eq_add_one, Set.Iio_add_one_eq_Iic] using
        initialSegment_choose_bound A hA n
  have hpairs := (Nat.cast_le (α := ℝ)).mpr hsize
  rw [Nat.cast_add, Nat.cast_choose_two, Nat.cast_add_one, add_sub_cancel_right] at hpairs
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith only [hpairs, Nat.cast_nonneg (α := ℝ) (prefixCount A N),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (prefixCount A N))
      (Nat.cast_nonneg (α := ℝ) (A + A)ᶜ.ncard), sq_nonneg ((A + A)ᶜ.ncard : ℝ)]

private theorem weak_sidon_card_le_of_subset_range {T : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hT : T ⊆ range N) (hweak : IsWeakSidon (T : Set ℕ)) :
    (T.card : ℝ) ≤ √(N : ℝ) + 3 * (N : ℝ) ^ (4⁻¹ : ℝ) + 7 := by
  have hinterval : T.erase 0 ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hn0, hnT⟩ := mem_erase.mp hn
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, (mem_range.mp (hT hnT)).le⟩
  have hcard : T.card ≤ (T.erase 0).card + 1 := by
    have := pred_card_le_card_erase (s := T) (a := 0)
    omega
  have hweak' : IsWeakSidon (↑(T.erase 0) : Set ℕ) :=
    hweak.subset (fun _ hn => (mem_erase.mp hn).2)
  linarith only [weak_sidon_card_le_sqrt_add hN hinterval hweak',
    (show (T.card : ℝ) ≤ ((T.erase 0).card : ℝ) + 1 by exact_mod_cast hcard)]

private theorem prefix_le_firstMoment_double (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {N : ℕ} (hN : 1 ≤ N) :
    4 * (N : ℝ) + (prefixCount A N : ℝ) ≤
      ((∑ s ∈ range (2 * N), sumRep A s : ℕ) : ℝ) + 2 * ((A + A)ᶜ.ncard : ℝ) +
        2 * (√(N : ℝ) + 3 * (N : ℝ) ^ (4⁻¹ : ℝ) + 7) := by
  obtain ⟨T, hT, hweak, _, hbalance⟩ := exists_weakSidon_subset_prefix_with_excess A N
  have hTN : T ⊆ range N := hT.trans (filter_subset _ _)
  have hmissing : ((range (2 * N)).filter (fun s => s ∉ A + A)).card ≤ (A + A)ᶜ.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hA]
    exact card_le_card fun _ hs => hA.mem_toFinset.mpr (mem_filter.mp hs).2
  have hnat : 4 * N + prefixCount A N ≤
      (∑ s ∈ range (2 * N), sumRep A s) + 2 * (A + A)ᶜ.ncard + 2 * T.card := by omega
  have hreal : 4 * (N : ℝ) + (prefixCount A N : ℝ) ≤
      ((∑ s ∈ range (2 * N), sumRep A s : ℕ) : ℝ) + 2 * ((A + A)ᶜ.ncard : ℝ) +
        2 * (T.card : ℝ) := by exact_mod_cast hnat
  linarith only [hreal, weak_sidon_card_le_of_subset_range hN hTN hweak]

-- Both the fourth-root error and a fixed additive error are negligible at scale √N.
private theorem eventually_quarter_error_le (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 6 * (N : ℝ) ^ (4⁻¹ : ℝ) + K ≤ ε * √(N : ℝ) := by
  have hq : Tendsto (fun N : ℕ => (N : ℝ) ^ (4⁻¹ : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := (hq.const_div_atTop 6).add (hs.const_div_atTop K)
  filter_upwards [hlim.eventually_lt_const (show (0 : ℝ) + 0 < ε by simpa using hε),
    eventually_gt_atTop 0] with N hsmall hN
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsquare : ((N : ℝ) ^ (4⁻¹ : ℝ)) ^ 2 = √(N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Real.sqrt_eq_rpow]
    norm_num
  apply (div_le_iff₀ (Real.sqrt_pos.2 hpos)).mp
  change 6 / (N : ℝ) ^ (4⁻¹ : ℝ) + K / √(N : ℝ) < ε at hsmall
  refine le_of_eq_of_le ?_ hsmall.le
  rw [← hsquare]
  field_simp [(Real.rpow_pos_of_pos hpos (4⁻¹ : ℝ)).ne']

private theorem eventually_prefix_le_firstMoment (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (K : ℝ) {d : ℝ} (hd : 2 < d) :
    ∀ᶠ N : ℕ in atTop, 4 * (N : ℝ) + (prefixCount A N : ℝ) + K ≤
      ((∑ s ∈ range (2 * N), sumRep A s : ℕ) : ℝ) + d * √(N : ℝ) := by
  filter_upwards [eventually_quarter_error_le (2 * ((A + A)ᶜ.ncard : ℝ) + 14 + K)
    (sub_pos.mpr hd), eventually_ge_atTop 1] with N herr hN
  linarith only [prefix_le_firstMoment_double A hA hN, herr]

/-- For each `c > √2 − 1`, the signed first-moment deficit of a cofinite
additive basis is at most `c √X` at every sufficiently large cutoff. -/
theorem eventually_two_mul_sub_sqrt_le_sum_sumRep (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {c : ℝ} (hc : √2 - 1 < c) :
    ∀ᶠ X : ℕ in atTop, 2 * (X : ℝ) - c * √(X : ℝ) ≤
      ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) := by
  have hs : (0 : ℝ) < √2 := by positivity
  have hc0 : 0 ≤ c := by
    linarith only [hc, show (1 : ℝ) < √2 from Real.lt_sqrt_of_sq_lt (by norm_num)]
  have hd : 2 < √2 + c * √2 := by
    nlinarith only [mul_lt_mul_of_pos_right hc hs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have heven := eventually_prefix_le_firstMoment A hA (((A + A)ᶜ.ncard : ℝ) + 3) hd
  have hhalf : Tendsto (fun X : ℕ => X / 2) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (2 * n)).mono fun X hX => by omega
  filter_upwards [hhalf.eventually heven] with X hdouble
  set N := X / 2
  have hlo : 2 * N ≤ X := by dsimp [N]; omega
  have hhi : (X : ℝ) ≤ 2 * (N : ℝ) + 1 := by
    exact_mod_cast (show X ≤ 2 * N + 1 by dsimp [N]; omega)
  have hroot : √2 * √(N : ℝ) ≤ √(X : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hlo)
  have hmono : ((∑ s ∈ range (2 * N), sumRep A s : ℕ) : ℝ) ≤
      ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) :=
    Nat.cast_le.mpr (sum_le_sum_of_subset (range_mono hlo))
  nlinarith only [hhi, hdouble, sqrt_two_mul_le_prefixCount_add A hA N, hmono,
    mul_le_mul_of_nonneg_left hroot hc0]

/-- For each `c > (2 − √(8/π))/√2`, the signed deficit is at most `c √X` at
arbitrarily large cutoffs. -/
theorem frequently_two_mul_sub_sqrt_le_sum_sumRep (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {c : ℝ} (hc : (2 - √(8 / π)) / √2 < c) :
    ∃ᶠ X : ℕ in atTop, 2 * (X : ℝ) - c * √(X : ℝ) ≤
      ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) := by
  have hgap : 2 - c * √2 < √(8 / π) := by
    linarith only [(div_lt_iff₀ (by positivity : (0 : ℝ) < √2)).mp hc]
  obtain ⟨b, hb, hbπ⟩ := exists_between
    (max_lt hgap (Real.sqrt_pos.2 (div_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos)))
  have hb0 : 0 ≤ b := (le_max_right _ _).trans hb.le
  have hd : 2 < b + c * √2 := by linarith only [(le_max_left _ _).trans_lt hb]
  have hlarge := frequently_prefixCount_gt_of_lt_sqrt A hA hb0 hbπ
  have heven := eventually_prefix_le_firstMoment A hA 0 hd
  rw [frequently_atTop]
  intro X
  obtain ⟨N, hN, hF, hdouble⟩ := frequently_atTop.mp (hlarge.and_eventually heven) X
  refine ⟨2 * N, by omega, ?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith only [hdouble, hF]

end ErdosSwarm.Erdos28
