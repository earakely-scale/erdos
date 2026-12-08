import ErdosSwarm.Erdos28SquareTail
import ErdosSwarm.Erdos28WeakSidonColoring
import ErdosSwarm.Erdos39FamilyPrefixes
import ErdosSwarm.WeakSidonEnergy

/-!
# Positive first-moment excess for Erdős problem 28

Suppose `A + A` is cofinite and let `M(X)` count ordered representations
of sums below `X`. Color a long prefix of `A` by weak Sidon classes. At one
four-adic cutoff `N` the classes cover at most `√N/2` elements of `[1,N]`.
The unordered pair cover requires at least `√N` elements of `A` there.
Charging the omitted elements to excess representations and applying the
first-moment balance at `X = 2N+1` gives `M(X) - 2X ≥ √(X log X)/100`.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset Real
open scoped Classical Pointwise

local notation "M(" A "," X ")" => (∑ s ∈ range X, sumRep A s : ℕ)
local notation "E(" A "," X ")" => (∑ s ∈ range X, (sumRep A s - 2) : ℕ)

/-- The positive prefix through `b²` contains at least `b` elements when `b ≥ 4`
and at most `b` sums are missing. -/
theorem le_positive_prefix_at_square (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {b : ℕ} (hb : 4 ≤ b) (hholes : (A + A)ᶜ.ncard ≤ b) :
    b ≤ ((Icc 1 (b ^ 2)).filter (· ∈ A)).card := by
  let T := (Icc 1 (b ^ 2)).filter (· ∈ A)
  have hsub : A ∩ Set.Iic (b ^ 2) ⊆ (↑(insert 0 T) : Set ℕ) := by
    rintro a ⟨ha, haN⟩
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, haN⟩, ha⟩)
  have hcard := Set.ncard_le_ncard hsub (insert 0 T).finite_toSet
  rw [Set.ncard_coe_finset] at hcard
  by_contra! hsmall
  change T.card < b at hsmall
  have hsize : (A ∩ Set.Iic (b ^ 2)).ncard ≤ b :=
    (hcard.trans (card_insert_le 0 T)).trans hsmall
  have hcover := (initialSegment_choose_bound A hA (b ^ 2)).trans
    (Nat.add_le_add (Nat.choose_le_choose 2 (Nat.succ_le_succ hsize)) hholes)
  rw [Nat.choose_two_right, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hcover
  have hgap : (b + 1) * b + 2 * b < 2 * (b ^ 2 + 1) := by
    nlinarith only [Nat.mul_le_mul_right b hb]
  omega

-- The singleton count squared is at most the first moment. When the moment
-- is below 3X at X = 2b² + 1, at most 3b singleton targets enter the balance.
private theorem signed_excess_at_square (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {q b : ℕ} (hq : 10 ≤ q) (hqb : q ≤ b) (hholes : (A + A)ᶜ.ncard ≤ b)
    (hexcess : q * b ≤ E(A,2 * b ^ 2 + 1)) :
    4 * (2 * b ^ 2 + 1) + q * b ≤ 2 * M(A,2 * b ^ 2 + 1) := by
  let X := 2 * b ^ 2 + 1
  change 4 * X + q * b ≤ 2 * M(A,X)
  by_cases hlarge : 3 * X ≤ M(A,X)
  · have hprod : q * b ≤ b ^ 2 := by simpa [sq] using Nat.mul_le_mul_right b hqb
    dsimp only [X] at *
    omega
  let Z := ((range X).filter (fun s => sumRep A s = 0)).card
  let U := ((range X).filter (fun s => sumRep A s = 1)).card
  have hZ : Z ≤ b := by
    apply le_trans _ hholes
    rw [Set.ncard_eq_toFinset_card _ hA]
    exact card_le_card fun s hs => hA.mem_toFinset.mpr
      ((sumRep_eq_zero_iff_not_mem_add A s).mp (mem_filter.mp hs).2)
  have hodd : U ≤ ((range X).filter (fun s => Odd (sumRep A s))).card :=
    card_le_card (monotone_filter_right _ fun s _ hs => hs ▸ odd_one)
  have hU : U ≤ 3 * b := by
    apply (Nat.pow_le_pow_iff_left two_ne_zero).mp
    calc
      U ^ 2 ≤ M(A,X) := (Nat.pow_le_pow_left hodd 2).trans (sq_card_odd_sumRep_le_sum A X)
      _ ≤ 3 * X := Nat.le_of_lt (lt_of_not_ge hlarge)
      _ ≤ (3 * b) ^ 2 := by
        dsimp only [X]
        nlinarith only [Nat.le_self_pow two_ne_zero b, hq, hqb]
  have hbalance : 2 * X + E(A,X) = M(A,X) + 2 * Z + U := sumRep_excess_balance A X
  change q * b ≤ E(A,X) at hexcess
  have hscale := Nat.mul_le_mul_right b hq
  omega

-- At this scale the real logarithmic bound follows from X ≤ 3 b² and log 4 ≤ 3.
private theorem sqrt_mul_log_four_adic_le {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ 112 * q ^ 2) :
    let e := 112 * q ^ 2 + j
    let X : ℕ := 2 * 4 ^ e + 1
    √((X : ℝ) * log X) ≤ 50 * q * (2 : ℝ) ^ e := by
  intro e X
  have hN : 1 ≤ (4 : ℕ) ^ e := Nat.one_le_pow _ _ (by decide)
  have hb : (4 : ℝ) ^ e = ((2 : ℝ) ^ e) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm]
  have hX : (X : ℝ) ≤ 3 * ((2 : ℝ) ^ e) ^ 2 := by
    rw [← hb]
    exact_mod_cast (show X ≤ 3 * 4 ^ e by dsimp [X]; omega)
  have hlog : log X ≤ 675 * (q : ℝ) ^ 2 := calc
    log X ≤ log ((4 : ℝ) ^ (e + 1)) := by
      apply log_le_log (by exact_mod_cast (show 0 < X by dsimp [X]; omega))
      exact_mod_cast (show X ≤ 4 ^ (e + 1) by dsimp [X]; rw [pow_succ]; omega)
    _ = ((e : ℝ) + 1) * log 4 := by rw [log_pow, Nat.cast_add_one]
    _ ≤ ((e : ℝ) + 1) * 3 := by
      gcongr
      exact (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans (by norm_num)
    _ ≤ _ := by
      exact_mod_cast (show (e + 1) * 3 ≤ 675 * q ^ 2 by
        dsimp only [e]
        have := Nat.le_self_pow two_ne_zero q
        omega)
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    (X : ℝ) * log X ≤ (3 * ((2 : ℝ) ^ e) ^ 2) * (675 * (q : ℝ) ^ 2) :=
      mul_le_mul hX hlog (log_natCast_nonneg X) (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg ((2 : ℝ) ^ e)) (sq_nonneg (q : ℝ))]

private theorem le_four_adic_exponent (q j : ℕ) : q ≤ 112 * q ^ 2 + j := by
  have := Nat.le_self_pow two_ne_zero q
  omega

/-- For every `q ≥ 10` at least as large as the number of missing sums,
some `j ≤ 112q²` gives the signed excess bound at `X = 2·4^(112q² + j) + 1`. -/
theorem exists_four_adic_first_moment_excess (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (q : ℕ) (hq : 10 ≤ q) (hholes : (A + A)ᶜ.ncard ≤ q) :
    let m := 112 * q ^ 2
    ∃ j ≤ m, let X : ℕ := 2 * 4 ^ (m + j) + 1
      (1 / 100 : ℝ) * √((X : ℝ) * log X) ≤ (M(A,X) : ℝ) - 2 * X := by
  let m := 112 * q ^ 2
  let S := (Icc 1 (4 ^ (2 * m))).filter (· ∈ A)
  obtain ⟨C, _, _, hweak, hcost⟩ := exists_weakSidon_coloring_prefix S (q := q) (by omega)
  obtain ⟨j, hj, hsparse⟩ := Erdos39.exists_sparse_pow_four_family_prefix_of_bounded_differences
    C 2 m (fun i _ hd _ => (hweak i).card_filter_add_mem_le_two hd)
  let N := 4 ^ (m + j)
  let b := 2 ^ (m + j)
  let X := 2 * N + 1
  let F := (S ∩ Icc 1 N).card
  let T := ∑ i, (C i ∩ Icc 1 N).card
  have hb : b ^ 2 = N := pow_right_comm 2 (m + j) 2
  have hqb : q ≤ b := (le_four_adic_exponent q j).trans Nat.lt_two_pow_self.le
  have hN : N ≤ 4 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hF : b ≤ F := by
    have hprefix : S ∩ Icc 1 N = (Icc 1 N).filter (· ∈ A) := by
      ext a
      simp only [S, mem_inter, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨_, ha⟩, hn⟩
        exact ⟨hn, ha⟩
      · rintro ⟨⟨hp, ha⟩, hmem⟩
        exact ⟨⟨⟨hp, ha.trans hN⟩, hmem⟩, hp, ha⟩
    change b ≤ (S ∩ Icc 1 N).card
    rw [hprefix, ← hb]
    exact le_positive_prefix_at_square A hA (by omega) (hholes.trans hqb)
  -- With m = 112q² the family estimate gives 4T² ≤ N.
  have hT : 2 * T ≤ b := by
    apply (Nat.pow_le_pow_iff_left two_ne_zero).mp
    apply Nat.le_of_mul_le_mul_left (c := 28 * q ^ 2) _
      (Nat.mul_pos (by decide) (pow_pos (by omega) _))
    calc
      28 * q ^ 2 * (2 * T) ^ 2 = m * T ^ 2 := by dsimp only [m]; ring
      _ ≤ (m + 1) * T ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ 4 * q ^ 2 * (3 * 2 + 1) * N := hsparse
      _ = _ := by rw [hb]; ring
  have hcostA : q * b ≤ E(A,X) := calc
    q * b ≤ q * (2 * (F - T)) := Nat.mul_le_mul_left q (by omega)
    _ = 2 * q * (F - T) := by ring
    _ ≤ E((S : Set ℕ),X) := hcost N
    _ ≤ _ := by
      apply sum_le_sum
      intro s _
      apply Nat.sub_le_sub_right
      rw [sumRep_def, sumRep_def]
      apply card_le_card
      intro p hp
      simp only [mem_filter, mem_coe, S] at hp ⊢
      exact ⟨hp.1, hp.2.1.2, hp.2.2.2⟩
  have hsigned : 4 * X + q * b ≤ 2 * M(A,X) := by
    dsimp only [X] at hcostA ⊢
    rw [← hb] at hcostA ⊢
    exact signed_excess_at_square A hA hq hqb (hholes.trans hqb) hcostA
  have hreal : 4 * (X : ℝ) + q * (b : ℝ) ≤ 2 * (M(A,X) : ℝ) := by exact_mod_cast hsigned
  have hlog : √((X : ℝ) * log X) ≤ 50 * q * (b : ℝ) := by
    simpa only [b, Nat.cast_pow, Nat.cast_ofNat] using
      sqrt_mul_log_four_adic_le (by omega : 1 ≤ q) hj
  refine ⟨j, hj, ?_⟩
  change (1 / 100 : ℝ) * √((X : ℝ) * log X) ≤ (M(A,X) : ℝ) - 2 * X
  linarith only [hlog, hreal]

/-- If `A + A` is cofinite, the signed first-moment excess is at least
`√(X log X) / 100` at arbitrarily large cutoffs. -/
theorem frequently_sqrt_mul_log_le_first_moment_excess (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∃ᶠ X : ℕ in atTop, (1 / 100 : ℝ) * √((X : ℝ) * log X) ≤ (M(A,X) : ℝ) - 2 * X := by
  rw [frequently_atTop]
  intro R
  let q := max 10 (max (A + A)ᶜ.ncard R)
  obtain ⟨j, _, hj⟩ := exists_four_adic_first_moment_excess A hA q
    (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))
  let e := 112 * q ^ 2 + j
  refine ⟨2 * 4 ^ e + 1, ?_, hj⟩
  have hq : R ≤ q := (le_max_right ..).trans (le_max_right ..)
  have hN : q ≤ 4 ^ e := (le_four_adic_exponent q j).trans (Nat.lt_pow_self (by decide)).le
  omega

/-- The first representation moment exceeds `2X + K√X` infinitely often
for every fixed real `K`. -/
theorem frequently_two_mul_add_sqrt_lt_first_moment (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (K : ℝ) : ∃ᶠ X : ℕ in atTop, 2 * (X : ℝ) + K * √(X : ℝ) < (M(A,X) : ℝ) := by
  have hlim : Tendsto (fun X : ℕ => √(log X)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply ((frequently_sqrt_mul_log_le_first_moment_excess A hA).and_eventually
    ((hlim.eventually_gt_atTop (100 * K)).and (eventually_gt_atTop 0))).mono
  rintro X ⟨h, hK, hX⟩
  rw [sqrt_mul (Nat.cast_nonneg X)] at h
  have hstrict := mul_lt_mul_of_pos_right hK (sqrt_pos.mpr (Nat.cast_pos.mpr hX))
  change 100 * K * √(X : ℝ) < √(log X) * √(X : ℝ) at hstrict
  linarith

end ErdosSwarm.Erdos28
