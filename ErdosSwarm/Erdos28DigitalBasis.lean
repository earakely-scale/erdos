import ErdosSwarm.Erdos28Radix
import ErdosSwarm.Erdos28HighRepLowerDensity

/-!
# A base-four additive basis for Erdős problem 28

Let `C` consist of the naturals with base-four digits 0 or 1, and let `B` be
its image under doubling. Every natural has a unique representation with its
first summand in `C` and its second in `B`. Outside the two sumsets `C + C`
and `B + B`, swapping those summands gives exactly two ordered representations
in `C ∪ B`. The two sumsets together contain at most `2 * 3^k` numbers below
`4^k`. The lower-density bound for fourfold sums then rules out a uniform
bound on the representation counts of this basis.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter
open scoped Pointwise Topology

local notation "C" => radixCantor
local notation "B" => (fun x : ℕ => 2 * x) '' radixCantor

/-- The union of the two classes of summands in the mixed base-four decomposition. -/
def digitalBasis : Set ℕ := C ∪ B

/-- Every natural number is a sum of two elements of the digital basis. -/
theorem digitalBasis_add_self : digitalBasis + digitalBasis = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hsum⟩, _⟩ := existsUnique_radixCantor_mixed n
  exact Set.mem_add.mpr ⟨x, Or.inl hx, 2 * y, Or.inr ⟨y, hy, rfl⟩, hsum⟩

/-- Outside the two unmixed sumsets, the mixed pair and its swap are the
only ordered representations. -/
theorem sumRep_digitalBasis_eq_two {n : ℕ} (hn : n ∉ (C + C) ∪ (B + B)) :
    sumRep digitalBasis n = 2 := by
  classical
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hsum⟩, huniq⟩ := existsUnique_radixCantor_mixed n
  change x + 2 * y = n at hsum
  have hxy : x ≠ 2 * y := by
    intro he
    exact hn (Or.inl (Set.mem_add.mpr ⟨x, hx, 2 * y, he ▸ hx, hsum⟩))
  have mixed {a b : ℕ} (ha : a ∈ C) (hb : b ∈ B) (hab : a + b = n) :
      a = x ∧ b = 2 * y := by
    obtain ⟨j, hj, rfl⟩ := hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq (a, j) ⟨ha, hj, hab⟩)
    exact ⟨rfl, rfl⟩
  have hxA : x ∈ digitalBasis := Or.inl hx
  have hyA : 2 * y ∈ digitalBasis := Or.inr ⟨y, hy, rfl⟩
  have hreps : (Finset.antidiagonal n).filter
      (fun p : ℕ × ℕ => p.1 ∈ digitalBasis ∧ p.2 ∈ digitalBasis) =
      {(x, 2 * y), (2 * y, x)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, ha, hb⟩
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (hn (Or.inl (Set.mem_add.mpr ⟨a, ha, b, hb, hab⟩))).elim
      · exact Or.inl (mixed ha hb hab)
      · exact Or.inr (mixed hb ha ((Nat.add_comm b a).trans hab)).symm
      · exact (hn (Or.inr (Set.mem_add.mpr ⟨a, ha, b, hb, hab⟩))).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hsum, hxA, hyA⟩
      · exact ⟨(Nat.add_comm _ _).trans hsum, hyA, hxA⟩
  rw [sumRep_def, hreps, Finset.card_pair (fun h => hxy (Prod.mk.inj h).1)]

/-- The unmixed sumsets together occupy at most twice as many places as
`C + C` below the same cutoff. -/
private theorem prefixCount_unmixed_le (N : ℕ) :
    prefixCount ((C + C) ∪ (B + B)) N ≤ 2 * prefixCount (C + C) N := by
  let S := (C + C) ∩ Set.Iio N
  have hS : S.Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  have hcover : ((C + C) ∪ (B + B)) ∩ Set.Iio N ⊆ S ∪ (fun x : ℕ => 2 * x) '' S := by
    rintro n ⟨hn | hn, hnN⟩
    · exact Or.inl ⟨hn, hnN⟩
    · obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Set.mem_add.mp hn
      change 2 * a + 2 * b < N at hnN
      exact Or.inr ⟨a + b, ⟨Set.add_mem_add ha hb, by change a + b < N; omega⟩, Nat.mul_add ..⟩
  calc
    _ ≤ (S ∪ (fun x : ℕ => 2 * x) '' S).ncard := Set.ncard_le_ncard hcover (hS.union (hS.image _))
    _ ≤ S.ncard + ((fun x : ℕ => 2 * x) '' S).ncard := Set.ncard_union_le _ _
    _ ≤ S.ncard + S.ncard := Nat.add_le_add_left (Set.ncard_image_le hS) _
    _ = _ := (two_mul _).symm

/-- At most `2 * 3^k` integers below `4^k` belong to either unmixed sumset. -/
theorem prefixCount_digitalBasis_unmixed_pow_four_le (k : ℕ) :
    prefixCount ((C + C) ∪ (B + B)) (4 ^ k) ≤ 2 * 3 ^ k := by
  simpa only [prefixCount_radixCantor_add_self_pow_four] using prefixCount_unmixed_le (4 ^ k)

/-- The same count bounds the integers at which the ordered representation count differs from two. -/
theorem prefixCount_digitalBasis_exceptions_pow_four_le (k : ℕ) :
    prefixCount {n | sumRep digitalBasis n ≠ 2} (4 ^ k) ≤ 2 * 3 ^ k := by
  apply le_trans _ (prefixCount_digitalBasis_unmixed_pow_four_le k)
  apply Set.ncard_le_ncard (Set.inter_subset_inter_left _ ?_)
  intro n he
  by_contra hn
  exact he (sumRep_digitalBasis_eq_two hn)

/-- A four-adic prefix estimate bounds the partial density at every cutoff
between two consecutive powers of four. -/
private theorem hasDensity_zero_of_four_adic_bound {S : Set ℕ}
    (hS : ∀ k : ℕ, prefixCount S (4 ^ k) ≤ 2 * 3 ^ k) : S.HasDensity 0 := by
  have hlog : Tendsto (Nat.log 4) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨4 ^ k, fun _ h => Nat.le_log_of_pow_le (by decide) h⟩
  have hgeom := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (3 / 4 : ℝ)) (by norm_num)).comp hlog
  have hlim : Tendsto (fun N : ℕ => 6 * (3 / 4 : ℝ) ^ Nat.log 4 N) atTop (𝓝 0) := by
    simpa using hgeom.const_mul 6
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => by positivity)
  filter_upwards [eventually_gt_atTop 0] with N hN
  let k := Nat.log 4 N
  have hlo : (4 : ℕ) ^ k ≤ N := Nat.pow_log_le_self 4 hN.ne'
  have hhi : N < 4 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hcount : prefixCount S N ≤ 2 * 3 ^ (k + 1) :=
    (Set.ncard_le_ncard (Set.inter_subset_inter_right S (Set.Iio_subset_Iio hhi.le))).trans (hS _)
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  change (prefixCount S N : ℝ) / N ≤ 6 * (3 / 4 : ℝ) ^ k
  calc
    _ ≤ 2 * (3 : ℝ) ^ (k + 1) / (4 : ℝ) ^ k :=
      div_le_div₀ (by positivity) (by exact_mod_cast hcount) (by positivity) (by exact_mod_cast hlo)
    _ = _ := by rw [div_pow, pow_succ]; ring

private theorem digitalBasis_exceptions_haveDensity_zero :
    {n | sumRep digitalBasis n ≠ 2}.HasDensity 0 :=
  hasDensity_zero_of_four_adic_bound prefixCount_digitalBasis_exceptions_pow_four_le

/-- The exceptional integers have upper natural density zero. -/
theorem upperDensity_digitalBasis_exceptions :
    {n | sumRep digitalBasis n ≠ 2}.upperDensity = 0 :=
  digitalBasis_exceptions_haveDensity_zero.limsup_eq

/-- Exactly two ordered representations occur on a set of natural density one. -/
theorem hasDensity_one_sumRep_digitalBasis_eq_two :
    {n | sumRep digitalBasis n = 2}.HasDensity 1 := by
  have h := Set.HasDensity.univ_nat_hasDensity_one.sub digitalBasis_exceptions_haveDensity_zero
  rw [sub_zero] at h
  apply h.congr
  intro N
  apply sub_eq_iff_eq_add.mpr
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio,
    ← add_div, ← Nat.cast_add]
  congr 2
  let S := {n | sumRep digitalBasis n = 2}
  change N = (S ∩ Set.Iio N).ncard + (Sᶜ ∩ Set.Iio N).ncard
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iio N) S (Set.finite_Iio N)
  simpa only [Set.sdiff_eq, Set.inter_comm (Set.Iio N), Nat.ncard_Iio] using hpart.symm

/-- For each threshold some ordered representation count of the digital basis exceeds it. -/
theorem sumRep_digitalBasis_unbounded (M : ℕ) : ∃ n, M < sumRep digitalBasis n := by
  by_contra! hcap
  have hpos := one_div_le_lowerDensity_four_le_sumRep digitalBasis (by simp [digitalBasis_add_self])
    M hcap
  have hz : {n | 4 ≤ sumRep digitalBasis n}.HasDensity 0 := by
    apply hasDensity_zero_of_four_adic_bound
    intro k
    apply le_trans _ (prefixCount_digitalBasis_exceptions_pow_four_le k)
    apply Set.ncard_le_ncard (Set.inter_subset_inter_left _ ?_)
    exact fun _ hn => ne_of_gt (lt_of_lt_of_le (by decide : 2 < 4) hn)
  have hlower : {n | 4 ≤ sumRep digitalBasis n}.lowerDensity = 0 := hz.liminf_eq
  rw [hlower] at hpos
  exact (not_le_of_gt (by positivity)) hpos

end ErdosSwarm.Erdos28
