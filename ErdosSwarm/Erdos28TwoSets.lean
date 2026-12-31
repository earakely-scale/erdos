import ErdosSwarm.Erdos28Radix
import Mathlib.Data.Nat.Log

/-!
# The analogue of Erdős Problem 28 for two different sets is false

Let `C` be the set of naturals with base-four digits in `{0, 1}`, and let `2 C` be its image under
doubling. Every natural is `a + b` with `a ∈ C` and `b ∈ 2 C` in exactly one way
(`existsUnique_radixCantor_mixed`). Both sets have between `√N / 2` and `2 √N` elements below every
`N`, the order of magnitude that a counterexample to Problem 28 would have. So the statement of
Problem 28 with `A + B` in place of `A + A` fails, also for two sets of this size. A proof of
Problem 28 has to use that both summands come from the same set.

The example is classical. It gives no information on the limsup for a single set.
-/

namespace ErdosSwarm.Erdos28

open Filter Finset
open scoped Pointwise

/-- The number of pairs `(a, b)` with `a ∈ A`, `b ∈ B` and `a + b = n`. -/
noncomputable def pairRep (A B : Set ℕ) (n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n}.ncard

/-- The numbers `2 * c` with `c ∈ radixCantor`: all base-four digits are `0` or `2`. -/
def doubledCantor : Set ℕ := (fun x => 2 * x) '' radixCantor

/-- Every natural is a sum `a + b` with `a ∈ radixCantor` and `b ∈ doubledCantor` in exactly one
way. -/
theorem pairRep_radixCantor_doubledCantor (n : ℕ) : pairRep radixCantor doubledCantor n = 1 := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, hu⟩ := existsUnique_radixCantor_mixed n
  refine Set.ncard_eq_one.2 ⟨(x, 2 * y), Set.eq_singleton_iff_unique_mem.2
    ⟨⟨hx, ⟨y, hy, rfl⟩, hxy⟩, ?_⟩⟩
  rintro ⟨a, b⟩ ⟨ha, ⟨z, hz, rfl⟩, hab⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (a, z) ⟨ha, hz, hab⟩)
  rfl

private theorem prefixCount_le_prefixCount {A : Set ℕ} {M N : ℕ} (h : M ≤ N) :
    prefixCount A M ≤ prefixCount A N :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio h))
    ((Set.finite_Iio N).inter_of_right _)

/-- If `A + B = ℕ`, then `A` and `B` have at least `N` pairs of elements below `N`. -/
theorem le_prefixCount_mul_prefixCount {A B : Set ℕ} (h : A + B = Set.univ) (N : ℕ) :
    N ≤ prefixCount A N * prefixCount B N := by
  have hsub : Set.Iio N ⊆ (fun p : ℕ × ℕ => p.1 + p.2) '' ((A ∩ Set.Iio N) ×ˢ (B ∩ Set.Iio N)) := by
    intro n hn
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.1 (h ▸ Set.mem_univ n)
    rw [Set.mem_Iio] at hn
    exact ⟨(a, b), ⟨⟨ha, Set.mem_Iio.2 (by omega)⟩, hb, Set.mem_Iio.2 (by omega)⟩, hab⟩
  have hfin : ((A ∩ Set.Iio N) ×ˢ (B ∩ Set.Iio N)).Finite :=
    ((Set.finite_Iio N).inter_of_right _).prod ((Set.finite_Iio N).inter_of_right _)
  calc N = (Set.Iio N).ncard := by
        rw [← Finset.coe_range, Set.ncard_coe_finset, card_range]
    _ ≤ _ := Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ _ := Set.ncard_image_le hfin
    _ = _ := Set.ncard_prod

/-- `radixCantor` has at most `2 √N` elements below `N`. -/
theorem prefixCount_radixCantor_sq_le (N : ℕ) : prefixCount radixCantor N ^ 2 ≤ 4 * N := by
  obtain rfl | hN := Nat.eq_zero_or_pos N
  · simp
  have h1 := prefixCount_le_prefixCount (A := radixCantor)
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) N).le
  rw [prefixCount_radixCantor_pow_four] at h1
  calc _ ≤ (2 ^ (Nat.log 4 N + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 4 * 4 ^ Nat.log 4 N := by rw [← pow_mul, mul_comm, pow_mul, pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 4 hN.ne')

/-- `doubledCantor` has at most as many elements below `N` as `radixCantor`. -/
theorem prefixCount_doubledCantor_le (N : ℕ) :
    prefixCount doubledCantor N ≤ prefixCount radixCantor N := by
  have hfin : (radixCantor ∩ Set.Iio N).Finite := (Set.finite_Iio N).inter_of_right _
  refine (Set.ncard_le_ncard ?_ (hfin.image fun x => 2 * x)).trans (Set.ncard_image_le hfin)
  rintro _ ⟨⟨x, hx, rfl⟩, hlt⟩
  have hlt' : 2 * x < N := hlt
  exact ⟨x, ⟨hx, Set.mem_Iio.2 (by omega)⟩, rfl⟩

/-- **Two sets with unique sums.** There are `A` and `B`, both with between `√N / 2` and `2 √N`
elements below every `N`, such that every natural is `a + b` with `a ∈ A`, `b ∈ B` in exactly one
way. -/
theorem exists_pairRep_eq_one : ∃ A B : Set ℕ, (∀ n, pairRep A B n = 1) ∧
    ∀ N, (N ≤ 4 * prefixCount A N ^ 2 ∧ prefixCount A N ^ 2 ≤ 4 * N) ∧
      N ≤ 4 * prefixCount B N ^ 2 ∧ prefixCount B N ^ 2 ≤ 4 * N := by
  refine ⟨radixCantor, doubledCantor, pairRep_radixCantor_doubledCantor, fun N => ?_⟩
  have huniv : radixCantor + doubledCantor = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun n => ?_
    obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, -⟩ := existsUnique_radixCantor_mixed n
    exact Set.mem_add.2 ⟨x, hx, 2 * y, ⟨y, hy, rfl⟩, hxy⟩
  have h1 := le_prefixCount_mul_prefixCount huniv N
  have h2 := prefixCount_radixCantor_sq_le N
  have h3 := prefixCount_doubledCantor_le N
  generalize prefixCount radixCantor N = a at *
  generalize prefixCount doubledCantor N = b at *
  refine ⟨⟨by nlinarith, h2⟩, ?_, (Nat.pow_le_pow_left h3 2).trans h2⟩
  by_contra! hb
  -- `N² ≤ a² b² ≤ 4 N b² < N²`
  have h4 : N ^ 2 ≤ a ^ 2 * b ^ 2 := by rw [← mul_pow]; exact Nat.pow_le_pow_left h1 2
  have h5 : a ^ 2 * b ^ 2 ≤ 4 * N * b ^ 2 := Nat.mul_le_mul_right _ h2
  have hN : 0 < N := by omega
  nlinarith

/-- **The two-set analogue of Problem 28 is false**, also for sets that both have between `√N / 2`
and `2 √N` elements below every `N`. -/
theorem not_erdos_28_two_sets : ¬ ∀ A B : Set ℕ,
    (∀ N, (N ≤ 4 * prefixCount A N ^ 2 ∧ prefixCount A N ^ 2 ≤ 4 * N) ∧
      N ≤ 4 * prefixCount B N ^ 2 ∧ prefixCount B N ^ 2 ≤ 4 * N) →
    (A + B)ᶜ.Finite → limsup (fun n : ℕ => (pairRep A B n : ℕ∞)) atTop = ⊤ := by
  intro h
  obtain ⟨A, B, h1, h2⟩ := exists_pairRep_eq_one
  have huniv : A + B = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun n => ?_
    obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 (h1 n)
    obtain ⟨ha, hb, hab⟩ := hp.symm ▸ Set.mem_singleton p
    exact Set.mem_add.2 ⟨p.1, ha, p.2, hb, hab⟩
  have h3 := h A B h2 (by simp [huniv])
  simp [h1] at h3

end ErdosSwarm.Erdos28
