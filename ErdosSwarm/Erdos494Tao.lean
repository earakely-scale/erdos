import FormalConjectures.ErdosProblems.«494»

/-!
# Erdős #494: a `2k`-set is not determined by its `k`-sums (Tao), and the product version fails

FC `Erdos494.erdos_494.variants.card_eq_2k` (category `research solved`): for every `k > 2`,
`Erdos494Unique k (2 * k)` fails.

Tao's observation: if `|A| = 2k` and `∑ A = 0`, then `s ↦ A \ s` is an involution of the
`k`-subsets of `A`, and `∑ s = -∑ (A \ s)`. So the `k`-sums of `A` are the negatives of the
`k`-sums of `A`, which are the `k`-sums of `-A` (`sumMultiset_neg`). Our set is
`A = {1, 2, …, 2k - 1} ∪ {-N}` with `N = 1 + 2 + ⋯ + (2k - 1)`. It contains `1` but not `-1`,
so `A ≠ -A`. This works for every `k ≥ 2`.

FC `Erdos494.erdos_494.variants.product` (category `research solved`): the product version
fails. Steinerberger's example, with `ζ = e^{2πi/6}`, is `A = {1, ζ, ζ², ζ⁴}` and
`B = {1, ζ², ζ³, ζ⁴}`. Both multisets of products of three elements are `{1, ζ, ζ³, ζ⁵}`.
In exponents mod 6 these are the 3-sums of `{0, 1, 2, 4}` and of `{0, 2, 3, 4}`, which
`decide` compares.
-/

namespace ErdosSwarm.Erdos494

open Finset Complex

/- ### `|A| = 2k`: the sets `A` and `-A` -/

/-- If `|A| = 2k` and `∑ A = 0`, then `-A` has the same multiset of `k`-sums as `A`. -/
theorem sumMultiset_neg (A : Finset ℂ) (k : ℕ) (hA : A.card = 2 * k) (hs : A.sum id = 0) :
    Erdos494.sumMultiset A k = Erdos494.sumMultiset (A.map (Equiv.neg ℂ).toEmbedding) k := by
  unfold Erdos494.sumMultiset
  rw [powersetCard_map, map_val, Multiset.map_map]
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (powersetCard k A).nodup
    (powersetCard k A).nodup (fun s _ => A \ s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_val, mem_powersetCard] at hs ⊢
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hs.1]; omega⟩
  · intro s hs t ht h
    rw [mem_val, mem_powersetCard] at hs ht
    rw [← Finset.sdiff_sdiff_eq_self hs.1, ← Finset.sdiff_sdiff_eq_self ht.1, h]
  · intro t ht
    rw [mem_val, mem_powersetCard] at ht
    refine ⟨A \ t, ?_, Finset.sdiff_sdiff_eq_self ht.1⟩
    rw [mem_val, mem_powersetCard]
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset ht.1]; omega⟩
  · intro s hsA
    rw [mem_val, mem_powersetCard] at hsA
    have h := sum_sdiff (f := id) hsA.1
    rw [hs] at h
    show s.sum id = ((A \ s).map (Equiv.neg ℂ).toEmbedding).sum id
    rw [sum_map]
    simp only [Equiv.coe_toEmbedding, Equiv.neg_apply, id]
    rw [show ∑ x ∈ A \ s, -x = -∑ x ∈ A \ s, x from sum_neg_distrib (fun x : ℂ => x)]
    simp only [id] at h
    linear_combination h

/-- `N = 1 + 2 + ⋯ + (2k - 1)`. -/
def total (k : ℕ) : ℕ := ∑ j ∈ range (2 * k - 1), (j + 1)

/-- `{1, 2, …, 2k - 1}`. -/
noncomputable def pos (k : ℕ) : Finset ℂ := (range (2 * k - 1)).image fun j : ℕ => ((j + 1 : ℕ) : ℂ)

/-- `A = {1, 2, …, 2k - 1} ∪ {-N}`. -/
noncomputable def taoSet (k : ℕ) : Finset ℂ := insert (-(total k : ℂ)) (pos k)

theorem pos_inj : Function.Injective fun j : ℕ => ((j + 1 : ℕ) : ℂ) :=
  fun a b h => by simpa using h

theorem card_pos (k : ℕ) : (pos k).card = 2 * k - 1 := by
  rw [pos, card_image_of_injective _ pos_inj, card_range]

theorem sum_pos (k : ℕ) : (pos k).sum id = (total k : ℂ) := by
  rw [pos, sum_image fun a _ b _ h => pos_inj h, total]
  push_cast
  rfl

theorem three_le_total {k : ℕ} (hk : 2 ≤ k) : 3 ≤ total k := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * k - 1 = m + 2 := ⟨2 * k - 3, by omega⟩
  rw [total, hm, sum_range_succ, sum_range_succ]
  omega

theorem neg_total_notMem_pos (k : ℕ) : -(total k : ℂ) ∉ pos k := by
  intro h
  obtain ⟨j, -, hj⟩ := mem_image.1 h
  have h' : ((j + 1 + total k : ℕ) : ℂ) = 0 := by push_cast at hj ⊢; linear_combination hj
  exact absurd (Nat.cast_eq_zero.1 h') (by omega)

theorem card_taoSet {k : ℕ} (hk : 1 ≤ k) : (taoSet k).card = 2 * k := by
  rw [taoSet, card_insert_of_notMem (neg_total_notMem_pos k), card_pos]
  omega

theorem sum_taoSet (k : ℕ) : (taoSet k).sum id = 0 := by
  rw [taoSet, sum_insert (neg_total_notMem_pos k), sum_pos]
  simp

theorem one_mem_taoSet {k : ℕ} (hk : 1 ≤ k) : (1 : ℂ) ∈ taoSet k := by
  refine mem_insert_of_mem (mem_image.2 ⟨0, mem_range.2 (by omega), by simp⟩)

theorem neg_one_notMem_taoSet {k : ℕ} (hk : 2 ≤ k) : (-1 : ℂ) ∉ taoSet k := by
  rw [taoSet, mem_insert, not_or]
  constructor
  · intro h
    have h' : ((total k : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by push_cast; linear_combination h
    have := three_le_total hk
    exact absurd (Nat.cast_injective h') (by omega)
  · intro h
    obtain ⟨j, -, hj⟩ := mem_image.1 h
    have h' : ((j + 2 : ℕ) : ℂ) = 0 := by push_cast at hj ⊢; linear_combination hj
    exact absurd (Nat.cast_eq_zero.1 h') (by omega)

/-- Tao: for `k ≥ 2`, the `2k`-sets `A` and `-A` differ but have the same `k`-sums. -/
theorem not_unique_two_mul {k : ℕ} (hk : 2 ≤ k) : ¬Erdos494.Erdos494Unique k (2 * k) := by
  intro h
  have hA := card_taoSet (by omega : 1 ≤ k)
  have hAB := h _ _ hA (by rw [card_map, hA])
    (sumMultiset_neg _ k hA (sum_taoSet k))
  have h1 : (1 : ℂ) ∈ (taoSet k).map (Equiv.neg ℂ).toEmbedding := hAB ▸ one_mem_taoSet (by omega)
  rw [mem_map_equiv] at h1
  exact neg_one_notMem_taoSet hk (by simpa using h1)

/-- FC `erdos_494.variants.card_eq_2k`. -/
theorem card_eq_2k : ∀ k > 2, ¬Erdos494.Erdos494Unique k (2 * k) :=
  fun _ hk => not_unique_two_mul (by omega)

/- ### The product version: Steinerberger's example -/

/-- `ζ = e^{2πi/6}`, a primitive sixth root of unity. -/
noncomputable def zeta6 : ℂ := exp (2 * Real.pi * I / 6)

theorem isPrimitiveRoot_zeta6 : IsPrimitiveRoot zeta6 6 :=
  Complex.isPrimitiveRoot_exp 6 (by norm_num)

/-- `i ↦ ζ^i` on `Fin 6`. -/
noncomputable def zpow6 : Fin 6 ↪ ℂ :=
  ⟨fun i => zeta6 ^ (i : ℕ), fun i j h => Fin.ext (isPrimitiveRoot_zeta6.pow_inj i.2 j.2 h)⟩

/-- `A = {1, ζ, ζ², ζ⁴}`. -/
noncomputable def prodA : Finset ℂ := ({0, 1, 2, 4} : Finset (Fin 6)).map zpow6

/-- `B = {1, ζ², ζ³, ζ⁴}`. -/
noncomputable def prodB : Finset ℂ := ({0, 2, 3, 4} : Finset (Fin 6)).map zpow6

theorem zeta6_pow_mod (n : ℕ) : zeta6 ^ n = zeta6 ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, isPrimitiveRoot_zeta6.pow_eq_one,
    one_pow, one_mul]

/-- The product of `{ζ^i : i ∈ s}` is `ζ^((∑ s) mod 6)`. -/
theorem prod_map_zpow6 (s : Finset (Fin 6)) :
    (s.map zpow6).prod id = zeta6 ^ ((∑ i ∈ s, (i : ℕ)) % 6) := by
  rw [prod_map, ← zeta6_pow_mod, ← prod_pow_eq_pow_sum]
  rfl

theorem prodMultiset_map (s : Finset (Fin 6)) :
    Erdos494.prodMultiset (s.map zpow6) 3 =
      ((s.powersetCard 3).val.map fun t : Finset (Fin 6) => (∑ i ∈ t, (i : ℕ)) % 6).map
        (zeta6 ^ ·) := by
  unfold Erdos494.prodMultiset
  rw [powersetCard_map, map_val, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun t _ => prod_map_zpow6 t

/-- In exponents: the 3-sums mod 6 of `{0, 1, 2, 4}` and `{0, 2, 3, 4}` agree. -/
theorem exponents_eq :
    (((({0, 1, 2, 4} : Finset (Fin 6)).powersetCard 3).val.map
        fun t : Finset (Fin 6) => (∑ i ∈ t, (i : ℕ)) % 6) : Multiset ℕ) =
      ((({0, 2, 3, 4} : Finset (Fin 6)).powersetCard 3).val.map
        fun t : Finset (Fin 6) => (∑ i ∈ t, (i : ℕ)) % 6) := by
  decide

theorem prodMultiset_eq : Erdos494.prodMultiset prodA 3 = Erdos494.prodMultiset prodB 3 := by
  rw [prodA, prodB, prodMultiset_map, prodMultiset_map, exponents_eq]

theorem zero_notMem_map (s : Finset (Fin 6)) : (0 : ℂ) ∉ s.map zpow6 := by
  rw [mem_map]
  rintro ⟨i, -, hi⟩
  exact pow_ne_zero _ (isPrimitiveRoot_zeta6.ne_zero (by norm_num)) hi

/-- FC `erdos_494.variants.product` (Steinerberger). -/
theorem product :
    ∃ (A B : Finset ℂ), 3 < A.card ∧ A.card = B.card ∧ (0 : ℂ) ∉ A ∧ (0 : ℂ) ∉ B ∧
      Erdos494.prodMultiset A 3 = Erdos494.prodMultiset B 3 ∧ A ≠ B := by
  refine ⟨prodA, prodB, ?_, ?_, zero_notMem_map _, zero_notMem_map _, prodMultiset_eq, ?_⟩
  · rw [prodA, card_map]; decide
  · rw [prodA, prodB, card_map, card_map]; decide
  · rw [prodA, prodB, Ne, map_inj]; decide

end ErdosSwarm.Erdos494
