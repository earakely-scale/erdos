import FormalConjectures.ErdosProblems.«494»

/-!
# Erdős #494: a `k`-set is not determined by its multiset of `k`-sums (Kruyt)

FC `Erdos494.erdos_494.variants.k_eq_card` (category `research solved`): for every `k > 2`,
`Erdos494Unique k k` fails.

If `|A| = k`, the only `k`-subset of `A` is `A` itself (`Finset.powersetCard_self`), so the
multiset `A_k` of `k`-sums is the singleton `{∑ A}`. Two different `k`-sets with equal sums
therefore have equal `A_k`. Kruyt rotates `A` about its centroid. We use the simpler pair
`A = C ∪ {1, −1}` and `B = C ∪ {i, −i}`, where `C = {2, 3, …, k − 1}`. Both have `k` elements and
sum `∑ C`, and `1 ∈ A \ B`. This works for every `k ≥ 2`. For `k = 1`, by contrast, `A_1 = A`, so
`Erdos494Unique 1 1` holds (`unique_one_one`).
-/

namespace ErdosSwarm.Erdos494

open Finset Complex

/-- For a `k`-set `A`, the multiset of `k`-sums is `{∑ A}`. -/
theorem sumMultiset_card (A : Finset ℂ) :
    Erdos494.sumMultiset A A.card = {A.sum id} := by
  simp [Erdos494.sumMultiset, Finset.powersetCard_self]

/-- The common part `C = {2, 3, …, k − 1}`, written as `j + 2` for `j < k − 2`. -/
noncomputable def core (k : ℕ) : Finset ℂ :=
  (range (k - 2)).image fun j : ℕ => (j : ℂ) + 2

theorem card_core (k : ℕ) : (core k).card = k - 2 := by
  rw [core, card_image_of_injective _ fun a b h => by simpa using h, card_range]

/-- Every point of `C` is real and at least `2`. -/
theorem mem_core {k : ℕ} {z : ℂ} (hz : z ∈ core k) : 2 ≤ z.re ∧ z.im = 0 := by
  obtain ⟨j, -, rfl⟩ := mem_image.1 hz
  simp

/-- `A = {1, −1} ∪ C`. -/
noncomputable def setA (k : ℕ) : Finset ℂ := insert 1 (insert (-1) (core k))

/-- `B = {i, −i} ∪ C`. -/
noncomputable def setB (k : ℕ) : Finset ℂ := insert I (insert (-I) (core k))

theorem neg_one_notMem_core (k : ℕ) : (-1 : ℂ) ∉ core k :=
  fun h => by have := (mem_core h).1; norm_num at this

theorem one_notMem (k : ℕ) : (1 : ℂ) ∉ insert (-1) (core k) := by
  rw [mem_insert, not_or]
  exact ⟨by norm_num [Complex.ext_iff], fun h => by have := (mem_core h).1; norm_num at this⟩

theorem neg_I_notMem_core (k : ℕ) : -I ∉ core k :=
  fun h => by have := (mem_core h).2; norm_num at this

theorem I_notMem (k : ℕ) : I ∉ insert (-I) (core k) := by
  rw [mem_insert, not_or]
  exact ⟨by norm_num [Complex.ext_iff], fun h => by have := (mem_core h).2; norm_num at this⟩

theorem card_setA {k : ℕ} (hk : 2 ≤ k) : (setA k).card = k := by
  rw [setA, card_insert_of_notMem (one_notMem k), card_insert_of_notMem (neg_one_notMem_core k),
    card_core]
  omega

theorem card_setB {k : ℕ} (hk : 2 ≤ k) : (setB k).card = k := by
  rw [setB, card_insert_of_notMem (I_notMem k), card_insert_of_notMem (neg_I_notMem_core k),
    card_core]
  omega

/-- `A` and `B` have the same sum `∑ C`. -/
theorem sum_setA_eq_sum_setB (k : ℕ) : (setA k).sum id = (setB k).sum id := by
  rw [setA, setB, sum_insert (one_notMem k), sum_insert (neg_one_notMem_core k),
    sum_insert (I_notMem k), sum_insert (neg_I_notMem_core k)]
  simp

/-- `1 ∈ A` but `1 ∉ B`. -/
theorem setA_ne_setB (k : ℕ) : setA k ≠ setB k := by
  intro h
  have h1 : (1 : ℂ) ∈ setB k := h ▸ mem_insert_self _ _
  rw [setB, mem_insert, mem_insert] at h1
  rcases h1 with h1 | h1 | h1
  · simp [Complex.ext_iff] at h1
  · simp [Complex.ext_iff] at h1
  · have := (mem_core h1).1; norm_num at this

/-- For every `k ≥ 2`, a `k`-set is not determined by its multiset of `k`-sums. -/
theorem not_unique_self {k : ℕ} (hk : 2 ≤ k) : ¬ Erdos494.Erdos494Unique k k := by
  intro h
  refine setA_ne_setB k (h _ _ (card_setA hk) (card_setB hk) ?_)
  have hA := sumMultiset_card (setA k)
  have hB := sumMultiset_card (setB k)
  rw [card_setA hk] at hA
  rw [card_setB hk] at hB
  rw [hA, hB, sum_setA_eq_sum_setB k]

/-- FC `erdos_494.variants.k_eq_card`: `Erdos494Unique k k` fails for every `k > 2`. -/
theorem k_eq_card : ∀ k > 2, ¬ Erdos494.Erdos494Unique k k :=
  fun _ hk => not_unique_self hk.le

/-- The boundary case `k = 1`: a one-point set is its own `1`-sum, so uniqueness holds. -/
theorem unique_one_one : Erdos494.Erdos494Unique 1 1 := by
  intro A B hA hB h
  obtain ⟨a, rfl⟩ := card_eq_one.1 hA
  obtain ⟨b, rfl⟩ := card_eq_one.1 hB
  have hA' := sumMultiset_card {a}
  have hB' := sumMultiset_card {b}
  rw [card_singleton] at hA' hB'
  rw [hA', hB'] at h
  simpa using h

end ErdosSwarm.Erdos494
