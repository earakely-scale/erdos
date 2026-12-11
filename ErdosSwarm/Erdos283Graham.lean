import FormalConjectures.ErdosProblems.«283»

/-!
# Erdős Problem 283, Graham's theorem (`p(x) = x`)

Every integer `m ≥ 78` is a sum of distinct positive integers whose reciprocals sum to `1`
(Graham 1963). This is `erdos_283.variants.graham : Condition X`.

Call `m` a *Graham sum* if `m = ∑ S` for a finite set `S ⊆ [2, ∞)` with `∑_{s ∈ S} 1/s = 1`.

* `IsGrahamSum.scale`: if `S` gives `n` and `T ⊆ [2, ∞)` has `∑_{t ∈ T} 1/t = 1 - 1/k` and misses
  `k • S`, then `T ∪ k • S` gives `∑ T + k n`.
* Three instances: `{2} ∪ 2S` gives `2n + 2`, `{3, 4, 6} ∪ 4S` gives `4n + 13`, and
  `{4, 5, 6, 10, 30} ∪ 4S` gives `4n + 55` (`4S ⊆ 4ℤ ∩ [8, ∞)`, so there are no collisions).
* `isGrahamSum_of_mem_range`: the base cases `78 ≤ m ≤ 366`, one witness list each, checked by
  `decide +kernel` through the Boolean checker `checkWitness`.
* `isGrahamSum_of_le`: every `m ≥ 78` by strong induction (`m = 2n + 2`, `4n + 13` or `4n + 55`
  with `78 ≤ n < m` once `m ≥ 367`).
* `graham`: the FC statement, through `Finset.orderEmbOfFin` of `{0} ∪ S`.
-/

namespace ErdosSwarm.Erdos283

open Finset Polynomial

/-- `m` is a sum of distinct integers `≥ 2` whose reciprocals sum to `1`. -/
def IsGrahamSum (m : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ s ∈ S, 2 ≤ s) ∧ ∑ s ∈ S, (1 : ℚ) / s = 1 ∧ ∑ s ∈ S, s = m

/-- The scaling step: `T ∪ k • S` represents `∑ T + k n`. -/
theorem IsGrahamSum.scale {n k : ℕ} (hk : 0 < k) (hn : IsGrahamSum n) (T : Finset ℕ)
    (hT2 : ∀ t ∈ T, 2 ≤ t) (hTrec : ∑ t ∈ T, (1 : ℚ) / t = 1 - 1 / k)
    (hTdisj : ∀ t ∈ T, ∀ s, 2 ≤ s → t ≠ k * s) :
    IsGrahamSum (∑ t ∈ T, t + k * n) := by
  obtain ⟨S, hS2, hSrec, hSsum⟩ := hn
  have hinj : Set.InjOn (fun s => k * s) (S : Set ℕ) := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left hk h
  have hdisj : Disjoint T (S.image fun s => k * s) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht'
    exact hTdisj _ ht s (hS2 s hs) rfl
  refine ⟨T ∪ S.image (fun s => k * s), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hT2 x hx
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      have := hS2 s hs
      nlinarith
  · rw [Finset.sum_union hdisj, Finset.sum_image hinj, hTrec]
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have : ∑ x ∈ S, (1 : ℚ) / ((k * x : ℕ) : ℚ) = 1 / k * ∑ x ∈ S, (1 : ℚ) / x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      rw [one_div_mul_one_div]
    rw [this, hSrec]
    ring
  · rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.mul_sum, hSsum]

/-- `{2} ∪ 2S`: from `n` to `2n + 2`. -/
theorem IsGrahamSum.two_mul_add_two {n : ℕ} (hn : IsGrahamSum n) : IsGrahamSum (2 * n + 2) := by
  have h := hn.scale (k := 2) (by norm_num) {2} (by simp) (by norm_num) (by
    intro t ht s hs; simp only [Finset.mem_singleton] at ht; omega)
  simpa [add_comm] using h

/-- `{3, 4, 6} ∪ 4S`: from `n` to `4n + 13`. -/
theorem IsGrahamSum.four_mul_add_thirteen {n : ℕ} (hn : IsGrahamSum n) :
    IsGrahamSum (4 * n + 13) := by
  have h := hn.scale (k := 4) (by norm_num) {3, 4, 6} (by simp) (by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num) (by
    intro t ht s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega)
  have h13 : ∑ t ∈ ({3, 4, 6} : Finset ℕ), t = 13 := by decide
  rw [h13] at h
  simpa [add_comm] using h

/-- `{4, 5, 6, 10, 30} ∪ 4S`: from `n` to `4n + 55`. -/
theorem IsGrahamSum.four_mul_add_fiftyfive {n : ℕ} (hn : IsGrahamSum n) :
    IsGrahamSum (4 * n + 55) := by
  have h := hn.scale (k := 4) (by norm_num) {4, 5, 6, 10, 30} (by simp) (by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num) (by
    intro t ht s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega)
  have h55 : ∑ t ∈ ({4, 5, 6, 10, 30} : Finset ℕ), t = 55 := by decide
  rw [h55] at h
  simpa [add_comm] using h

/-- The modulus used by the base-case checker: every witness entry divides it. -/
def baseL : ℕ := 55440

/-- A witness list: distinct entries `≥ 2`, each dividing `baseL`, with `∑ baseL / s = baseL`. -/
def checkWitness (l : List ℕ) : Bool :=
  decide l.Nodup && l.all (fun s => decide (2 ≤ s) && baseL % s == 0) &&
    (l.map (fun s => baseL / s)).sum == baseL

theorem sum_map_div (l : List ℕ) (f : ℕ → ℕ) (c : ℚ) :
    (l.map (fun s => (f s : ℚ) / c)).sum = ((l.map f).sum : ℚ) / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_div]

theorem isGrahamSum_of_checkWitness {l : List ℕ} (h : checkWitness l = true) :
    IsGrahamSum l.sum := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨hnd, hall⟩, hsum⟩ := h
  refine ⟨l.toFinset, fun s hs => (hall s (List.mem_toFinset.mp hs)).1, ?_, ?_⟩
  · rw [List.sum_toFinset _ hnd]
    have hL : (baseL : ℚ) ≠ 0 := by norm_num [baseL]
    have key : l.map (fun s : ℕ => (1 : ℚ) / s) =
        l.map (fun s : ℕ => ((baseL / s : ℕ) : ℚ) / baseL) := by
      refine List.map_congr_left fun s hs => ?_
      obtain ⟨h2, hdvd⟩ := hall s hs
      have hdvd' : s ∣ baseL := Nat.dvd_of_mod_eq_zero hdvd
      have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
      rw [Nat.cast_div hdvd' hs0]
      field_simp
    have hsum' : (l.map (HDiv.hDiv baseL)).sum = baseL := hsum
    rw [key, sum_map_div, hsum', div_self hL]
  · rw [List.sum_toFinset _ hnd, List.map_id']

/-- Witness lists for `m = 78, 79, …, 366`, in order (found by a subset-sum search; every entry
divides `55440`). -/
def witnesses : List (List ℕ) := [
  [3, 4, 8, 9, 12, 18, 24], [2, 5, 8, 10, 24, 30], [2, 4, 10, 15, 21, 28],
  [3, 5, 6, 9, 10, 18, 30], [2, 5, 8, 12, 15, 40], [2, 4, 9, 18, 20, 30], [2, 6, 7, 9, 18, 42],
  [2, 4, 10, 15, 18, 36], [2, 8, 9, 10, 15, 18, 24], [4, 5, 6, 9, 10, 15, 18, 20],
  [3, 4, 6, 10, 15, 20, 30], [3, 5, 6, 8, 12, 15, 40], [3, 4, 6, 9, 18, 20, 30],
  [3, 4, 6, 11, 12, 22, 33], [3, 5, 9, 10, 12, 15, 18, 20], [3, 6, 8, 9, 10, 15, 18, 24],
  [4, 5, 6, 8, 9, 18, 20, 24], [2, 6, 10, 12, 15, 20, 30], [4, 5, 6, 7, 12, 14, 20, 28],
  [3, 5, 8, 10, 12, 15, 20, 24], [3, 4, 5, 12, 18, 20, 36], [3, 5, 8, 9, 12, 18, 20, 24],
  [3, 5, 6, 8, 9, 24, 45], [2, 4, 5, 30, 60], [2, 6, 8, 12, 20, 24, 30], [3, 4, 5, 12, 15, 24, 40],
  [3, 4, 6, 9, 16, 18, 48], [2, 5, 11, 12, 20, 22, 33], [4, 6, 8, 9, 10, 12, 15, 18, 24],
  [3, 5, 8, 9, 10, 18, 24, 30], [3, 4, 5, 12, 16, 20, 48], [3, 4, 9, 10, 15, 18, 20, 30],
  [3, 5, 8, 9, 12, 15, 18, 40], [2, 6, 9, 12, 16, 18, 48], [3, 4, 6, 7, 20, 30, 42],
  [4, 5, 8, 9, 10, 15, 18, 20, 24], [3, 4, 8, 10, 15, 20, 24, 30], [3, 4, 6, 9, 15, 18, 60],
  [2, 9, 10, 12, 15, 18, 20, 30], [2, 6, 9, 10, 15, 30, 45], [3, 4, 8, 10, 15, 18, 24, 36],
  [2, 4, 14, 15, 21, 28, 35], [2, 8, 10, 12, 15, 21, 24, 28], [2, 8, 10, 12, 15, 20, 24, 30],
  [2, 4, 12, 18, 20, 30, 36], [3, 6, 9, 10, 12, 15, 18, 20, 30], [2, 5, 8, 15, 18, 36, 40],
  [2, 8, 10, 12, 15, 18, 24, 36], [2, 7, 10, 14, 15, 20, 28, 30],
  [5, 6, 8, 9, 10, 12, 15, 18, 20, 24], [3, 6, 8, 10, 12, 15, 20, 24, 30],
  [3, 4, 6, 12, 18, 20, 30, 36], [3, 6, 8, 9, 12, 18, 20, 24, 30], [3, 4, 8, 10, 12, 18, 36, 40],
  [3, 6, 8, 10, 12, 15, 18, 24, 36], [4, 5, 6, 8, 12, 18, 20, 24, 36],
  [2, 8, 9, 12, 15, 18, 30, 40], [2, 8, 9, 12, 15, 20, 24, 45], [4, 5, 6, 9, 10, 18, 20, 24, 40],
  [2, 6, 10, 15, 18, 20, 30, 36], [4, 5, 6, 9, 12, 16, 18, 20, 48],
  [3, 5, 8, 10, 15, 18, 20, 24, 36], [4, 5, 6, 8, 12, 15, 20, 30, 40],
  [4, 5, 6, 8, 10, 18, 24, 30, 36], [3, 6, 8, 9, 12, 15, 20, 24, 45],
  [2, 8, 9, 10, 15, 24, 30, 45], [4, 6, 8, 9, 10, 15, 18, 20, 24, 30],
  [3, 4, 5, 15, 18, 24, 36, 40], [3, 5, 8, 10, 12, 18, 24, 30, 36],
  [4, 5, 6, 8, 10, 18, 20, 36, 40], [3, 4, 10, 12, 15, 18, 20, 30, 36],
  [3, 8, 9, 10, 12, 15, 18, 20, 24, 30], [3, 6, 8, 9, 10, 15, 24, 30, 45],
  [4, 5, 6, 8, 9, 20, 24, 30, 45], [4, 5, 8, 10, 12, 15, 18, 20, 24, 36],
  [3, 5, 9, 10, 12, 15, 18, 36, 45], [2, 6, 8, 16, 20, 24, 30, 48],
  [3, 4, 8, 12, 18, 20, 24, 30, 36], [3, 5, 8, 9, 12, 20, 24, 30, 45],
  [4, 6, 8, 9, 10, 12, 18, 20, 30, 40], [3, 4, 9, 10, 18, 20, 24, 30, 40],
  [3, 5, 6, 12, 15, 18, 24, 36, 40], [3, 5, 8, 9, 12, 18, 24, 36, 45],
  [4, 5, 8, 9, 12, 15, 18, 20, 30, 40], [3, 5, 6, 10, 18, 20, 24, 36, 40],
  [2, 8, 10, 15, 18, 20, 24, 30, 36], [4, 5, 8, 9, 12, 16, 18, 20, 24, 48],
  [2, 9, 10, 12, 18, 20, 24, 30, 40], [3, 4, 8, 12, 15, 18, 30, 36, 40],
  [3, 4, 8, 12, 15, 20, 24, 36, 45], [2, 9, 10, 15, 16, 18, 20, 30, 48],
  [3, 4, 8, 10, 18, 20, 30, 36, 40], [3, 6, 8, 10, 15, 18, 20, 24, 30, 36],
  [4, 5, 6, 9, 15, 18, 20, 24, 30, 40], [3, 6, 9, 10, 12, 18, 20, 24, 30, 40],
  [2, 8, 10, 15, 16, 20, 24, 30, 48], [4, 5, 8, 9, 10, 15, 18, 24, 36, 45],
  [4, 5, 6, 10, 12, 18, 20, 24, 36, 40], [3, 5, 9, 12, 15, 18, 20, 24, 30, 40],
  [2, 8, 9, 15, 18, 20, 24, 36, 45], [4, 5, 6, 10, 15, 16, 18, 20, 36, 48],
  [3, 6, 7, 12, 14, 15, 24, 28, 30, 40], [3, 6, 8, 10, 15, 16, 20, 24, 30, 48],
  [3, 4, 8, 10, 15, 20, 36, 40, 45], [4, 5, 6, 8, 15, 18, 20, 30, 36, 40],
  [4, 6, 8, 10, 12, 15, 18, 20, 24, 30, 36], [3, 6, 7, 9, 18, 20, 21, 28, 30, 42],
  [4, 5, 6, 9, 12, 18, 20, 30, 36, 45], [2, 6, 10, 18, 20, 24, 30, 36, 40],
  [3, 5, 8, 12, 15, 18, 20, 30, 36, 40], [5, 6, 8, 9, 10, 12, 15, 18, 24, 36, 45],
  [3, 6, 8, 10, 12, 15, 24, 30, 36, 45], [2, 5, 15, 18, 20, 24, 30, 36, 40],
  [3, 5, 9, 10, 15, 18, 20, 30, 36, 45], [2, 9, 14, 15, 18, 20, 21, 28, 30, 35],
  [4, 5, 6, 9, 10, 20, 24, 30, 40, 45], [3, 6, 8, 9, 15, 16, 20, 24, 45, 48],
  [3, 6, 8, 10, 12, 15, 20, 36, 40, 45], [3, 5, 8, 10, 15, 20, 24, 30, 36, 45],
  [3, 4, 10, 12, 18, 20, 24, 30, 36, 40], [3, 5, 8, 9, 18, 20, 24, 30, 36, 45],
  [4, 5, 6, 9, 12, 16, 18, 36, 45, 48], [2, 6, 9, 18, 20, 24, 36, 40, 45],
  [4, 5, 6, 8, 12, 15, 30, 36, 40, 45], [3, 5, 9, 10, 12, 18, 24, 36, 40, 45],
  [4, 5, 6, 8, 12, 18, 24, 30, 36, 60], [4, 5, 9, 10, 12, 15, 18, 20, 30, 36, 45],
  [4, 6, 8, 9, 10, 15, 18, 24, 30, 36, 45], [4, 5, 9, 10, 12, 16, 18, 20, 24, 40, 48],
  [2, 10, 12, 15, 16, 18, 20, 30, 36, 48], [3, 5, 8, 9, 16, 20, 24, 30, 45, 48],
  [4, 5, 8, 10, 12, 15, 20, 24, 30, 36, 45], [4, 5, 6, 12, 15, 18, 20, 24, 30, 36, 40],
  [4, 5, 8, 9, 12, 18, 20, 24, 30, 36, 45], [2, 5, 10, 20, 24, 30, 36, 40, 45],
  [4, 5, 8, 9, 15, 16, 18, 20, 30, 40, 48], [4, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 48],
  [4, 6, 8, 9, 10, 15, 16, 24, 30, 45, 48], [3, 8, 9, 10, 12, 15, 18, 20, 36, 40, 45],
  [2, 9, 10, 16, 18, 20, 24, 30, 40, 48], [4, 6, 8, 9, 10, 12, 18, 30, 36, 40, 45],
  [2, 9, 10, 15, 18, 20, 24, 36, 40, 45], [4, 5, 6, 12, 15, 16, 20, 24, 30, 40, 48],
  [3, 6, 8, 12, 16, 18, 20, 24, 30, 36, 48], [4, 5, 8, 9, 12, 15, 18, 30, 36, 40, 45],
  [4, 5, 8, 10, 12, 15, 16, 24, 36, 45, 48], [3, 6, 9, 10, 16, 18, 20, 24, 30, 40, 48],
  [4, 5, 8, 9, 10, 18, 20, 30, 36, 40, 45], [5, 6, 8, 9, 10, 15, 18, 20, 24, 30, 36, 45],
  [5, 6, 8, 9, 12, 15, 16, 18, 20, 30, 40, 48], [3, 5, 9, 15, 16, 18, 20, 24, 30, 40, 48],
  [2, 9, 10, 15, 16, 18, 30, 36, 45, 48], [2, 9, 12, 15, 16, 18, 20, 30, 48, 60],
  [3, 4, 8, 12, 18, 20, 30, 36, 40, 60], [4, 5, 6, 9, 15, 18, 24, 30, 36, 40, 45],
  [3, 6, 9, 10, 12, 18, 24, 30, 36, 40, 45], [2, 8, 10, 15, 16, 24, 30, 36, 45, 48],
  [4, 6, 8, 10, 15, 16, 18, 20, 24, 30, 36, 48], [2, 11, 14, 15, 18, 20, 22, 30, 33, 35, 36],
  [3, 5, 9, 12, 15, 18, 24, 30, 36, 40, 45], [4, 5, 6, 10, 15, 18, 20, 24, 36, 40, 60],
  [2, 10, 14, 15, 20, 21, 24, 28, 30, 35, 40], [3, 5, 9, 10, 18, 20, 24, 30, 36, 40, 45],
  [2, 9, 14, 18, 20, 21, 24, 28, 30, 35, 40], [3, 5, 9, 12, 16, 18, 20, 30, 36, 45, 48],
  [3, 6, 8, 9, 16, 18, 24, 30, 36, 45, 48], [3, 5, 6, 10, 15, 24, 36, 40, 45, 60],
  [4, 5, 6, 10, 12, 18, 24, 30, 36, 40, 60], [3, 4, 12, 15, 16, 18, 24, 30, 36, 40, 48],
  [3, 5, 8, 12, 16, 20, 24, 30, 36, 45, 48], [4, 6, 8, 10, 12, 16, 18, 20, 30, 36, 40, 48],
  [3, 4, 10, 16, 18, 20, 24, 30, 36, 40, 48], [3, 5, 9, 10, 16, 20, 24, 30, 40, 45, 48],
  [3, 4, 8, 10, 15, 30, 36, 40, 45, 60], [4, 5, 8, 12, 15, 16, 18, 20, 30, 36, 40, 48],
  [4, 5, 9, 10, 12, 18, 20, 24, 30, 36, 40, 45], [3, 8, 9, 12, 15, 16, 18, 20, 24, 36, 45, 48],
  [4, 5, 6, 9, 12, 20, 24, 30, 40, 45, 60], [2, 10, 12, 16, 18, 20, 24, 30, 36, 40, 48],
  [2, 6, 10, 16, 24, 30, 36, 40, 45, 48], [3, 5, 8, 12, 15, 16, 30, 36, 40, 45, 48],
  [4, 6, 8, 10, 12, 15, 18, 20, 30, 36, 40, 60], [4, 6, 8, 10, 12, 15, 16, 20, 36, 40, 45, 48],
  [4, 5, 8, 10, 15, 16, 20, 24, 30, 36, 45, 48], [4, 5, 6, 15, 16, 18, 20, 24, 30, 36, 40, 48],
  [3, 6, 10, 12, 16, 18, 20, 24, 30, 36, 40, 48], [5, 6, 8, 9, 10, 12, 15, 18, 36, 40, 45, 60],
  [3, 5, 9, 10, 15, 18, 24, 36, 40, 45, 60], [4, 5, 6, 8, 12, 20, 30, 36, 40, 45, 60],
  [3, 5, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48], [3, 8, 9, 10, 15, 16, 18, 20, 36, 40, 45, 48],
  [4, 5, 9, 10, 15, 16, 18, 20, 24, 40, 48, 60], [5, 6, 9, 10, 12, 15, 16, 18, 20, 30, 36, 45, 48],
  [4, 6, 8, 9, 12, 16, 18, 20, 30, 40, 48, 60], [3, 5, 8, 10, 15, 20, 30, 36, 40, 45, 60],
  [4, 6, 8, 9, 12, 15, 18, 20, 36, 40, 45, 60], [4, 5, 8, 9, 15, 16, 18, 30, 36, 40, 45, 48],
  [3, 6, 7, 14, 18, 20, 24, 30, 35, 36, 40, 42], [4, 5, 9, 10, 12, 16, 18, 24, 30, 40, 48, 60],
  [5, 6, 8, 9, 12, 16, 18, 20, 24, 30, 36, 45, 48], [2, 9, 10, 16, 18, 24, 30, 36, 40, 45, 48],
  [3, 4, 10, 12, 15, 24, 30, 36, 40, 45, 60], [4, 5, 8, 10, 15, 16, 18, 20, 36, 40, 48, 60],
  [4, 8, 9, 10, 12, 15, 16, 18, 20, 36, 40, 45, 48], [3, 8, 9, 10, 12, 18, 20, 24, 30, 36, 40, 72],
  [5, 6, 9, 10, 12, 15, 16, 18, 20, 24, 40, 48, 60], [4, 5, 6, 10, 16, 20, 24, 30, 36, 40, 45, 48],
  [3, 6, 9, 10, 16, 18, 24, 30, 36, 40, 45, 48], [3, 8, 9, 10, 12, 15, 18, 30, 36, 40, 45, 60],
  [4, 5, 8, 9, 12, 18, 20, 30, 36, 40, 45, 60], [5, 6, 8, 9, 12, 15, 16, 18, 30, 36, 40, 45, 48],
  [3, 5, 9, 15, 16, 18, 24, 30, 36, 40, 45, 48], [4, 8, 9, 10, 12, 15, 16, 18, 20, 30, 40, 48, 60],
  [4, 6, 9, 10, 15, 16, 18, 20, 24, 36, 40, 45, 48],
  [3, 6, 10, 12, 15, 16, 20, 24, 30, 36, 48, 72], [3, 5, 8, 10, 15, 20, 24, 36, 40, 60, 72],
  [5, 6, 8, 10, 12, 15, 16, 18, 20, 36, 40, 48, 60], [4, 5, 6, 10, 15, 20, 24, 30, 36, 40, 45, 60],
  [5, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 45, 48],
  [4, 5, 6, 9, 18, 20, 24, 30, 36, 40, 45, 60], [4, 6, 9, 10, 12, 16, 18, 24, 30, 36, 40, 45, 48],
  [2, 8, 10, 16, 20, 24, 30, 36, 45, 48, 60], [3, 5, 10, 12, 15, 20, 24, 30, 36, 40, 45, 60],
  [3, 6, 9, 10, 16, 18, 20, 30, 36, 45, 48, 60], [4, 5, 9, 12, 15, 16, 18, 24, 30, 36, 40, 45, 48],
  [3, 6, 8, 12, 15, 16, 24, 30, 36, 45, 48, 60], [4, 5, 6, 12, 15, 16, 20, 30, 36, 40, 48, 72],
  [4, 5, 9, 10, 16, 18, 20, 24, 30, 36, 40, 45, 48], [3, 6, 8, 10, 16, 20, 24, 30, 36, 45, 48, 60],
  [4, 5, 6, 9, 16, 20, 24, 30, 40, 45, 48, 60], [4, 5, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60],
  [4, 6, 9, 10, 12, 15, 18, 24, 30, 36, 40, 45, 60], [3, 5, 8, 15, 16, 20, 24, 30, 36, 45, 48, 60],
  [4, 6, 8, 10, 15, 16, 18, 20, 30, 36, 40, 48, 60],
  [5, 6, 8, 9, 10, 15, 16, 20, 30, 40, 45, 48, 60],
  [3, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 48, 72],
  [4, 6, 9, 10, 12, 16, 18, 20, 30, 36, 45, 48, 60], [4, 5, 6, 9, 16, 20, 24, 30, 36, 45, 48, 72],
  [4, 5, 9, 10, 15, 18, 20, 24, 30, 36, 40, 45, 60], [3, 6, 8, 10, 15, 16, 30, 36, 40, 45, 48, 60],
  [4, 5, 9, 12, 15, 16, 18, 20, 30, 36, 45, 48, 60],
  [5, 6, 9, 10, 12, 16, 18, 20, 24, 30, 36, 40, 45, 48],
  [5, 6, 8, 9, 10, 15, 16, 20, 30, 36, 45, 48, 72],
  [4, 6, 9, 10, 12, 16, 18, 20, 30, 36, 40, 48, 72], [3, 6, 9, 10, 16, 18, 20, 24, 36, 48, 60, 72],
  [4, 5, 8, 12, 15, 16, 20, 24, 30, 36, 45, 48, 60],
  [3, 8, 9, 12, 15, 16, 18, 24, 30, 36, 45, 48, 60],
  [4, 6, 8, 9, 15, 16, 18, 20, 36, 40, 45, 48, 60],
  [3, 6, 10, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60],
  [3, 8, 9, 10, 16, 18, 20, 24, 30, 36, 45, 48, 60], [4, 5, 8, 9, 10, 15, 24, 36, 40, 45, 60, 72],
  [2, 6, 15, 16, 20, 24, 30, 36, 48, 60, 72],
  [5, 6, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60],
  [3, 4, 10, 15, 16, 24, 30, 36, 40, 45, 48, 60], [4, 6, 8, 9, 12, 16, 18, 30, 36, 40, 45, 48, 60],
  [2, 9, 15, 16, 18, 20, 24, 36, 40, 45, 48, 60],
  [3, 8, 9, 10, 16, 18, 20, 24, 30, 36, 40, 48, 72],
  [4, 6, 9, 10, 12, 16, 18, 20, 24, 36, 48, 60, 72], [3, 6, 8, 9, 16, 20, 24, 30, 40, 48, 60, 72],
  [4, 5, 8, 10, 15, 16, 20, 30, 36, 40, 45, 48, 60],
  [3, 8, 9, 10, 15, 16, 18, 30, 36, 40, 45, 48, 60],
  [4, 6, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60],
  [4, 8, 9, 10, 12, 16, 18, 20, 24, 30, 36, 45, 48, 60],
  [3, 6, 9, 10, 12, 16, 24, 36, 45, 48, 60, 72], [5, 6, 8, 9, 10, 12, 15, 24, 36, 40, 45, 60, 72],
  [3, 6, 8, 10, 15, 16, 24, 36, 40, 45, 60, 80],
  [5, 6, 9, 10, 12, 15, 16, 18, 24, 36, 40, 45, 48, 60],
  [3, 6, 10, 12, 15, 16, 24, 30, 36, 40, 45, 48, 60],
  [4, 5, 6, 12, 16, 20, 24, 30, 36, 40, 45, 48, 60],
  [3, 6, 9, 12, 16, 18, 24, 30, 36, 40, 45, 48, 60],
  [5, 6, 9, 10, 12, 15, 16, 20, 24, 30, 36, 45, 48, 72],
  [4, 6, 8, 9, 12, 16, 20, 24, 30, 40, 48, 60, 72], [2, 9, 15, 16, 18, 20, 24, 30, 36, 48, 60, 72],
  [4, 8, 9, 10, 12, 15, 16, 18, 30, 36, 40, 45, 48, 60],
  [3, 5, 10, 15, 16, 20, 24, 30, 36, 40, 45, 48, 60],
  [4, 6, 9, 12, 15, 16, 18, 20, 24, 36, 40, 45, 48, 60],
  [3, 5, 9, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60],
  [3, 8, 9, 10, 15, 16, 20, 24, 30, 40, 48, 60, 72], [3, 4, 9, 16, 18, 20, 30, 36, 40, 48, 60, 72],
  [3, 6, 9, 15, 16, 18, 20, 24, 30, 36, 48, 60, 72],
  [4, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 60, 72],
  [4, 8, 9, 10, 12, 15, 16, 20, 24, 36, 40, 45, 48, 72],
  [4, 5, 8, 9, 16, 18, 20, 24, 36, 40, 48, 60, 72],
  [4, 6, 9, 10, 15, 16, 18, 24, 30, 36, 40, 45, 48, 60],
  [3, 4, 9, 15, 16, 24, 30, 36, 45, 48, 60, 72], [2, 9, 12, 16, 18, 20, 30, 36, 40, 48, 60, 72],
  [3, 8, 9, 10, 12, 15, 24, 30, 36, 40, 45, 60, 72],
  [4, 5, 10, 12, 15, 16, 20, 24, 30, 36, 40, 45, 48, 60],
  [3, 9, 10, 12, 15, 16, 18, 24, 30, 36, 40, 45, 48, 60]]

theorem witnesses_check :
    (witnesses.all checkWitness && witnesses.map List.sum == List.range' 78 289) = true := by
  decide +kernel

/-- The base cases `78 ≤ m ≤ 366`. -/
theorem isGrahamSum_of_mem_range {m : ℕ} (h1 : 78 ≤ m) (h2 : m ≤ 366) : IsGrahamSum m := by
  have hc := witnesses_check
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨hall, hmap⟩ := hc
  have hm : m ∈ witnesses.map List.sum := by
    rw [hmap, List.mem_range'_1]
    omega
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
  exact isGrahamSum_of_checkWitness (hall l hl)

/-- Graham: every `m ≥ 78` is a Graham sum. -/
theorem isGrahamSum_of_le : ∀ m, 78 ≤ m → IsGrahamSum m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h366 : m ≤ 366
    · exact isGrahamSum_of_mem_range hm h366
    · rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · have h := (ih (r - 1) (by omega) (by omega)).two_mul_add_two
        convert h using 1
        omega
      · rcases Nat.even_or_odd r with ⟨q, hq⟩ | ⟨q, hq⟩
        · have h := (ih (q - 3) (by omega) (by omega)).four_mul_add_thirteen
          convert h using 1
          omega
        · have h := (ih (q - 13) (by omega) (by omega)).four_mul_add_fiftyfive
          convert h using 1
          omega

theorem Icc_one_last_eq_erase {k : ℕ} (hk : 1 ≤ k) :
    Finset.Icc (1 : Fin (k + 1)) (Fin.last k) = Finset.univ.erase 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  ext i
  simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_univ, and_true,
    Fin.le_iff_val_le_val, ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_zero, Fin.val_last]
  have := i.isLt
  omega

/-- Erdős #283, Graham's theorem: `Condition X`. -/
theorem graham : type_of% @_root_.Erdos283.erdos_283.variants.graham := by
  unfold Erdos283.Condition
  intro _ _ _
  rw [Filter.eventually_atTop]
  refine ⟨78, fun m hm => ?_⟩
  obtain ⟨S, hS2, hSrec, hSsum⟩ := isGrahamSum_of_le m.toNat (by omega)
  set U : Finset ℤ := insert 0 (S.image (fun s : ℕ => (s : ℤ))) with hU
  have h0 : (0 : ℤ) ∉ S.image (fun s : ℕ => (s : ℤ)) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro s hs h
    have := hS2 s hs
    omega
  have hinj : Set.InjOn (fun s : ℕ => (s : ℤ)) S := fun a _ b _ h => by simpa using h
  have hcard : U.card = S.card + 1 := by
    rw [hU, Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn hinj]
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hSrec
  have hk : 1 ≤ S.card := Finset.card_pos.mpr hSne
  set n := U.orderEmbOfFin hcard with hn
  have hmem : ∀ i, n i ∈ U := fun i => Finset.orderEmbOfFin_mem U hcard i
  have hnonneg : ∀ x ∈ U, 0 ≤ x := by
    intro x hx
    rw [hU, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨s, _, rfl⟩
    · exact le_rfl
    · exact Int.natCast_nonneg s
  have hn0 : n 0 = 0 := by
    obtain ⟨j, hj⟩ : (0 : ℤ) ∈ Set.range n := by
      rw [hn, Finset.range_orderEmbOfFin, hU]
      simp
    exact le_antisymm (hj ▸ n.monotone (Fin.zero_le j)) (hnonneg _ (hmem 0))
  have key : ∀ g : ℤ → ℚ, ∑ i ∈ Finset.Icc 1 (Fin.last S.card), g (n i) = ∑ s ∈ S, g s := by
    intro g
    rw [Icc_one_last_eq_erase hk, ← Finset.sum_image (f := g) (n.injective.injOn),
      Finset.image_erase n.injective, Finset.image_orderEmbOfFin_univ, hn0, hU,
      Finset.erase_insert h0, Finset.sum_image hinj]
  refine ⟨S.card, hk, fun i => n i, hn0.symm, n.strictMono, ?_, ?_⟩
  · have := key (fun x => (1 : ℚ) / x)
    rw [this]
    push_cast
    exact hSrec.symm
  · have := key (fun x => (x : ℚ))
    simp only [eval_X]
    rw [this]
    have hm' : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
    rw [← hm', ← hSsum]
    push_cast
    rfl

end ErdosSwarm.Erdos283
