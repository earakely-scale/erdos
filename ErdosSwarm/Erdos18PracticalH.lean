import Mathlib
import FormalConjectures.ErdosProblems.«18»

/-!
# Erdős #18: `h(7200) = 6`

FC's `Erdos18.practicalH n` is the largest, over `1 ≤ m ≤ n`, of the least number of divisors
of `n` whose distinct sum is `m`. This file proves FC's test statement `practicalH_7200`
(`practicalH 7200 = 6`).

Proof. `practicalH_eq_of_check` reduces `practicalH n = h` to three finite checks over the list
`ds` of divisors of `n` in decreasing order.
* Upper bound. Greedy (`greedy`: take each divisor that still fits, largest first) writes every
  `1 ≤ m ≤ n` as a sum of at most `h` distinct divisors. Its output is a sublist of `ds`
  (`greedy_sublist`), so the parts are distinct divisors.
* Lower bound. `reach ds k t` is a depth-first search: can `t` be written as a sum of at most `k`
  distinct entries of `ds`? It is pruned by `t ≤ k · (largest remaining entry)`.
  `reach_of_finset` shows it is complete for decreasing lists, so `reach ds (h - 1) hard = false`
  means `hard` needs at least `h` divisors.
For `7200` the hard value is `6667 = 3600 + 2400 + 600 + 60 + 6 + 1`; the search visits about
1200 nodes there.
`decide +kernel` runs all three checks.

Everything here is checked by Lean, on the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

open Erdos18

namespace ErdosSwarm.Erdos18

/-- Greedy representation: walk the list of candidate parts and take each one that still fits. -/
def greedy : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, r => if d ≤ r then d :: greedy ds (r - d) else greedy ds r

theorem greedy_sublist : ∀ (ds : List ℕ) (r : ℕ), (greedy ds r).Sublist ds
  | [], _ => by simp [greedy]
  | d :: ds, r => by
    unfold greedy
    split_ifs
    · exact (greedy_sublist ds (r - d)).cons_cons d
    · exact (greedy_sublist ds r).cons d

/-- `checkGreedy ds h m c` checks that greedy writes each of `m, m + 1, …, m + c - 1` with at
most `h` parts. -/
def checkGreedy (ds : List ℕ) (h : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | m, c + 1 => ((greedy ds m).sum == m && (greedy ds m).length ≤ h) && checkGreedy ds h (m + 1) c

theorem checkGreedy_spec (ds : List ℕ) (h : ℕ) : ∀ (m c : ℕ), checkGreedy ds h m c = true →
    ∀ x, m ≤ x → x < m + c → (greedy ds x).sum = x ∧ (greedy ds x).length ≤ h
  | _, 0, _, _, h1, h2 => by omega
  | m, c + 1, hc, x, h1, h2 => by
    simp only [checkGreedy, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact hc.1
    · exact checkGreedy_spec ds h (m + 1) c hc.2 x hlt (by omega)

/-- Bounded subset-sum search over a list in decreasing order: can `t` be written as a sum of at
most `k` distinct entries? A branch is cut once `t` exceeds `k` times the largest remaining entry. -/
def reach : List ℕ → ℕ → ℕ → Bool
  | [], _, t => t == 0
  | d :: ds, k, t =>
    t == 0 || (0 < k && t ≤ k * d && ((d ≤ t && reach ds (k - 1) (t - d)) || reach ds k t))

/-- `reach` is complete on decreasing lists: a set `B` of at most `k` entries of `ds` with sum
`t` makes `reach ds k t` true. -/
theorem reach_of_finset : ∀ (ds : List ℕ), ds.Pairwise (· ≥ ·) → ∀ (k t : ℕ) (B : Finset ℕ),
    (∀ x ∈ B, x ∈ ds) → B.card ≤ k → ∑ x ∈ B, x = t → reach ds k t = true
  | [], _, k, t, B, hB, _, hsum => by
    have hB0 : B = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa using hB x hx
    subst hB0
    simp [reach, ← hsum]
  | d :: ds, hpw, k, t, B, hB, hcard, hsum => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨hd, hpw⟩ := hpw
    rcases Nat.eq_zero_or_pos t with ht | ht
    · simp [reach, ht]
    have hne : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hsum
      omega
    have hk : 0 < k := lt_of_lt_of_le (Finset.card_pos.2 hne) hcard
    have hle : ∀ x ∈ B, x ≤ d := fun x hx => by
      rcases List.mem_cons.1 (hB x hx) with h | h
      · exact h.le
      · exact hd x h
    have htk : t ≤ k * d := by
      rw [← hsum]
      calc ∑ x ∈ B, x ≤ B.card • d := Finset.sum_le_card_nsmul _ _ _ hle
        _ = B.card * d := smul_eq_mul _ _
        _ ≤ k * d := Nat.mul_le_mul_right _ hcard
    have hmain : (d ≤ t && reach ds (k - 1) (t - d)) || reach ds k t := by
      by_cases hdB : d ∈ B
      · have hsplit := Finset.add_sum_erase B (fun x => x) hdB
        have hdt : d ≤ t := by rw [← hsum, ← hsplit]; exact Nat.le_add_right _ _
        have hrec : reach ds (k - 1) (t - d) = true := by
          refine reach_of_finset ds hpw (k - 1) (t - d) (B.erase d) ?_ ?_ ?_
          · intro x hx
            rcases List.mem_cons.1 (hB x (Finset.mem_of_mem_erase hx)) with h | h
            · exact absurd h (Finset.ne_of_mem_erase hx)
            · exact h
          · rw [Finset.card_erase_of_mem hdB]
            omega
          · omega
        simp [hdt, hrec]
      · have hrec : reach ds k t = true := by
          refine reach_of_finset ds hpw k t B ?_ hcard hsum
          intro x hx
          rcases List.mem_cons.1 (hB x hx) with h | h
          · exact absurd (h ▸ hx) hdB
          · exact h
        simp [hrec]
    simp only [reach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmain ⊢
    exact Or.inr ⟨⟨hk, htk⟩, hmain⟩

/-- The inner minimum of `practicalH` is at most the size of any representation. -/
theorem minParts_le {n m : ℕ} (B : Finset ℕ) (hB : B ⊆ n.divisors) (hsum : ∑ x ∈ B, x = m) :
    sInf {k | ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card = k ∧ m ∈ subsetSums (D : Set ℕ)} ≤
      B.card :=
  Nat.sInf_le ⟨B, hB, rfl, B, subset_rfl, hsum.symm⟩

/-- The inner minimum of `practicalH` is at least any lower bound on the sizes of
representations. -/
theorem le_minParts {n m h : ℕ} (B₀ : Finset ℕ) (hB₀ : B₀ ⊆ n.divisors)
    (hsum₀ : ∑ x ∈ B₀, x = m)
    (hlow : ∀ B : Finset ℕ, B ⊆ n.divisors → ∑ x ∈ B, x = m → h ≤ B.card) :
    h ≤ sInf {k | ∃ D : Finset ℕ, D ⊆ n.divisors ∧ D.card = k ∧ m ∈ subsetSums (D : Set ℕ)} := by
  refine le_csInf ⟨B₀.card, B₀, hB₀, rfl, B₀, subset_rfl, hsum₀.symm⟩ ?_
  rintro j ⟨D, hD, rfl, B, hBD, hBsum⟩
  have hBD' : B ⊆ D := Finset.coe_subset.1 hBD
  exact (hlow B (hBD'.trans hD) hBsum.symm).trans (Finset.card_le_card hBD')

/-- The greedy output, as a set of divisors with the right sum and size. -/
theorem greedy_finset {n m : ℕ} {ds : List ℕ} (hds : n.divisors = ds.toFinset)
    (hnd : ds.Nodup) (hsum : (greedy ds m).sum = m) :
    (greedy ds m).toFinset ⊆ n.divisors ∧ ∑ x ∈ (greedy ds m).toFinset, x = m ∧
      (greedy ds m).toFinset.card = (greedy ds m).length := by
  have hsub := greedy_sublist ds m
  have hnd' : (greedy ds m).Nodup := hsub.nodup hnd
  refine ⟨?_, ?_, List.toFinset_card_of_nodup hnd'⟩
  · intro x hx
    rw [hds, List.mem_toFinset]
    exact hsub.subset (List.mem_toFinset.1 hx)
  · rw [List.sum_toFinset _ hnd', List.map_id']
    exact hsum

/-- `practicalH n = h` from three finite checks on the decreasing divisor list `ds`: greedy uses
at most `h` parts for every `1 ≤ m ≤ n`, and `hard` has no representation with `h - 1` parts. -/
theorem practicalH_eq_of_check (n h hard : ℕ) (ds : List ℕ) (hh : 0 < h)
    (hds : n.divisors = ds.toFinset) (hpw : ds.Pairwise (· > ·))
    (hgreedy : checkGreedy ds h 1 n = true)
    (hhard : hard ∈ Finset.Icc 1 n) (hreach : reach ds (h - 1) hard = false) :
    practicalH n = h := by
  have hnd : ds.Nodup := hpw.imp fun hab => Nat.ne_of_gt hab
  have hpw' : ds.Pairwise (· ≥ ·) := hpw.imp fun hab => le_of_lt hab
  have hg : ∀ m ∈ Finset.Icc 1 n, (greedy ds m).sum = m ∧ (greedy ds m).length ≤ h := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact checkGreedy_spec ds h 1 n hgreedy m hm.1 (by omega)
  apply le_antisymm
  · refine Finset.sup_le fun m hm => ?_
    obtain ⟨hsum, hlen⟩ := hg m hm
    obtain ⟨hsub, hs, hc⟩ := greedy_finset hds hnd hsum
    exact (minParts_le _ hsub hs).trans (hc ▸ hlen)
  · refine le_trans ?_ (Finset.le_sup (f := fun m => sInf {k | ∃ D : Finset ℕ,
      D ⊆ n.divisors ∧ D.card = k ∧ m ∈ subsetSums (D : Set ℕ)}) hhard)
    obtain ⟨hsub, hs, -⟩ := greedy_finset hds hnd (hg hard hhard).1
    refine le_minParts _ hsub hs fun B hB hBsum => ?_
    by_contra hlt
    have hmem : ∀ x ∈ B, x ∈ ds := fun x hx => by
      have := hB hx
      rw [hds, List.mem_toFinset] at this
      exact this
    have := reach_of_finset ds hpw' (h - 1) hard B hmem (by omega) hBsum
    rw [hreach] at this
    exact Bool.false_ne_true this

/-- The divisors of `7200` in decreasing order. -/
def divs7200 : List ℕ :=
  [7200, 3600, 2400, 1800, 1440, 1200, 900, 800, 720, 600, 480, 450, 400, 360, 300, 288, 240,
    225, 200, 180, 160, 150, 144, 120, 100, 96, 90, 80, 75, 72, 60, 50, 48, 45, 40, 36, 32, 30,
    25, 24, 20, 18, 16, 15, 12, 10, 9, 8, 6, 5, 4, 3, 2, 1]

/-- FC `Erdos18.practicalH_7200`: `h(7200) = 6`. -/
theorem practicalH_7200 : type_of% @_root_.Erdos18.practicalH_7200 :=
  practicalH_eq_of_check 7200 6 6667 divs7200 (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (by decide +kernel)

end ErdosSwarm.Erdos18
