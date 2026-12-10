import ErdosSwarm.Erdos28

/-!
# Finite representation windows for Erdős Problem 28

`Feasible H B N` says that some `S ⊆ {0, …, N}` has between `1` and `B` ordered
representations `sumRep S n` for every `n` with `H ≤ n ≤ N`. The ordered count includes the
zero summand, and a diagonal pair `n = a + a` counts once.

The decision procedure `search` decides membership of `0, 1, …, N` in `S` one element at a
time. Once `k` has been decided, the count at `k` is final, because both summands of `k` are
at most `k`. A branch is dropped as soon as that count leaves the window. `search_iff` proves the
search correct for all `H`, `B` and `N`. The kernel then certifies the first infeasible `N` for
caps `2`, `3`, `4` from `H = 0`, and for cap `3` from `H = 2`: these are `6`, `13`, `56` and `15`.
At cap `1`, the feasible windows are exactly the empty windows and the single even targets.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Some subset of `{0, …, N}` has between `1` and `B` ordered representations at each
`n ∈ [H, N]`. -/
def Feasible (H B N : ℕ) : Prop :=
  ∃ S ⊆ range (N + 1), ∀ n, H ≤ n → n ≤ N →
    1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ B

/-- The ordered representation count of `n` by a finite set, computed over the set. -/
def cnt (S : Finset ℕ) (n : ℕ) : ℕ :=
  (S.filter fun a ↦ a ≤ n ∧ n - a ∈ S).card

theorem cnt_eq_sumRep (S : Finset ℕ) (n : ℕ) : cnt S n = sumRep (S : Set ℕ) n := by
  classical
  rw [sumRep_def, cnt]
  symm
  refine Finset.card_nbij' Prod.fst (fun a ↦ (a, n - a)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_antidiagonal, mem_coe, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨hsum, h1, h2⟩ := hp
    refine ⟨h1, by omega, ?_⟩
    rwa [show n - p.1 = p.2 by omega]
  · intro a ha
    simp only [coe_filter, mem_antidiagonal, mem_coe, Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨h1, hle, h2⟩ := ha
    exact ⟨by omega, h1, h2⟩
  · intro p hp
    simp only [coe_filter, mem_antidiagonal, Set.mem_ofPred_eq] at hp
    ext
    · rfl
    · simp only
      omega
  · intro a _
    rfl

/-- Elements above `n` do not change the count at `n`. -/
theorem sumRep_union_of_lt (S T : Finset ℕ) {n : ℕ} (hT : ∀ t ∈ T, n < t) :
    sumRep ((S ∪ T : Finset ℕ) : Set ℕ) n = sumRep (S : Set ℕ) n := by
  classical
  simp only [sumRep_def, coe_union, Set.mem_union, mem_coe]
  congr 1
  refine Finset.filter_congr fun p hp ↦ ?_
  rw [mem_antidiagonal] at hp
  have h1 : p.1 ∉ T := fun h ↦ by have := hT _ h; omega
  have h2 : p.2 ∉ T := fun h ↦ by have := hT _ h; omega
  simp [h1, h2]

/-- The window test at `k`; it is vacuous below `H`. -/
def ok (H B k : ℕ) (S : Finset ℕ) : Bool :=
  !decide (H ≤ k) || (decide (1 ≤ cnt S k) && decide (cnt S k ≤ B))

theorem ok_iff (H B k : ℕ) (S : Finset ℕ) :
    ok H B k S = true ↔ (H ≤ k → 1 ≤ sumRep (S : Set ℕ) k ∧ sumRep (S : Set ℕ) k ≤ B) := by
  rw [ok, ← cnt_eq_sumRep]
  by_cases h : H ≤ k <;> simp [h]

/-- Decide `k, k + 1, …, k + m - 1` in turn, starting from the decided part `S`. -/
def go (H B : ℕ) : ℕ → ℕ → Finset ℕ → Bool
  | 0, _, _ => true
  | m + 1, k, S =>
      (ok H B k (insert k S) && go H B m (k + 1) (insert k S)) ||
        (ok H B k S && go H B m (k + 1) S)

/-- The search for a feasible subset of `{0, …, N}`. -/
def search (H B N : ℕ) : Bool := go H B (N + 1) 0 ∅

theorem go_iff (H B : ℕ) (m : ℕ) :
    ∀ (k : ℕ) (S : Finset ℕ), (∀ s ∈ S, s < k) →
      (go H B m k S = true ↔ ∃ T ⊆ Ico k (k + m), ∀ n, H ≤ n → k ≤ n → n < k + m →
        1 ≤ sumRep ((S ∪ T : Finset ℕ) : Set ℕ) n ∧ sumRep ((S ∪ T : Finset ℕ) : Set ℕ) n ≤ B) := by
  induction m with
  | zero =>
    intro k S _
    simp only [go, true_iff]
    exact ⟨∅, empty_subset _, fun n _ h1 h2 ↦ by omega⟩
  | succ m ih =>
    intro k S hS
    have hS' : ∀ s ∈ insert k S, s < k + 1 := by
      intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · omega
      · have := hS s hs; omega
    have hSk : ∀ s ∈ S, s < k + 1 := fun s hs ↦ by have := hS s hs; omega
    -- Moving one decided element between the two parts.
    have key : ∀ (U : Finset ℕ), (∀ s ∈ U, s < k + 1) → ∀ T ⊆ Ico (k + 1) (k + 1 + m),
        (ok H B k U = true ∧ ∀ n, H ≤ n → k + 1 ≤ n → n < k + 1 + m →
          1 ≤ sumRep ((U ∪ T : Finset ℕ) : Set ℕ) n ∧
            sumRep ((U ∪ T : Finset ℕ) : Set ℕ) n ≤ B) ↔
        ∀ n, H ≤ n → k ≤ n → n < k + (m + 1) →
          1 ≤ sumRep ((U ∪ T : Finset ℕ) : Set ℕ) n ∧
            sumRep ((U ∪ T : Finset ℕ) : Set ℕ) n ≤ B := by
      intro U _ T hT
      have hTk : ∀ t ∈ T, k < t := fun t ht ↦ by
        have := mem_Ico.mp (hT ht); omega
      rw [ok_iff, ← sumRep_union_of_lt U T hTk]
      constructor
      · rintro ⟨h0, h1⟩ n hH hk hn
        rcases Nat.eq_or_lt_of_le hk with rfl | hk
        · exact h0 hH
        · exact h1 n hH hk (by omega)
      · intro h
        exact ⟨fun hH ↦ h k hH le_rfl (by omega),
          fun n hH hk hn ↦ h n hH (by omega) (by omega)⟩
    simp only [go, Bool.or_eq_true, Bool.and_eq_true, ih (k + 1) _ hS', ih (k + 1) _ hSk]
    constructor
    · rintro (⟨hok, T, hT, hw⟩ | ⟨hok, T, hT, hw⟩)
      · refine ⟨insert k T, ?_, ?_⟩
        · intro t ht
          rcases mem_insert.mp ht with rfl | ht
          · exact mem_Ico.mpr ⟨le_rfl, by omega⟩
          · have := mem_Ico.mp (hT ht); exact mem_Ico.mpr ⟨by omega, by omega⟩
        · have he : S ∪ insert k T = insert k S ∪ T := by
            rw [union_insert, insert_union]
          rw [he]
          exact (key _ hS' T hT).mp ⟨hok, hw⟩
      · refine ⟨T, ?_, (key _ hSk T hT).mp ⟨hok, hw⟩⟩
        intro t ht
        have := mem_Ico.mp (hT ht); exact mem_Ico.mpr ⟨by omega, by omega⟩
    · rintro ⟨T, hT, hw⟩
      by_cases hkT : k ∈ T
      · left
        have hT' : T.erase k ⊆ Ico (k + 1) (k + 1 + m) := by
          intro t ht
          obtain ⟨hne, ht⟩ := mem_erase.mp ht
          have := mem_Ico.mp (hT ht)
          exact mem_Ico.mpr ⟨by omega, by omega⟩
        have he : S ∪ T = insert k S ∪ T.erase k := by
          rw [insert_union, ← union_insert, insert_erase hkT]
        rw [he] at hw
        obtain ⟨hok, hw'⟩ := (key _ hS' _ hT').mpr hw
        exact ⟨hok, T.erase k, hT', hw'⟩
      · right
        have hT' : T ⊆ Ico (k + 1) (k + 1 + m) := by
          intro t ht
          have := mem_Ico.mp (hT ht)
          have : t ≠ k := fun h ↦ hkT (h ▸ ht)
          exact mem_Ico.mpr ⟨by omega, by omega⟩
        obtain ⟨hok, hw'⟩ := (key _ hSk _ hT').mpr hw
        exact ⟨hok, T, hT', hw'⟩

/-- The search is correct for all `H`, `B` and `N`, including `H > N`. -/
theorem search_iff (H B N : ℕ) : search H B N = true ↔ Feasible H B N := by
  rw [search, go_iff H B (N + 1) 0 ∅ (by simp), Feasible]
  simp only [empty_union, zero_add, ← range_eq_Ico, zero_le, true_imp_iff, Nat.lt_succ_iff]

/-- Every window that starts above its end is feasible, witnessed by the empty set. -/
theorem feasible_of_lt {H N : ℕ} (h : N < H) (B : ℕ) : Feasible H B N :=
  ⟨∅, empty_subset _, fun n hH hN ↦ by omega⟩

/-- A nonempty window with exactly one ordered representation at each target consists of
a single even target. -/
theorem feasible_one_iff (H N : ℕ) : Feasible H 1 N ↔ N < H ∨ (N = H ∧ Even H) := by
  constructor
  · rintro ⟨S, _, hS⟩
    have even_target (n : ℕ) (hH : H ≤ n) (hN : n ≤ N) : Even n := by
      obtain ⟨hlo, hhi⟩ := hS n hH hN
      refine ((Erdos28.sumRep_odd_iff (S : Set ℕ) n).mp ?_).1
      rw [le_antisymm hhi hlo]
      exact odd_one
    rcases lt_trichotomy N H with h | rfl | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, even_target _ le_rfl le_rfl⟩
    · have hnext := even_target (H + 1) (Nat.le_succ H) h
      exact (Nat.even_add_one.mp hnext (even_target H le_rfl h.le)).elim
  · rintro (h | ⟨rfl, k, rfl⟩)
    · exact feasible_of_lt h 1
    · refine ⟨{k}, singleton_subset_iff.mpr (mem_range.mpr (by omega)), ?_⟩
      intro n hlo hhi
      obtain rfl := le_antisymm hhi hlo
      rw [← cnt_eq_sumRep]
      simp [cnt, filter_singleton]

/-- Feasibility is inherited by shorter windows. -/
theorem Feasible.mono {H B N : ℕ} (h : Feasible H B (N + 1)) : Feasible H B N := by
  obtain ⟨S, -, hS⟩ := h
  refine ⟨S.filter (· ≤ N), fun x hx ↦ ?_, fun n hH hn ↦ ?_⟩
  · exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
  · have he : S = S.filter (· ≤ N) ∪ S.filter (fun x ↦ ¬ x ≤ N) :=
      (filter_union_filter_not_eq _ _).symm
    have hlt : ∀ t ∈ S.filter (fun x ↦ ¬ x ≤ N), n < t := fun t ht ↦ by
      have := (mem_filter.mp ht).2; omega
    have := hS n hH (by omega)
    rwa [he, sumRep_union_of_lt _ _ hlt] at this

theorem Feasible.of_le {H B N M : ℕ} (h : Feasible H B N) (hM : M ≤ N) : Feasible H B M := by
  induction N with
  | zero => rwa [Nat.le_zero.mp hM]
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hM with rfl | hlt
    · exact h
    · exact ih h.mono (by omega)

/-- If the window ending at `c - 1` is feasible and the one ending at `c` is not, then `c` is the
first infeasible end. -/
theorem feasible_iff_lt_of_cutoff {H B c : ℕ} (hp : Feasible H B (c - 1)) (hc : ¬ Feasible H B c)
    (hpos : 0 < c) (N : ℕ) : Feasible H B N ↔ N < c := by
  constructor
  · intro h
    by_contra hN
    exact hc (h.of_le (by omega))
  · intro hN
    exact hp.of_le (by omega)

/-- The window `[0, 5]` with cap `2` is feasible: `{0, 1, 3, 5}` works (ordered counts
`1, 2, 1, 2, 2, 2`), and it is the only witness. -/
theorem feasible_zero_two_five : Feasible 0 2 5 := (search_iff 0 2 5).mp (by decide +kernel)

/-- No subset of `{0, …, 6}` has one or two ordered representations at each `n ≤ 6`. -/
theorem not_feasible_zero_two_six : ¬ Feasible 0 2 6 := by
  rw [← search_iff]; decide +kernel

/-- The window `[0, 12]` with cap `3` is feasible: `{0, 1, 2, 5, 8, 11}` works, and it is the
only witness. -/
theorem feasible_zero_three_twelve : Feasible 0 3 12 := (search_iff 0 3 12).mp (by decide +kernel)

/-- No subset of `{0, …, 13}` has between one and three ordered representations at each
`n ≤ 13`. -/
theorem not_feasible_zero_three_thirteen : ¬ Feasible 0 3 13 := by
  rw [← search_iff]; decide +kernel

/-- The window `[2, 14]` with cap `3` is feasible: `{1, 2, 3, 6, 9, 12}` works, as does the same
set with `14` added; there are no other witnesses. -/
theorem feasible_two_three_fourteen : Feasible 2 3 14 := (search_iff 2 3 14).mp (by decide +kernel)

/-- No subset of `{0, …, 15}` has between one and three ordered representations at each
`n ∈ [2, 15]`. -/
theorem not_feasible_two_three_fifteen : ¬ Feasible 2 3 15 := by
  rw [← search_iff]; decide +kernel

/-- An explicit witness for the window `[0, 55]` with cap `4`. -/
def witness55 : Finset ℕ := {0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40, 45, 53}

theorem witness55_cnt : ∀ n < 56, 1 ≤ cnt witness55 n ∧ cnt witness55 n ≤ 4 := by
  decide +kernel

theorem feasible_zero_four_fiftyfive : Feasible 0 4 55 := by
  refine ⟨witness55, by decide +kernel, fun n _ hn ↦ ?_⟩
  rw [← cnt_eq_sumRep]
  exact witness55_cnt n (by omega)

/-- No subset of `{0, …, 56}` has between one and four ordered representations at each
`n ≤ 56`. -/
theorem not_feasible_zero_four_fiftysix : ¬ Feasible 0 4 56 := by
  rw [← search_iff]; decide +kernel

/-- `6` is the first infeasible end for cap `2` from `H = 0`. -/
theorem feasible_zero_two_iff (N : ℕ) : Feasible 0 2 N ↔ N < 6 :=
  feasible_iff_lt_of_cutoff feasible_zero_two_five not_feasible_zero_two_six (by norm_num) N

/-- `13` is the first infeasible end for cap `3` from `H = 0`. -/
theorem feasible_zero_three_iff (N : ℕ) : Feasible 0 3 N ↔ N < 13 :=
  feasible_iff_lt_of_cutoff feasible_zero_three_twelve not_feasible_zero_three_thirteen
    (by norm_num) N

/-- `15` is the first infeasible end for cap `3` from `H = 2`. -/
theorem feasible_two_three_iff (N : ℕ) : Feasible 2 3 N ↔ N < 15 :=
  feasible_iff_lt_of_cutoff feasible_two_three_fourteen not_feasible_two_three_fifteen
    (by norm_num) N

/-- `56` is the first infeasible end for cap `4` from `H = 0`. -/
theorem feasible_zero_four_iff (N : ℕ) : Feasible 0 4 N ↔ N < 56 :=
  feasible_iff_lt_of_cutoff feasible_zero_four_fiftyfive not_feasible_zero_four_fiftysix
    (by norm_num) N

end ErdosSwarm.Erdos28Windows
