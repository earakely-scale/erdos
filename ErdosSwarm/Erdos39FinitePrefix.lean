import FormalConjectures.ErdosProblems.«39»
import ErdosSwarm.Erdos39Compactness

/-!
# A finite-prefix criterion for Erdős Problem 39

The Formal Conjectures statement `Erdos39.erdos_39` asks for an infinite Sidon set `A` with
`N ^ (1/2 - ε) = O(|A ∩ [1, N]|)` for every `ε > 0`. It holds if and only if there are
strictly increasing thresholds `T` such that every cutoff `M` has a Sidon set
`S ⊆ [1, M]` with `n ^ (1/2 - 1/(k+1)) ≤ |S ∩ [1, n]|` whenever `k ≥ 1` and `T k ≤ n ≤ M`.
Each finite set only has to satisfy the constraints up to its own cutoff.

* Forward: for each `k`, compare with the bound for the smaller loss `1/(k+2)`. The extra
  factor `n ^ (1/(k+1) - 1/(k+2))` eventually exceeds the big-O constant. Sum the thresholds
  to make them strictly increasing, and take `S` to be the positive prefix of `A` up to `M`.
* Converse: a compactness argument for Sidon sets with prefix constraints yields one Sidon
  set meeting every threshold. The case `k = 2` (exponent `1/6`) makes it infinite. For
  `ε > 0`, choose `k ≥ 1` with `1/(k+1) ≤ ε`; the bound then holds with constant one.
-/

namespace ErdosSwarm.Erdos39

open Filter Asymptotics

/-- Compactness (`exists_isSidon_prefix_iff`) for constraints that depend only on the
prefix count. -/
theorem exists_isSidon_ncard_of_finite (Q : ℕ → ℕ → Prop)
    (hfin : ∀ M : ℕ, ∃ S ⊆ Finset.Icc 1 M, IsSidon (S : Set ℕ) ∧
      ∀ n ≤ M, Q n (S ∩ Finset.Icc 1 n).card) :
    ∃ A : Set ℕ, IsSidon A ∧ ∀ n, Q n (Set.Icc 1 n ∩ A).ncard := by
  obtain ⟨A, hA, hP⟩ := (exists_isSidon_prefix_iff fun n S => Q n S.card).mpr hfin
  exact ⟨A, hA, fun n => card_positivePrefix A n ▸ hP n⟩

/-- Below the first threshold the finite condition is vacuous, for every finite set. -/
theorem finitePrefix_below_first_threshold {T : ℕ → ℕ} (hT : StrictMono T) {M : ℕ}
    (hM : M < T 1) (S : Finset ℕ) :
    ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, T k ≤ n → n ≤ M →
      (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 1)) ≤ ((S ∩ Finset.Icc 1 n).card : ℝ) := by
  intro k hk n hTn hnM
  have := hT.monotone hk
  omega

/-- The positive prefix of `A` up to `M`, cut at `n ≤ M`, is the positive prefix up to `n`. -/
private theorem card_filter_inter_Icc (A : Set ℕ) [DecidablePred (· ∈ A)] {n M : ℕ}
    (hnM : n ≤ M) :
    (((Finset.Icc 1 M).filter (· ∈ A)) ∩ Finset.Icc 1 n).card = (Set.Icc 1 n ∩ A).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_inter, Finset.coe_filter, Finset.coe_Icc, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hA⟩, h1, h2⟩
    exact ⟨⟨h1, h2⟩, hA⟩
  · rintro ⟨⟨h1, h2⟩, hA⟩
    exact ⟨⟨⟨h1, h2.trans hnM⟩, hA⟩, h1, h2⟩

/-- For each `k`, the FC bound with loss `1/(k+2)` eventually gives the threshold bound
with loss `1/(k+1)` and constant one. -/
private theorem eventually_rpow_le_ncard {A : Set ℕ}
    (hO : ∀ ε > (0 : ℝ),
      (· ^ (1 / 2 - ε) : ℕ → ℝ) =O[atTop] fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ))
    (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 1)) ≤ ((Set.Icc 1 n ∩ A).ncard : ℝ) := by
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  obtain ⟨C, hC⟩ := (hO _ hk).bound
  have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hgrow :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [hC, hgrow, eventually_ge_atTop 1] with n hn hgn hn1
  have hx : (0 : ℝ) < n := by exact_mod_cast hn1
  simp only [Function.comp_apply] at hgn
  have hc : (0 : ℝ) ≤ ((Set.Icc 1 n ∩ A).ncard : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.norm_of_nonneg hc] at hn
  have hsplit : (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 1)) *
      (n : ℝ) ^ (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 2)) := by
    rw [← Real.rpow_add hx]
    ring_nf
  have hpos : 0 < (n : ℝ) ^ (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
    Real.rpow_pos_of_pos hx _
  refine le_of_mul_le_mul_right ?_ hpos
  rw [hsplit]
  calc (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 2)) ≤ C * ((Set.Icc 1 n ∩ A).ncard : ℝ) := hn
    _ ≤ (n : ℝ) ^ (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) *
        ((Set.Icc 1 n ∩ A).ncard : ℝ) := mul_le_mul_of_nonneg_right hgn hc
    _ = _ := mul_comm _ _

/-- Forward direction: the FC statement gives strictly increasing thresholds and finite
Sidon witnesses for every cutoff. -/
theorem finitePrefix_of_erdos_39 (h : type_of% @_root_.Erdos39.erdos_39) :
    ∃ T : ℕ → ℕ, StrictMono T ∧ ∀ M : ℕ, ∃ S ⊆ Finset.Icc 1 M, IsSidon (S : Set ℕ) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, T k ≤ n → n ≤ M →
        (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 1)) ≤ ((S ∩ Finset.Icc 1 n).card : ℝ) := by
  classical
  obtain ⟨A, -, hA, hO⟩ := h
  choose N hN using fun k => eventually_atTop.1 (eventually_rpow_le_ncard hO k)
  refine ⟨fun k => k + ∑ j ∈ Finset.range (k + 1), N j, ?_, fun M => ?_⟩
  · refine strictMono_nat_of_lt_succ fun k => ?_
    simp only [Finset.sum_range_succ _ (k + 1)]
    omega
  · refine ⟨(Finset.Icc 1 M).filter (· ∈ A), Finset.filter_subset _ _, ?_, ?_⟩
    · refine Set.IsSidon.subset (A := ((Finset.Icc 1 M).filter (· ∈ A) : Set ℕ)) hA fun x hx => ?_
      exact (Finset.mem_filter.mp hx).2
    · intro k _ n hTn hnM
      rw [card_filter_inter_Icc A hnM]
      change k + ∑ j ∈ Finset.range (k + 1), N j ≤ n at hTn
      refine hN k n (le_trans ?_ hTn)
      have := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
        (Finset.self_mem_range_succ k)
      omega

/-- Converse: by compactness one Sidon set meets every threshold, so it is infinite and
satisfies the FC bound for every `ε > 0`. -/
theorem erdos_39_of_finitePrefix
    (h : ∃ T : ℕ → ℕ, StrictMono T ∧ ∀ M : ℕ, ∃ S ⊆ Finset.Icc 1 M, IsSidon (S : Set ℕ) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, T k ≤ n → n ≤ M →
        (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 1)) ≤ ((S ∩ Finset.Icc 1 n).card : ℝ)) :
    type_of% @_root_.Erdos39.erdos_39 := by
  obtain ⟨T, -, hT⟩ := h
  obtain ⟨A, hA, hcount⟩ := exists_isSidon_ncard_of_finite
    (fun n c => ∀ k : ℕ, 1 ≤ k → T k ≤ n → (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 1)) ≤ (c : ℝ))
    (fun M => by
      obtain ⟨S, hSM, hS, hSb⟩ := hT M
      exact ⟨S, hSM, hS, fun n hn k hk hTk => hSb k hk n hTk hn⟩)
  refine ⟨A, fun hfin => ?_, hA, fun ε hε => ?_⟩
  · have hgrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop (A.ncard : ℝ)
    obtain ⟨n, hn, hTn⟩ := (hgrow.and (eventually_ge_atTop (T 2))).exists
    simp only [Function.comp_apply] at hn
    have h2 := hcount n 2 (by norm_num) hTn
    have hexp : (1 : ℝ) / 2 - 1 / (((2 : ℕ) : ℝ) + 1) = 1 / 6 := by norm_num
    rw [hexp] at h2
    have hle : ((Set.Icc 1 n ∩ A).ncard : ℝ) ≤ A.ncard := by
      exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right hfin
    linarith
  · obtain ⟨k, hk1, hkε⟩ : ∃ k : ℕ, 1 ≤ k ∧ 1 / ((k : ℝ) + 1) ≤ ε := by
      refine ⟨⌈1 / ε⌉₊ + 1, by omega, (one_div_le (by positivity) hε).2 ?_⟩
      push_cast
      linarith [Nat.le_ceil (1 / ε)]
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (T k), eventually_ge_atTop 1] with n hTn hn1
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (by positivity), one_mul]
    calc (n : ℝ) ^ (1 / 2 - ε) ≤ (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ ≤ _ := hcount n k hk1 hTn

/-- **Finite-prefix criterion for Erdős #39.** The FC statement holds if and only if there are
strictly increasing thresholds `T` such that every cutoff `M` has a Sidon set `S ⊆ [1, M]`
with `n ^ (1/2 - 1/(k+1)) ≤ |S ∩ [1, n]|` for all `k ≥ 1` and `T k ≤ n ≤ M`. -/
theorem erdos_39_iff_finitePrefix :
    type_of% @_root_.Erdos39.erdos_39 ↔
      ∃ T : ℕ → ℕ, StrictMono T ∧ ∀ M : ℕ, ∃ S ⊆ Finset.Icc 1 M, IsSidon (S : Set ℕ) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, T k ≤ n → n ≤ M →
          (n : ℝ) ^ (1 / 2 - 1 / ((k : ℝ) + 1)) ≤ ((S ∩ Finset.Icc 1 n).card : ℝ) :=
  ⟨finitePrefix_of_erdos_39, erdos_39_of_finitePrefix⟩

end ErdosSwarm.Erdos39
