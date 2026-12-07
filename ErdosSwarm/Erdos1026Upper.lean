import FormalConjectures.ErdosProblems.«1026»

/-!
# Erdős #1026: the upper bound `c ≤ 1` (Cambie's construction)

FC `erdos_1026.variants.upper_bound` says `1 ∈ upperBounds admissibleConstants`: no constant
`c > 1` is admissible.

Construction. For `n = k²`, split the indices into `k` consecutive blocks of length `k`. Index
`i` lies in block `a = i / k` at position `b = i % k`, and gets weight
`w i = (k - 1 - a) k + b ∈ [0, k²)`. The weights increase inside a block and decrease from block to
block. The sequence is `x i = 1 + η w i / k²`, so it is injective and takes values in `[1, 1 + η)`.

* A monotone (non-decreasing) subsequence stays inside one block, so it has at most `k` terms.
* An antitone subsequence meets each block at most once, so it has at most `k` terms.

So every monotone subsequence sum is at most `k (1 + η)`, while `∑ x i ≥ k²`. With `ε = (c - 1)/2`
and `η = (c - 1)/4`, admissibility would need `(c - ε) k ≤ k (1 + η)`, which is false for `k > 0`.
-/

namespace ErdosSwarm.Erdos1026

open Filter Finset

/-- The weight of index `i` when `k` blocks of length `k` are used: block `i / k` is placed
`k - 1 - i / k` blocks from the bottom, at height `i % k` inside it. -/
noncomputable def w (k i : ℕ) : ℝ := ((k : ℝ) - 1 - ((i / k : ℕ) : ℝ)) * k + ((i % k : ℕ) : ℝ)

/-- Cambie's sequence `x i = 1 + η w i / k²` on `k²` indices. -/
noncomputable def seq (k : ℕ) (η : ℝ) (i : Fin (k * k)) : ℝ := 1 + η * w k i / (k * k)

/-- Inside a block the weights increase. -/
theorem w_lt_of_div_eq {k i j : ℕ} (hij : i < j) (h : i / k = j / k) : w k i < w k j := by
  have hi := Nat.div_add_mod i k
  have hj := Nat.div_add_mod j k
  rw [h] at hi
  have hb : i % k < j % k := by linarith
  have hb' : ((i % k : ℕ) : ℝ) < ((j % k : ℕ) : ℝ) := by exact_mod_cast hb
  unfold w
  rw [h]
  linarith

/-- From an earlier block to a later one the weights decrease. -/
theorem w_lt_of_div_lt {k i j : ℕ} (hk : 0 < k) (h : i / k < j / k) : w k j < w k i := by
  have ha : ((i / k : ℕ) : ℝ) + 1 ≤ ((j / k : ℕ) : ℝ) := by exact_mod_cast h
  have hbj : ((j % k : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.mod_lt j hk
  have hbi : (0 : ℝ) ≤ ((i % k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right ha hk0
  unfold w
  nlinarith

/-- The weights lie in `[0, k²)`. -/
theorem w_bounds {k i : ℕ} (hi : i < k * k) : 0 ≤ w k i ∧ w k i < (k : ℝ) * k := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have ha : ((i / k : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.div_lt_of_lt_mul hi
  have hb : ((i % k : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.mod_lt i hk
  have ha0 : (0 : ℝ) ≤ ((i / k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ ((i % k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ ((k : ℝ) - 1 - ((i / k : ℕ) : ℝ)) * k :=
    mul_nonneg (by linarith) hk0
  unfold w
  constructor
  · linarith
  · nlinarith

/-- For indices `i < j`, either `i` is in an earlier block and has the larger weight, or both are in
the same block and `i` has the smaller weight. -/
theorem w_cases {k i j : ℕ} (hk : 0 < k) (hij : i < j) :
    (i / k < j / k ∧ w k j < w k i) ∨ (i / k = j / k ∧ w k i < w k j) := by
  rcases (Nat.div_le_div_right (c := k) hij.le).lt_or_eq with h | h
  · exact Or.inl ⟨h, w_lt_of_div_lt hk h⟩
  · exact Or.inr ⟨h, w_lt_of_div_eq hij h⟩

theorem seq_lt_seq {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η) {i j : Fin (k * k)}
    (h : w k i < w k j) : seq k η i < seq k η j := by
  have hkk : (0 : ℝ) < (k : ℝ) * k := by positivity
  unfold seq
  have := mul_lt_mul_of_pos_left h hη
  have := div_lt_div_of_pos_right this hkk
  linarith

theorem seq_bounds {k : ℕ} {η : ℝ} (hη : 0 < η) (i : Fin (k * k)) :
    1 ≤ seq k η i ∧ seq k η i < 1 + η := by
  obtain ⟨h0, h1⟩ := w_bounds i.2
  have hkk : (0 : ℝ) < (k : ℝ) * k := lt_of_le_of_lt h0 h1
  unfold seq
  constructor
  · have : 0 ≤ η * w k i / (k * k) := div_nonneg (mul_nonneg hη.le h0) hkk.le
    linarith
  · have : η * w k i / (k * k) < η := by
      rw [div_lt_iff₀ hkk]
      exact mul_lt_mul_of_pos_left h1 hη
    linarith

theorem seq_injective {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η) :
    Function.Injective (seq k η) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · rcases w_cases hk (show i.val < j.val from h) with ⟨_, hw⟩ | ⟨_, hw⟩
    · exact (seq_lt_seq hk hη hw).ne' hij
    · exact (seq_lt_seq hk hη hw).ne hij
  · rcases w_cases hk (show j.val < i.val from h) with ⟨_, hw⟩ | ⟨_, hw⟩
    · exact (seq_lt_seq hk hη hw).ne hij
    · exact (seq_lt_seq hk hη hw).ne' hij

/-- A monotone subsequence of Cambie's sequence stays in one block, so it has at most `k`
terms. -/
theorem card_le_of_monotoneOn {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η)
    {I : Finset (Fin (k * k))} (hI : MonotoneOn (seq k η) ↑I) : #I ≤ k := by
  have hblock : ∀ i ∈ I, ∀ j ∈ I, i < j → i.val / k = j.val / k := by
    intro i hi j hj hij
    rcases w_cases hk (show i.val < j.val from hij) with ⟨_, hw⟩ | ⟨h, _⟩
    · exact absurd (hI (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj) hij.le)
        (not_le.2 (seq_lt_seq hk hη hw))
    · exact h
  have hblock' : ∀ i ∈ I, ∀ j ∈ I, i.val / k = j.val / k := by
    intro i hi j hj
    rcases lt_trichotomy i j with h | rfl | h
    · exact hblock i hi j hj h
    · rfl
    · exact (hblock j hj i hi h).symm
  calc #I ≤ #(range k) := by
        refine card_le_card_of_injOn (fun i => i.val % k) (fun i _ => ?_) ?_
        · exact Finset.mem_coe.2 (mem_range.2 (Nat.mod_lt _ hk))
        · intro i hi j hj hmod
          have h1 := Nat.div_add_mod i.val k
          have h2 := Nat.div_add_mod j.val k
          rw [hblock' i hi j hj] at h1
          exact Fin.ext (by simp only at hmod; omega)
    _ = k := card_range k

/-- An antitone subsequence of Cambie's sequence meets each block at most once, so it has at
most `k` terms. -/
theorem card_le_of_antitoneOn {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η)
    {I : Finset (Fin (k * k))} (hI : AntitoneOn (seq k η) ↑I) : #I ≤ k := by
  have hne : ∀ i ∈ I, ∀ j ∈ I, i < j → i.val / k ≠ j.val / k := by
    intro i hi j hj hij hdiv
    rcases w_cases hk (show i.val < j.val from hij) with ⟨h, _⟩ | ⟨_, hw⟩
    · exact h.ne hdiv
    · exact absurd (hI (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj) hij.le)
        (not_le.2 (seq_lt_seq hk hη hw))
  calc #I ≤ #(range k) := by
        refine card_le_card_of_injOn (fun i => i.val / k) (fun i _ => ?_) ?_
        · exact Finset.mem_coe.2 (mem_range.2 (Nat.div_lt_of_lt_mul i.2))
        · intro i hi j hj hdiv
          by_contra hij
          rcases lt_or_gt_of_ne hij with h | h
          · exact hne i hi j hj h hdiv
          · exact hne j hj i hi h hdiv.symm
    _ = k := card_range k

/-- Every monotone subsequence sum of Cambie's sequence is at most `k (1 + η)`. -/
theorem sum_le {k : ℕ} {η : ℝ} (hk : 0 < k) (hη : 0 < η) {S : ℝ}
    (hS : S ∈ Erdos1026.monotonicSubsequenceSums (seq k η)) : S ≤ k * (1 + η) := by
  obtain ⟨I, hI, rfl⟩ := hS
  have hcard : #I ≤ k := hI.elim (card_le_of_monotoneOn hk hη) (card_le_of_antitoneOn hk hη)
  have hcard' : ((#I : ℕ) : ℝ) ≤ k := by exact_mod_cast hcard
  calc ∑ i ∈ I, seq k η i ≤ #I • (1 + η) :=
        sum_le_card_nsmul _ _ _ fun i _ => (seq_bounds hη i).2.le
    _ = (#I : ℝ) * (1 + η) := nsmul_eq_mul _ _
    _ ≤ k * (1 + η) := mul_le_mul_of_nonneg_right hcard' (by linarith)

/-- The whole sequence sums to at least `k²`. -/
theorem le_sum {k : ℕ} {η : ℝ} (hη : 0 < η) : (k : ℝ) * k ≤ ∑ i, seq k η i := by
  calc (k : ℝ) * k = ∑ _i : Fin (k * k), (1 : ℝ) := by simp
    _ ≤ ∑ i, seq k η i := sum_le_sum fun i _ => (seq_bounds hη i).1

/-- Erdős #1026, Cambie's upper bound: no constant above `1` is admissible. -/
theorem one_mem_upperBounds : 1 ∈ upperBounds Erdos1026.admissibleConstants := by
  intro c hc
  by_contra! hc1
  have hε : 0 < (c - 1) / 2 := by linarith
  have hη : 0 < (c - 1) / 4 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc ((c - 1) / 2) hε)
  have hk : 0 < N + 1 := Nat.succ_pos N
  have hNk : N ≤ (N + 1) * (N + 1) := by nlinarith
  obtain ⟨S, hS, hle⟩ := hN ((N + 1) * (N + 1)) hNk (seq (N + 1) ((c - 1) / 4))
    (seq_injective hk hη) (fun i => lt_of_lt_of_le one_pos (seq_bounds hη i).1)
  have hSle := sum_le hk hη hS
  have hsum := le_sum (k := N + 1) hη
  set k : ℝ := ((N + 1 : ℕ) : ℝ) with hkdef
  have hk0 : 0 < k := by positivity
  have hsqrt : Real.sqrt (((N + 1) * (N + 1) : ℕ) : ℝ) = k := by
    rw [Nat.cast_mul]
    exact Real.sqrt_mul_self hk0.le
  rw [hsqrt] at hle
  have hpos : 0 ≤ (c - (c - 1) / 2) / k := div_nonneg (by linarith) hk0.le
  have h1 := mul_le_mul_of_nonneg_left hsum hpos
  have h2 : (c - (c - 1) / 2) / k * (k * k) = (c - (c - 1) / 2) * k := by
    field_simp
  have h3 : 0 < (c - 1) / 4 * k := mul_pos hη hk0
  nlinarith

end ErdosSwarm.Erdos1026
