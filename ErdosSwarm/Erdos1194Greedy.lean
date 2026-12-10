import FormalConjectures.ErdosProblems.«1194»

/-! # A perfect difference set of positive integers (Erdős problem 1194)

Greedy construction. Start from `∅`. At step `d ≥ 1`, if `d` is not yet a difference of the
current finite set `A`, add `z` and `z + d` with `z = 2 * max A + d + 1`. The new set is still a
Sidon set: an element `≥ z` exceeds the sum of any two elements of `A`, so both sides of
`x + y = u + v` contain the same number of new elements, and a mixed equation `z + d + a = z + c`
would make `d = c - a` a difference of `A`. After step `d`, the number `d` is a difference. The
union of all steps is a Sidon set of positive integers in which every `d ≥ 1` is a difference;
by the Sidon property every nonzero integer is a difference of exactly one ordered pair.
-/

namespace ErdosSwarm.Erdos1194

/-- `a + b = c + e` inside `S` forces `{a, b} = {c, e}`. -/
def SidonNat (S : Set ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, a + b = c + e → (a = c ∧ b = e) ∨ (a = e ∧ b = c)

/-- One greedy step: if `d` is not a difference of `A`, add `z` and `z + d` far to the right. -/
def step (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  if ∃ a ∈ A, ∃ b ∈ A, a = b + d then A
  else insert (2 * A.sup id + d + 1) (insert (2 * A.sup id + d + 1 + d) A)

/-- The greedy sets: `seq n` makes every `1 ≤ d ≤ n` a difference. -/
def seq : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => step (seq n) (n + 1)

/-- The greedy perfect difference set. -/
def greedySet : Set ℕ := ⋃ n, (seq n : Set ℕ)

theorem subset_step (A : Finset ℕ) (d : ℕ) : A ⊆ step A d := by
  unfold step
  split_ifs
  · exact le_rfl
  · intro x hx
    simp [hx]

theorem seq_mono : Monotone seq :=
  monotone_nat_of_le_succ fun n ↦ subset_step (seq n) (n + 1)

theorem zero_notMem_step {A : Finset ℕ} (hA : 0 ∉ A) (d : ℕ) : 0 ∉ step A d := by
  unfold step
  split_ifs
  · exact hA
  · simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, by omega, hA⟩

theorem exists_diff_step (A : Finset ℕ) (d : ℕ) :
    ∃ a ∈ step A d, ∃ b ∈ step A d, a = b + d := by
  unfold step
  split_ifs with h
  · exact h
  · exact ⟨2 * A.sup id + d + 1 + d, by simp, 2 * A.sup id + d + 1, by simp, rfl⟩

theorem sidon_step {A : Finset ℕ} (hA : SidonNat (A : Set ℕ)) {d : ℕ} (hd0 : 0 < d) :
    SidonNat (step A d : Set ℕ) := by
  unfold step
  split_ifs with h
  · exact hA
  push Not at h
  set M := A.sup id with hMdef
  have hM : ∀ x ∈ A, x ≤ M := fun x hx ↦ Finset.le_sup (f := id) hx
  intro a ha b hb c hc e he hsum
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb hc he
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> rcases he with he | he | he
  all_goals first
    | omega
    | exact hA a ha b hb c hc e he hsum
    | (have := hM a ha; have := hM b hb; have := hM c hc; omega)
    | (have := hM a ha; have := hM b hb; have := hM e he; omega)
    | (have := hM a ha; have := hM c hc; have := hM e he; omega)
    | (have := hM a ha; have := hM b hb; omega)
    | (have := hM a ha; have := hM c hc; omega)
    | (have := hM a ha; have := hM e he; omega)
    | (have := hM b hb; have := hM c hc; omega)
    | (have := hM b hb; have := hM e he; omega)
    | (have := hM c hc; have := hM e he; omega)
    | (have := hM a ha; omega)
    | (have := hM b hb; omega)
    | (have := hM c hc; omega)
    | (have := hM e he; omega)
    | (exfalso; exact h a ha c hc (by omega))
    | (exfalso; exact h c hc a ha (by omega))
    | (exfalso; exact h a ha e he (by omega))
    | (exfalso; exact h e he a ha (by omega))
    | (exfalso; exact h b hb c hc (by omega))
    | (exfalso; exact h c hc b hb (by omega))
    | (exfalso; exact h b hb e he (by omega))
    | (exfalso; exact h e he b hb (by omega))

theorem sidon_seq (n : ℕ) : SidonNat (seq n : Set ℕ) := by
  induction n with
  | zero => intro a ha; simp [seq] at ha
  | succ n ih => exact sidon_step ih (Nat.succ_pos n)

theorem zero_notMem_seq (n : ℕ) : 0 ∉ seq n := by
  induction n with
  | zero => simp [seq]
  | succ n ih => exact zero_notMem_step ih _

theorem exists_diff_seq {d : ℕ} (hd : 0 < d) : ∃ a ∈ seq d, ∃ b ∈ seq d, a = b + d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact exists_diff_step (seq n) (n + 1)

theorem sidon_greedySet : SidonNat greedySet := by
  intro a ha b hb c hc e he hsum
  simp only [greedySet, Set.mem_iUnion, Finset.mem_coe] at ha hb hc he
  obtain ⟨i, ha⟩ := ha
  obtain ⟨j, hb⟩ := hb
  obtain ⟨k, hc⟩ := hc
  obtain ⟨l, he⟩ := he
  set N := max (max i j) (max k l)
  exact sidon_seq N a (seq_mono (by omega) ha) b (seq_mono (by omega) hb)
    c (seq_mono (by omega) hc) e (seq_mono (by omega) he) hsum

theorem mem_greedySet {n x : ℕ} (h : x ∈ seq n) : x ∈ greedySet :=
  Set.mem_iUnion.2 ⟨n, h⟩

theorem zero_notMem_greedySet : 0 ∉ greedySet := by
  simp only [greedySet, Set.mem_iUnion, Finset.mem_coe, not_exists]
  exact zero_notMem_seq

theorem exists_diff_greedySet {d : ℕ} (hd : 0 < d) :
    ∃ a ∈ greedySet, ∃ b ∈ greedySet, a = b + d := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_diff_seq hd
  exact ⟨a, mem_greedySet ha, b, mem_greedySet hb, hab⟩

/-- A Sidon set of positive integers in which every `d ≥ 1` is a difference is a perfect
difference set over `ℤ`. -/
theorem isPerfectDifferenceSetInt_of_sidon {A : Set ℕ} (h0 : 0 ∉ A) (hS : SidonNat A)
    (hD : ∀ d, 0 < d → ∃ a ∈ A, ∃ b ∈ A, a = b + d) :
    Erdos1194.IsPerfectDifferenceSetInt A := by
  refine ⟨h0, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨-, -, hab⟩
    change ((a : ℤ) - b) ≠ 0
    omega
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩ ⟨c, e⟩ ⟨hc, he, hce⟩ h
    have h' : ((a : ℤ) - b) = c - e := h
    rcases hS a ha e he c hc b hb (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl hab
  · intro (x : ℤ) hx
    have hx' : x ≠ 0 := hx
    rcases Int.eq_nat_or_neg x with ⟨n, hn | hn⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hD n (by omega)
      refine ⟨(a, b), ⟨ha, hb, by omega⟩, ?_⟩
      change ((a : ℤ) - b) = x
      omega
    · obtain ⟨a, ha, b, hb, hab⟩ := hD n (by omega)
      refine ⟨(b, a), ⟨hb, ha, by omega⟩, ?_⟩
      change ((b : ℤ) - a) = x
      omega

theorem greedySet_isPerfectDifferenceSetInt : Erdos1194.IsPerfectDifferenceSetInt greedySet :=
  isPerfectDifferenceSetInt_of_sidon zero_notMem_greedySet sidon_greedySet
    fun _ hd ↦ exists_diff_greedySet hd

/-- Erdős #1194, research solved: a perfect difference set of positive integers exists. -/
theorem exists_perfect_difference_set :
    type_of% @_root_.Erdos1194.erdos_1194.variants.exists_perfect_difference_set :=
  ⟨greedySet, greedySet_isPerfectDifferenceSetInt⟩

end ErdosSwarm.Erdos1194
