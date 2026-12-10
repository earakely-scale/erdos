import ErdosSwarm.Erdos1194Greedy

/-! # A perfect difference set with `a_n ≪ n³` (Erdős problem 1194)

Greedy construction with small new elements (after Lev 2004, Section 3). Start from `∅`. At
step `d ≥ 1`, if `d` is not yet a difference of the current finite Sidon set `A`, add `z` and
`z + d`, where `z ≥ 1` is the least number outside an explicit finite set `bad A d` of
candidates that could spoil the Sidon property. These candidates are `b + c - a`,
`b + c - a - d`, `(a + b) / 2`, `(a + b) / 2 - d`, `(a + b - d) / 2`, `a + d`, `a - 2d` and `a - d`
for `a, b, c ∈ A`, so `|bad A d| ≤ 2m³ + 3m² + 3m` with `m = |A|`, and some
`z ≤ 2m³ + 3m² + 3m + 1` is good. After step `n` the set has at most `2n` elements, all at most
`40 n³`, and `n` is a difference of it. By the Sidon property the larger element `a_n` of the
unique representation `n = a_n - b_n` is the one found by step `n`, so `a_n ≤ 40 n³`.
-/

namespace ErdosSwarm.Erdos1194

/-- Inserting `x` keeps a Sidon set Sidon when `x + a ≠ b + c` and `2x ≠ a + b`. -/
theorem sidon_insert {S : Set ℕ} (hS : SidonNat S) {x : ℕ}
    (h1 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, x + a ≠ b + c)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, 2 * x ≠ a + b) : SidonNat (insert x S) := by
  intro a ha b hb c hc e he hsum
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    rcases he with he | he
  all_goals first
    | exact hS a ha b hb c hc e he hsum
    | omega
    | exact (h1 b hb c hc e he (by omega)).elim
    | exact (h1 a ha c hc e he (by omega)).elim
    | exact (h1 e he a ha b hb (by omega)).elim
    | exact (h1 c hc a ha b hb (by omega)).elim
    | exact (h2 c hc e he (by omega)).elim
    | exact (h2 a ha b hb (by omega)).elim

/-- The candidates for `z` that could spoil the Sidon property of `A ∪ {z, z + d}`. -/
def bad (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (A ×ˢ A ×ˢ A).image (fun p ↦ p.2.1 + p.2.2 - p.1) ∪
  (A ×ˢ A ×ˢ A).image (fun p ↦ p.2.1 + p.2.2 - p.1 - d) ∪
  (A ×ˢ A).image (fun p ↦ (p.1 + p.2) / 2) ∪
  (A ×ˢ A).image (fun p ↦ (p.1 + p.2) / 2 - d) ∪
  (A ×ˢ A).image (fun p ↦ (p.1 + p.2 - d) / 2) ∪
  A.image (· + d) ∪ A.image (· - 2 * d) ∪ A.image (· - d)

theorem card_bad_le (A : Finset ℕ) (d : ℕ) :
    (bad A d).card ≤ 2 * A.card ^ 3 + 3 * A.card ^ 2 + 3 * A.card := by
  calc (bad A d).card ≤ A.card ^ 3 + A.card ^ 3 + A.card ^ 2 + A.card ^ 2 + A.card ^ 2 +
        A.card + A.card + A.card := by
        unfold bad
        repeat refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
        all_goals first
          | exact Finset.card_image_le.trans
              (le_of_eq (by simp only [Finset.card_product]; ring))
          | exact Finset.card_image_le
    _ = 2 * A.card ^ 3 + 3 * A.card ^ 2 + 3 * A.card := by ring

theorem exists_good (A : Finset ℕ) (d : ℕ) :
    ∃ z, 0 < z ∧ z ∉ bad A d ∧ z ≤ 2 * A.card ^ 3 + 3 * A.card ^ 2 + 3 * A.card + 1 := by
  obtain ⟨z, hz, hzb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := bad A d) (t := Finset.Icc 1 (2 * A.card ^ 3 + 3 * A.card ^ 2 + 3 * A.card + 1))
    (by have := card_bad_le A d; simp only [Nat.card_Icc]; omega)
  rw [Finset.mem_Icc] at hz
  exact ⟨z, by omega, hzb, hz.2⟩

/-- The least good `z`: positive and outside `bad A d`. -/
def pick (A : Finset ℕ) (d : ℕ) : ℕ :=
  Nat.find (p := fun z ↦ 0 < z ∧ z ∉ bad A d)
    (let ⟨z, h0, hb, _⟩ := exists_good A d; ⟨z, h0, hb⟩)

theorem pick_spec (A : Finset ℕ) (d : ℕ) : 0 < pick A d ∧ pick A d ∉ bad A d :=
  Nat.find_spec (p := fun z ↦ 0 < z ∧ z ∉ bad A d) _

theorem pick_le (A : Finset ℕ) (d : ℕ) :
    pick A d ≤ 2 * A.card ^ 3 + 3 * A.card ^ 2 + 3 * A.card + 1 := by
  obtain ⟨z, h0, hb, hz⟩ := exists_good A d
  exact (Nat.find_min' (p := fun z ↦ 0 < z ∧ z ∉ bad A d) _ ⟨h0, hb⟩).trans hz

/-- Adding a good `z` and `z + d` keeps a Sidon set Sidon when `d` is not a difference. -/
theorem sidon_insert_pair {A : Finset ℕ} (hA : SidonNat (A : Set ℕ)) {d z : ℕ} (hd : 0 < d)
    (hnd : ¬ ∃ a ∈ A, ∃ b ∈ A, a = b + d) (hz : z ∉ bad A d) :
    SidonNat (insert (z + d) (insert z (A : Set ℕ))) := by
  push Not at hnd
  have f1 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, z + a ≠ b + c := by
    intro a ha b hb c hc h
    refine hz ?_
    simp only [bad, Finset.mem_union]
    iterate 7 left
    exact Finset.mem_image.2 ⟨(a, b, c), by simp [ha, hb, hc], by simp only; omega⟩
  have f2 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, z + d + a ≠ b + c := by
    intro a ha b hb c hc h
    refine hz ?_
    simp only [bad, Finset.mem_union]
    iterate 6 left
    right
    exact Finset.mem_image.2 ⟨(a, b, c), by simp [ha, hb, hc], by simp only; omega⟩
  have f3 : ∀ a ∈ A, ∀ b ∈ A, 2 * z ≠ a + b := by
    intro a ha b hb h
    refine hz ?_
    simp only [bad, Finset.mem_union]
    iterate 5 left
    right
    exact Finset.mem_image.2 ⟨(a, b), by simp [ha, hb], by simp only; omega⟩
  have f4 : ∀ a ∈ A, ∀ b ∈ A, 2 * (z + d) ≠ a + b := by
    intro a ha b hb h
    refine hz ?_
    simp only [bad, Finset.mem_union]
    iterate 4 left
    right
    exact Finset.mem_image.2 ⟨(a, b), by simp [ha, hb], by simp only; omega⟩
  have f5 : ∀ a ∈ A, ∀ b ∈ A, z + d + z ≠ a + b := by
    intro a ha b hb h
    refine hz ?_
    simp only [bad, Finset.mem_union]
    iterate 3 left
    right
    exact Finset.mem_image.2 ⟨(a, b), by simp [ha, hb], by simp only; omega⟩
  have f6 : ∀ a ∈ A, z ≠ a + d := by
    intro a ha h
    refine hz ?_
    simp only [bad, Finset.mem_union]
    iterate 2 left
    right
    exact Finset.mem_image.2 ⟨a, ha, h.symm⟩
  have f7 : ∀ a ∈ A, z + 2 * d ≠ a := by
    intro a ha h
    refine hz ?_
    simp only [bad, Finset.mem_union]
    left
    right
    exact Finset.mem_image.2 ⟨a, ha, by omega⟩
  have f8 : ∀ a ∈ A, z + d ≠ a := by
    intro a ha h
    refine hz ?_
    simp only [bad, Finset.mem_union]
    right
    exact Finset.mem_image.2 ⟨a, ha, by omega⟩
  have hS1 : SidonNat (insert z (A : Set ℕ)) :=
    sidon_insert hA (fun a ha b hb c hc ↦ f1 a ha b hb c hc)
      (fun a ha b hb ↦ f3 a ha b hb)
  refine sidon_insert hS1 ?_ ?_
  · intro a ha b hb c hc
    simp only [Set.mem_insert_iff, Finset.mem_coe] at ha hb hc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    all_goals first
      | exact f2 a ha b hb c hc
      | (subst ha; exact f5 b hb c hc)
      | (intro h; exact hnd c hc a ha (by omega))
      | (intro h; exact hnd b hb a ha (by omega))
      | (intro h; exact f8 c hc (by omega))
      | (intro h; exact f8 b hb (by omega))
      | (intro h; exact f6 a ha (by omega))
      | omega
  · intro a ha b hb
    simp only [Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    all_goals first
      | exact f4 a ha b hb
      | (intro h; exact f7 b hb (by omega))
      | (intro h; exact f7 a ha (by omega))
      | omega

/-- One greedy step: if `d` is not a difference of `A`, add the least good `z` and `z + d`. -/
def cstep (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  if ∃ a ∈ A, ∃ b ∈ A, a = b + d then A
  else insert (pick A d + d) (insert (pick A d) A)

/-- The greedy sets: `cseq n` makes every `1 ≤ d ≤ n` a difference. -/
def cseq : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => cstep (cseq n) (n + 1)

/-- The greedy perfect difference set with cubic growth. -/
def cubicSet : Set ℕ := ⋃ n, (cseq n : Set ℕ)

theorem subset_cstep (A : Finset ℕ) (d : ℕ) : A ⊆ cstep A d := by
  unfold cstep
  split_ifs
  · exact le_rfl
  · intro x hx
    simp [hx]

theorem cseq_mono : Monotone cseq :=
  monotone_nat_of_le_succ fun n ↦ subset_cstep (cseq n) (n + 1)

theorem zero_notMem_cstep {A : Finset ℕ} (hA : 0 ∉ A) (d : ℕ) : 0 ∉ cstep A d := by
  have := (pick_spec A d).1
  unfold cstep
  split_ifs
  · exact hA
  · simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, by omega, hA⟩

theorem exists_diff_cstep (A : Finset ℕ) (d : ℕ) :
    ∃ a ∈ cstep A d, ∃ b ∈ cstep A d, a = b + d := by
  unfold cstep
  split_ifs with h
  · exact h
  · exact ⟨pick A d + d, by simp, pick A d, by simp, rfl⟩

theorem sidon_cstep {A : Finset ℕ} (hA : SidonNat (A : Set ℕ)) {d : ℕ} (hd : 0 < d) :
    SidonNat (cstep A d : Set ℕ) := by
  unfold cstep
  split_ifs with h
  · exact hA
  · rw [Finset.coe_insert, Finset.coe_insert]
    exact sidon_insert_pair hA hd h (pick_spec A d).2

theorem card_cstep_le (A : Finset ℕ) (d : ℕ) : (cstep A d).card ≤ A.card + 2 := by
  unfold cstep
  split_ifs
  · omega
  · exact (Finset.card_insert_le _ _).trans (by have := Finset.card_insert_le (pick A d) A; omega)

theorem le_cstep {A : Finset ℕ} {d B : ℕ} (hB : ∀ x ∈ A, x ≤ B)
    (hpick : 2 * A.card ^ 3 + 3 * A.card ^ 2 + 3 * A.card + 1 + d ≤ B) :
    ∀ x ∈ cstep A d, x ≤ B := by
  have := pick_le A d
  unfold cstep
  split_ifs
  · exact hB
  · intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · exact hB x hx

theorem sidon_cseq (n : ℕ) : SidonNat (cseq n : Set ℕ) := by
  induction n with
  | zero => intro a ha; simp [cseq] at ha
  | succ n ih => exact sidon_cstep ih (Nat.succ_pos n)

theorem zero_notMem_cseq (n : ℕ) : 0 ∉ cseq n := by
  induction n with
  | zero => simp [cseq]
  | succ n ih => exact zero_notMem_cstep ih _

theorem card_cseq_le (n : ℕ) : (cseq n).card ≤ 2 * n := by
  induction n with
  | zero => simp [cseq]
  | succ n ih => exact (card_cstep_le _ _).trans (by omega)

theorem cubic_aux {m n : ℕ} (hm : m ≤ 2 * n) :
    2 * m ^ 3 + 3 * m ^ 2 + 3 * m + 1 + (n + 1) ≤ 40 * (n + 1) ^ 3 := by
  have h3 := Nat.pow_le_pow_left hm 3
  have h2 := Nat.pow_le_pow_left hm 2
  ring_nf at h3 h2 ⊢
  omega

/-- Every element added by step `n` is at most `40 n³`. -/
theorem le_cseq (n : ℕ) : ∀ x ∈ cseq n, x ≤ 40 * n ^ 3 := by
  induction n with
  | zero => simp [cseq]
  | succ n ih =>
    refine le_cstep (fun x hx ↦ (ih x hx).trans ?_) (cubic_aux (card_cseq_le n))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) 3)

theorem exists_diff_cseq {d : ℕ} (hd : 0 < d) : ∃ a ∈ cseq d, ∃ b ∈ cseq d, a = b + d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact exists_diff_cstep (cseq n) (n + 1)

theorem mem_cubicSet {n x : ℕ} (h : x ∈ cseq n) : x ∈ cubicSet :=
  Set.mem_iUnion.2 ⟨n, h⟩

theorem sidon_cubicSet : SidonNat cubicSet := by
  intro a ha b hb c hc e he hsum
  simp only [cubicSet, Set.mem_iUnion, Finset.mem_coe] at ha hb hc he
  obtain ⟨i, ha⟩ := ha
  obtain ⟨j, hb⟩ := hb
  obtain ⟨k, hc⟩ := hc
  obtain ⟨l, he⟩ := he
  set N := max (max i j) (max k l)
  exact sidon_cseq N a (cseq_mono (by omega) ha) b (cseq_mono (by omega) hb)
    c (cseq_mono (by omega) hc) e (cseq_mono (by omega) he) hsum

theorem zero_notMem_cubicSet : 0 ∉ cubicSet := by
  simp only [cubicSet, Set.mem_iUnion, Finset.mem_coe, not_exists]
  exact zero_notMem_cseq

theorem cubicSet_isPerfectDifferenceSetInt : Erdos1194.IsPerfectDifferenceSetInt cubicSet :=
  isPerfectDifferenceSetInt_of_sidon zero_notMem_cubicSet sidon_cubicSet fun _ hd ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := exists_diff_cseq hd
    exact ⟨a, mem_cubicSet ha, b, mem_cubicSet hb, hab⟩

/-- The larger element `a_n` of the representation of `n ≥ 1` is at most `40 n³`. -/
theorem larger_le {n a : ℕ} (hn : 0 < n) (ha : Erdos1194.IsLargerElement cubicSet n a) :
    a ≤ 40 * n ^ 3 := by
  obtain ⟨ha, b, hb, hab⟩ := ha
  obtain ⟨a', ha', b', hb', hab'⟩ := exists_diff_cseq hn
  rcases sidon_cubicSet a ha b' (mem_cubicSet hb') a' (mem_cubicSet ha') b hb (by omega) with
    ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact le_cseq n a ha'
  · omega

/-- Erdős #1194, research solved: some perfect difference set has `a_n ≪ n³`. -/
theorem greedy_upper_bound :
    type_of% @_root_.Erdos1194.erdos_1194.variants.greedy_upper_bound := by
  refine ⟨cubicSet, cubicSet_isPerfectDifferenceSetInt, 40, fun n hn a ha ↦ ?_⟩
  exact_mod_cast larger_le hn ha

end ErdosSwarm.Erdos1194
