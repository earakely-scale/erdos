import ErdosSwarm.Erdos28Windows

/-!
# Finite representation windows from digit sets

Suppose the digits in `D` represent every number below the radix `q` as an
ordinary sum, and each residue modulo `q` has at most `C` ordered digit pairs.
The numbers formed from `k` such digits represent every target below `q^k`
with at most `C^k` ordered representations. The upper bound holds at every
target, including sums that carry beyond the last digit.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- The numbers formed from `k` digits in `D`, with the last digit appended at each step. -/
def digitBlock (q : ℕ) (D : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => image₂ (fun a d => q * a + d) (digitBlock q D k) D

/-- Ordered digit pairs whose sum is congruent to `r` modulo `q`. -/
def digitResiduePairs (q : ℕ) (D : Finset ℕ) (r : ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ D).filter fun p => (p.1 + p.2) % q = r

/-- Every number in a block of `k` digits is below `q^k`. -/
theorem digitBlock_subset_range {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (k : ℕ) :
    digitBlock q D k ⊆ range (q ^ k) := by
  induction k with
  | zero => simp [digitBlock]
  | succ k ih =>
    intro x hx
    obtain ⟨a, ha, d, hd, rfl⟩ := mem_image₂.mp hx
    have ha' := mem_range.mp (ih ha)
    have hd' := mem_range.mp (hD hd)
    have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ha')
    rw [Nat.mul_succ] at h
    rw [mem_range, Nat.pow_succ']
    omega

/-- Concatenating ordinary digit representations covers the entire prefix. -/
theorem exists_add_digitBlock {q : ℕ} {D : Finset ℕ} (hq : 0 < q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) (k : ℕ) :
    ∀ n < q ^ k, ∃ a ∈ digitBlock q D k, ∃ b ∈ digitBlock q D k, a + b = n := by
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    simp [this, digitBlock]
  | succ k ih =>
    intro n hn
    rw [Nat.pow_succ'] at hn
    obtain ⟨a, ha, b, hb, hab⟩ := ih (n / q) (Nat.div_lt_of_lt_mul hn)
    obtain ⟨d, hd, e, he, hde⟩ := hcover (n % q) (Nat.mod_lt _ hq)
    refine ⟨q * a + d, mem_image₂_of_mem ha hd, q * b + e, mem_image₂_of_mem hb he, ?_⟩
    calc
      q * a + d + (q * b + e) = q * (a + b) + (d + e) := by ring
      _ = n := by rw [hab, hde, Nat.div_add_mod]

/-- The ordinary digit coverage gives a positive ordered count at each target in the prefix. -/
theorem one_le_sumRep_digitBlock {q : ℕ} {D : Finset ℕ} (hq : 0 < q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) {k n : ℕ} (hn : n < q ^ k) :
    1 ≤ sumRep (digitBlock q D k : Set ℕ) n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_digitBlock hq hcover k n hn
  rw [sumRep_def]
  apply card_pos.mpr
  exact ⟨(a, b), by simp [hab, ha, hb]⟩

private theorem div_mod_mem_digitBlock {q k x : ℕ} {D : Finset ℕ} (hq : 0 < q)
    (hD : D ⊆ range q) (hx : x ∈ digitBlock q D (k + 1)) :
    x / q ∈ digitBlock q D k ∧ x % q ∈ D := by
  obtain ⟨a, ha, d, hd, rfl⟩ := mem_image₂.mp hx
  have hlt := mem_range.mp (hD hd)
  simpa [Nat.mul_add_div hq, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt] using And.intro ha hd

/-- Fixing the low digit of each summand determines the sum of the two upper parts. -/
private theorem high_sum {q a b : ℕ} (hq : 0 < q) :
    a / q + b / q = (a + b - (a % q + b % q)) / q := by
  have h : q * (a / q + b / q) + (a % q + b % q) = a + b := by
    rw [Nat.mul_add]
    have := Nat.div_add_mod a q
    have := Nat.div_add_mod b q
    omega
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hq]

/-- A bound on the cyclic digit counts gives a bound at *all* ordinary sums of the block. -/
theorem sumRep_digitBlock_le {q C : ℕ} {D : Finset ℕ} (hq : 0 < q) (hD : D ⊆ range q)
    (hcap : ∀ r < q, (digitResiduePairs q D r).card ≤ C) (k n : ℕ) :
    sumRep (digitBlock q D k : Set ℕ) n ≤ C ^ k := by
  classical
  induction k generalizing n with
  | zero =>
    rw [← cnt_eq_sumRep, cnt]
    exact (card_filter_le ..).trans (by simp [digitBlock])
  | succ k ih =>
    let reps (j t : ℕ) := (antidiagonal t).filter
      (fun p : ℕ × ℕ => p.1 ∈ digitBlock q D j ∧ p.2 ∈ digitBlock q D j)
    have hcard (j t : ℕ) : (reps j t).card = sumRep (digitBlock q D j : Set ℕ) t := by
      rw [sumRep_def]
      congr 1
      ext p
      simp [reps]
    let low (p : ℕ × ℕ) := (p.1 % q, p.2 % q)
    let residues := digitResiduePairs q D (n % q)
    have maps : Set.MapsTo low (reps (k + 1) n) residues := by
      intro p hp
      obtain ⟨hs, ha, hb⟩ := mem_filter.mp hp
      have hab : p.1 + p.2 = n := mem_antidiagonal.mp hs
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(div_mod_mem_digitBlock hq hD ha).2,
        (div_mod_mem_digitBlock hq hD hb).2⟩, (Nat.add_mod _ _ _).symm.trans (congrArg (· % q) hab)⟩
    have fiber (d : ℕ × ℕ) :
        ((reps (k + 1) n).filter (fun p => low p = d)).card ≤ C ^ k := by
      let t := (n - (d.1 + d.2)) / q
      apply le_trans (b := (reps k t).card)
      · apply card_le_card_of_injOn (fun p => (p.1 / q, p.2 / q))
        · intro p hp
          obtain ⟨hrep, hd⟩ := mem_filter.mp hp
          obtain ⟨hs, ha, hb⟩ := mem_filter.mp hrep
          have hab : p.1 + p.2 = n := mem_antidiagonal.mp hs
          obtain rfl := hd.symm
          exact mem_filter.mpr ⟨mem_antidiagonal.mpr (by simpa [t, low, hab] using
            (high_sum (a := p.1) (b := p.2) hq)), (div_mod_mem_digitBlock hq hD ha).1,
            (div_mod_mem_digitBlock hq hD hb).1⟩
        · intro p hp p' hp' hh
          have hl := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
          obtain ⟨hl₁, hl₂⟩ := Prod.mk.inj hl
          obtain ⟨hh₁, hh₂⟩ := Prod.mk.inj hh
          exact Prod.ext
            (by simpa only [Nat.div_add_mod] using congrArg₂ (fun h l => q * h + l) hh₁ hl₁)
            (by simpa only [Nat.div_add_mod] using congrArg₂ (fun h l => q * h + l) hh₂ hl₂)
      · rw [hcard]; exact ih t
    calc
      _ = (reps (k + 1) n).card := (hcard _ _).symm
      _ = _ := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _d ∈ residues, C ^ k := sum_le_sum fun d _ => fiber d
      _ = residues.card * C ^ k := by simp
      _ ≤ C ^ (k + 1) := by
        rw [Nat.pow_succ']
        exact Nat.mul_le_mul_right _ (hcap _ (Nat.mod_lt _ hq))

/-- A cyclic digit cap of `C` gives a feasible ordinary window of length `q^k` at cap `C^k`. -/
theorem feasible_digitBlock {q C : ℕ} {D : Finset ℕ} (hq : 0 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r)
    (hcap : ∀ r < q, (digitResiduePairs q D r).card ≤ C) (k : ℕ) :
    Feasible 0 (C ^ k) (q ^ k - 1) := by
  have hpow := pow_pos hq k
  refine ⟨digitBlock q D k, ?_, fun n _ hn => ?_⟩
  · simpa [Nat.sub_add_cancel (show 1 ≤ q ^ k from hpow)] using digitBlock_subset_range hD k
  · exact ⟨one_le_sumRep_digitBlock hq hcover (by omega), sumRep_digitBlock_le hq hD hcap k n⟩

end ErdosSwarm.Erdos28Windows
