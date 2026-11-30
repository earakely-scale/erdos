import FormalConjectures.ErdosProblems.«1055»
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Every positive class in Erdős problem 1055 contains a prime. -/

namespace ErdosSwarm.Erdos1055

open _root_.Erdos1055 (IsOfClass)

private theorem class_one {p : ℕ} :
    IsOfClass 1 p ↔ (p + 1).primeFactors ⊆ {2, 3} := by
  unfold IsOfClass PNat.caseStrongInductionOn
  rw [PNat.strongInductionOn]
  rfl

private theorem two_class_one : IsOfClass 1 2 := by
  apply class_one.mpr
  change (3 : ℕ).primeFactors ⊆ {2, 3}
  rw [Nat.prime_three.primeFactors]
  simp

private theorem three_class_one : IsOfClass 1 3 := by
  apply class_one.mpr
  change ((2 : ℕ) ^ 2).primeFactors ⊆ {2, 3}
  rw [Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
  simp

private theorem five_class_one : IsOfClass 1 5 := by
  apply class_one.mpr
  change ((2 : ℕ) * 3).primeFactors ⊆ {2, 3}
  rw [Nat.primeFactors_mul (by decide) (by decide)]
  simp [Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]

private theorem class_succ {n : ℕ+} {p : ℕ} :
    IsOfClass (n + 1) p ↔
      (∀ m : ℕ+, m ≤ n → ¬ IsOfClass m p) ∧
      (∀ q ∈ (p + 1).primeFactors, ∃ m : ℕ+, m ≤ n ∧ IsOfClass m q) ∧
      (∃ q ∈ (p + 1).primeFactors, ∀ m : ℕ+, m ≤ n → IsOfClass m q → m = n) := by
  obtain ⟨n, hn⟩ := n
  cases n with
  | zero => omega
  | succ n =>
    let k : ℕ+ := ⟨n + 1, hn⟩
    have unroll :
        IsOfClass (k + 1) p ↔
          (∀ (m : ℕ+) (_ : m ≤ k), ¬ IsOfClass m p) ∧
          (∀ q ∈ (p + 1).primeFactors,
            ∃ (m : ℕ+) (_ : m ≤ k), IsOfClass m q) ∧
          (∃ q ∈ (p + 1).primeFactors,
            ∀ (m : ℕ+) (_ : m ≤ k), IsOfClass m q → m = k) := by
      conv_lhs =>
        unfold IsOfClass PNat.caseStrongInductionOn
        rw [PNat.strongInductionOn]
      rfl
    simpa only [exists_prop] using unroll

private theorem class_unique {i j : ℕ+} {p : ℕ}
    (hi : IsOfClass i p) (hj : IsOfClass j p) : i = j := by
  have not_lt {a b : ℕ+} (ha : IsOfClass a p) (hb : IsOfClass b p) : ¬ a < b := by
    revert hb
    induction b using PNat.recOn with
    | one => exact fun _ h => (not_lt_of_ge (bot_le (a := a))) h
    | succ n _ =>
      exact fun h hlt => (class_succ.mp h).1 a (PNat.lt_add_one_iff.mp hlt) ha
  exact le_antisymm (le_of_not_gt (not_lt hj hi)) (le_of_not_gt (not_lt hi hj))

private theorem factor_lt {p q : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (hq : q ∈ (p + 1).primeFactors) : q < p := by
  obtain ⟨hqprime, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
  have hle := Nat.le_of_dvd (Nat.succ_pos p) hqdvd
  have hne : q ≠ p := by
    intro heq
    subst q
    have := Nat.dvd_sub hqdvd (dvd_refl p)
    have hone : p ∣ 1 := by simpa using this
    exact hp.ne_one (Nat.dvd_one.mp hone)
  have hne' : q ≠ p + 1 := by
    intro heq
    subst q
    rcases hqprime.eq_two_or_odd with h | h
    · have := hp.two_le
      omega
    · have hodd := (hp.eq_two_or_odd.resolve_left h₂)
      omega
  omega

private theorem has_class (p : ℕ) (hp : p.Prime) : ∃ n : ℕ+, IsOfClass n p := by
  classical
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hbase : IsOfClass 1 p
    · exact ⟨1, hbase⟩
    have hp₂ : p ≠ 2 := by
      rintro rfl
      exact hbase two_class_one
    let factors := (p + 1).primeFactors
    let rank (q : ℕ) := if hq : q ∈ factors then
      (ih q (factor_lt hp hp₂ hq) (Nat.mem_primeFactors.mp hq).1).choose else 1
    have hrank (q : ℕ) (hq : q ∈ factors) : IsOfClass (rank q) q := by
      simpa only [rank, dif_pos hq] using
        (ih q (factor_lt hp hp₂ hq) (Nat.mem_primeFactors.mp hq).1).choose_spec
    have hnonempty : factors.Nonempty := by
      by_contra h
      exact hbase (class_one.mpr (by simp [factors, Finset.not_nonempty_iff_eq_empty.mp h]))
    obtain ⟨q, hq, hmax⟩ := factors.exists_max_image rank hnonempty
    refine ⟨rank q + 1, class_succ.mpr ⟨?_, ?_, ?_⟩⟩
    · intro m hm hmp
      induction m using PNat.recOn with
      | one => exact hbase hmp
      | succ k _ =>
        obtain ⟨j, hj, hclass⟩ := (class_succ.mp hmp).2.1 q hq
        have heq := class_unique hclass (hrank q hq)
        exact (not_lt_of_ge hm) (PNat.lt_add_one_iff.mpr (heq ▸ hj))
    · exact fun a ha => ⟨rank a, hmax a ha, hrank a ha⟩
    · exact ⟨q, hq, fun m _ hm => class_unique hm (hrank q hq)⟩

private theorem exists_class_of_le (k : ℕ+) (n : ℕ+) (hn : k ≤ n)
    (p : ℕ) (hp : p.Prime) (hc : IsOfClass n p) :
    ∃ q, q.Prime ∧ IsOfClass k q := by
  induction n using PNat.recOn generalizing p with
  | one =>
    have : k = 1 := le_antisymm hn bot_le
    exact ⟨p, hp, this.symm ▸ hc⟩
  | succ n ih =>
    rcases eq_or_lt_of_le hn with heq | hlt
    · exact ⟨p, hp, heq.symm ▸ hc⟩
    obtain ⟨q, hq, htop⟩ := (class_succ.mp hc).2.2
    obtain ⟨j, hj, hclass⟩ := (class_succ.mp hc).2.1 q hq
    have hclass' : IsOfClass n q := htop j hj hclass ▸ hclass
    exact ih (PNat.lt_add_one_iff.mp hlt) q (Nat.mem_primeFactors.mp hq).1 hclass'

theorem exists_prime_of_class (r : ℕ+) : ∃ p, p.Prime ∧ IsOfClass r p := by
  suffices ∃ p > 3, p.Prime ∧ IsOfClass r p by
    obtain ⟨p, _, hp, hc⟩ := this
    exact ⟨p, hp, hc⟩
  induction r using PNat.recOn with
  | one => exact ⟨5, by decide, by decide, five_class_one⟩
  | succ r ih =>
    obtain ⟨q, hq, hqprime, hclass⟩ := ih
    have hcoprime : IsCoprime (-1 : ℤ) (q : ℤ) :=
      ⟨-1, 0, by ring⟩
    obtain ⟨p, _, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq q hqprime.ne_zero hcoprime
    have hdvd : q ∣ p + 1 := by
      have h := Int.modEq_iff_dvd.mp hmod.symm
      have heq : (p : ℤ) - (-1) = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq] at h
      exact_mod_cast h
    have hqmem : q ∈ (p + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqprime, hdvd, by omega⟩
    obtain ⟨k, hk⟩ := has_class p hp
    have hle : r + 1 ≤ k := by
      cases k using PNat.recOn with
      | one =>
        have h := class_one.mp hk hqmem
        simp at h
        omega
      | succ k =>
        obtain ⟨j, hj, hclass'⟩ := (class_succ.mp hk).2.1 q hqmem
        have heq := class_unique hclass' hclass
        exact add_le_add_left (heq ▸ hj) 1
    obtain ⟨a, ha, hac⟩ := exists_class_of_le (r + 1) k hle p hp hk
    refine ⟨a, ?_, ha, hac⟩
    have hne : r + 1 ≠ 1 := ne_of_gt (PNat.lt_add_one_iff.mpr (bot_le : 1 ≤ r))
    have h₂ : a ≠ 2 := fun h => hne (class_unique (h ▸ hac) two_class_one)
    have h₃ : a ≠ 3 := fun h => hne (class_unique (h ▸ hac) three_class_one)
    have := ha.two_le
    omega

end ErdosSwarm.Erdos1055
