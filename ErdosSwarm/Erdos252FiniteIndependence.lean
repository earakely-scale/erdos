import ErdosSwarm.Erdos252LowTriple

/-!
# Finite linear independence for the divisor series in Erdős #252

Write `S r` for the factorial series with numerator `σ r`. The prime-tuples hypothesis for
`k - 1` forms suffices for linear independence of `1, S 0, …, S k` over `ℚ`. Repeating a
form transfers the hypothesis to a smaller positive arity. We can therefore discard trailing
zero coefficients in an integer relation and apply the signed-combination theorem at its
highest nonzero coefficient. The first two exponents use the unconditional low-pair theorem.
-/

namespace ErdosSwarm.Erdos252

open Finset
open _root_.Erdos252 (erdos_252_sum)

/-- The linear prime-tuples hypothesis in the Formal Conjectures statement for Erdős #252. -/
abbrev PrimeTuples (m : ℕ) : Prop :=
  ∀ (a : Fin m → ℕ+) (b : Fin m → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}

/-- With no forms, every natural number is a simultaneous solution. -/
theorem primeTuples_zero : PrimeTuples 0 := by
  intro a b _
  simpa using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)

/-- A smaller nonempty tuple can be padded by repeating its first form. -/
theorem PrimeTuples.mono {m k : ℕ} (hp : PrimeTuples k) (hmk : m ≤ k) : PrimeTuples m := by
  cases m with
  | zero => exact primeTuples_zero
  | succ m =>
    let f (i : Fin k) : Fin (m + 1) := if h : i.val < m + 1 then ⟨i.val, h⟩ else 0
    have hf (i : Fin (m + 1)) : f (i.castLE hmk) = i := by
      simp only [f, Fin.val_castLE, dif_pos i.isLt]
    intro a b hab
    apply Set.Infinite.mono _ (hp (a ∘ f) (b ∘ f) ?_)
    · intro n hn i
      simpa only [Function.comp_apply, hf] using hn (i.castLE hmk)
    · intro p hprime
      obtain ⟨n, hn⟩ := hab p hprime
      refine ⟨n, fun hdiv => hn ?_⟩
      obtain ⟨j, -, hj⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hdiv
      exact hj.trans (dvd_prod_of_mem _ (mem_univ (f j)))

/-- Under prime `(k - 1)`-tuples, every integer combination with a nonzero coefficient
somewhere between zero and `k` is irrational. -/
theorem irrational_range_combination_of_prime_tuples {k : ℕ} (hp : PrimeTuples (k - 1))
    (c : ℕ → ℤ) (hc : ∃ r ≤ k, c r ≠ 0) :
    Irrational (∑ r ∈ range (k + 1), (c r : ℝ) * erdos_252_sum r) := by
  induction k with
  | zero =>
    obtain ⟨r, hr, h⟩ := hc
    obtain rfl : r = 0 := by omega
    simpa using irrational_zero_one_combination (c 0) 0 (Or.inl h)
  | succ k ih =>
    by_cases htop : c (k + 1) = 0
    · rw [sum_range_succ, htop, Int.cast_zero, zero_mul, add_zero]
      apply ih (hp.mono (by omega))
      obtain ⟨r, hr, h⟩ := hc
      have hr' : r ≠ k + 1 := fun e => h (e ▸ htop)
      exact ⟨r, by omega, h⟩
    · cases k with
      | zero =>
        simpa [sum_range_succ] using irrational_zero_one_combination (c 0) (c 1) (Or.inr htop)
      | succ k =>
        exact irrational_range_combination_of_pred_prime_tuples (by omega) hp c htop

/-- A single prime-tuples hypothesis suffices for rational linear independence of one and
all divisor series through exponent `k`. -/
theorem linearIndependent_one_range_of_prime_tuples {k : ℕ} (hp : PrimeTuples (k - 1)) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun i : Fin (k + 1) => erdos_252_sum i.val)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro v hv
  let c (r : ℕ) : ℤ := if h : r < k + 1 then v (Fin.succ ⟨r, h⟩) else 0
  have htail (i : Fin (k + 1)) : c i.val = v i.succ := dif_pos i.isLt
  have hsum : (v 0 : ℝ) + ∑ r ∈ range (k + 1), (c r : ℝ) * erdos_252_sum r = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    rw [Fin.sum_univ_succ] at hv
    simpa only [htail, Fin.cons_zero, Fin.cons_succ, zsmul_eq_mul, mul_one] using hv
  have hc (r : ℕ) (hr : r ≤ k) : c r = 0 := by
    by_contra h
    apply (irrational_range_combination_of_prime_tuples hp c ⟨r, hr, h⟩).ne_int (-(v 0))
    push_cast
    linarith
  have hz : ∑ r ∈ range (k + 1), (c r : ℝ) * erdos_252_sum r = 0 := by
    exact sum_eq_zero fun r hr => by simp [hc r (Nat.lt_succ_iff.mp (mem_range.mp hr))]
  apply Fin.cases
  · exact_mod_cast (by simpa [hz] using hsum : (v 0 : ℝ) = 0)
  · intro i
    exact (htail i).symm.trans (hc i (Nat.lt_succ_iff.mp i.isLt))

end ErdosSwarm.Erdos252
