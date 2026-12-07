import ErdosSwarm.Erdos252Cubic
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# From the Schinzel hypothesis in Erdős #252 to prime tuples

Formal Conjectures' `erdos_252.variants.schinzel` counts integer inputs. Its
`prime_tuples` variant asks for natural inputs. For forms `aᵢ n + bᵢ`, put `cᵢ = aᵢ + bᵢ`,
`C = ∏ cᵢ` and `d = 2C − 1`. Use the two forms `aᵢ X + cᵢ` and `d aᵢ X − cᵢ`.
A prime not dividing `C` is avoided at zero. Modulo a prime dividing `C` the
two forms are negatives of one another, so the original admissibility suffices.

A simultaneous prime value at `x ≥ 0` gives the natural input `x + 1` via
the first forms. At `x < 0`, the absolute values of the second forms give
the input `d |x| + 1`. These inputs are unbounded as the integer solutions
leave finite intervals.
-/

namespace ErdosSwarm.Erdos252

open Polynomial

private noncomputable def linearForm (a b : ℤ) : ℤ[X] := C a * X + C b

private theorem eval_linearForm (a b x : ℤ) :
    (linearForm a b).eval x = a * x + b := by simp [linearForm]

/-- A fixed prime divisor of both coefficients would divide every value. -/
private theorem bunyakovsky_linearForm {a b : ℤ} (ha : 0 < a)
    (h : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ∣ (linearForm a b).eval (n : ℤ)) :
    BunyakovskyCondition (linearForm a b) := by
  have cop : a.natAbs.Coprime b.natAbs := by
    by_contra hn
    obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    obtain ⟨n, hn⟩ := h p hp
    apply hn
    rw [eval_linearForm]
    exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hpa) _) (Int.natCast_dvd.mpr hpb)
  exact ⟨(degree_linear ha.ne').ge, irreducible_C_mul_X_add_C ha.ne'
    (Int.isCoprime_iff_nat_coprime.mpr cop).isRelPrime,
    (leadingCoeff_linear ha.ne').symm ▸ ha⟩

variable (hs : ∀ (fs : Finset (Polynomial ℤ)),
  (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
  Infinite ↑{n | ∀ f ∈ fs, Prime (Polynomial.eval (↑n) f).natAbs})
include hs

/-- Schinzel's polynomial hypothesis in FC #252 implies its prime-tuples
hypothesis for every number of positive-slope linear forms. -/
theorem prime_tuples_of_schinzel {k : ℕ} (a : Fin k → ℕ+) (b : Fin k → ℕ)
    (hab : ∀ p, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) :
    Set.Infinite {n | ∀ i : Fin k, (a i * n + b i).Prime} := by
  classical
  let c (i : Fin k) : ℕ := a i + b i
  let M := ∏ i, c i
  let d := 2 * M - 1
  have hM : 0 < M := Finset.prod_pos fun i _ => Nat.add_pos_left (a i).pos _
  have hd : 0 < d := by dsimp [d]; omega
  have hscale : (d : ℤ) + 1 = 2 * M := by dsimp [d]; omega
  let F (i : Fin k) := linearForm (a i : ℕ) (c i)
  let G (i : Fin k) := linearForm ((d : ℤ) * (a i : ℕ)) (-(c i : ℤ))
  let fs := Finset.univ.image F ∪ Finset.univ.image G
  have mem_forms {f : ℤ[X]} : f ∈ fs ↔ (∃ i, F i = f) ∨ (∃ i, G i = f) := by simp [fs]
  have hsch : SchinzelCondition fs := by
    intro p hp
    by_cases hpM : p ∣ M
    · obtain ⟨n, hn⟩ := hab p hp
      let x := n + p - 1
      have hx : (x : ℤ) + 1 = n + (p : ℤ) := by
        have := hp.pos
        dsimp [x]
        omega
      have hF (i : Fin k) : ¬ (p : ℤ) ∣ (F i).eval (x : ℤ) := by
        have he : (F i).eval (x : ℤ) = ((a i * n + b i : ℕ) : ℤ) + p * (a i : ℤ) := by
          simp only [F, eval_linearForm, c, Nat.cast_add, Nat.cast_mul]
          linear_combination (a i : ℤ) * hx
        intro h
        rw [he] at h
        exact hn ((Int.natCast_dvd_natCast.mp ((dvd_add_left (dvd_mul_right _ _)).mp h)).trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
      refine ⟨x, fun f hf => ?_⟩
      rcases mem_forms.mp hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hF i
      · have he : (G i).eval (x : ℤ) =
            (M : ℤ) * (2 * (a i : ℤ) * x) - (F i).eval (x : ℤ) := by
          simp only [F, G, eval_linearForm]
          linear_combination (a i : ℤ) * (x : ℤ) * hscale
        have hM' : (p : ℤ) ∣ M := Int.natCast_dvd_natCast.mpr hpM
        rw [he, dvd_sub_right (dvd_mul_of_dvd_left hM' _)]
        exact hF i
    · have hc (i : Fin k) : ¬ (p : ℤ) ∣ (c i : ℤ) := fun h =>
        hpM ((Int.natCast_dvd_natCast.mp h).trans (Finset.dvd_prod_of_mem c (Finset.mem_univ i)))
      refine ⟨0, fun f hf => ?_⟩
      rcases mem_forms.mp hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simpa only [F, eval_linearForm, Nat.cast_zero, mul_zero, zero_add] using hc i
      · simpa only [G, eval_linearForm, Nat.cast_zero, mul_zero, zero_add, dvd_neg] using hc i
  have hB (f : ℤ[X]) (hf : f ∈ fs) : BunyakovskyCondition f := by
    have hlocal (p : ℕ) (hp : p.Prime) : ∃ n : ℕ, ¬ (p : ℤ) ∣ f.eval (n : ℤ) := by
      obtain ⟨n, hn⟩ := hsch p hp
      exact ⟨n, hn f hf⟩
    rcases mem_forms.mp hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact bunyakovsky_linearForm (by exact_mod_cast (a i).pos) hlocal
    · apply bunyakovsky_linearForm _ hlocal
      exact mul_pos (by exact_mod_cast hd) (by exact_mod_cast (a i).pos)
  have hinf := Set.infinite_coe_iff.mp (hs fs hB hsch)
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨z, hz, hout⟩ := hinf.exists_notMem_finset (Finset.Icc (-(N : ℤ)) (N : ℤ))
  rw [Finset.mem_Icc] at hout
  cases z with
  | ofNat t =>
    simp only [Int.ofNat_eq_natCast] at hz hout
    refine ⟨t + 1, fun i => ?_, by omega⟩
    have h := hz (F i) (mem_forms.mpr (Or.inl ⟨i, rfl⟩))
    have he : (F i).eval (t : ℤ) = ((a i * (t + 1) + b i : ℕ) : ℤ) := by
      simp [F, eval_linearForm, c, mul_add, add_assoc]
    rw [he, Int.natAbs_natCast] at h
    exact h.nat_prime
  | negSucc t =>
    refine ⟨d * (t + 1) + 1, fun i => ?_, ?_⟩
    · have h := hz (G i) (mem_forms.mpr (Or.inr ⟨i, rfl⟩))
      have he : (G i).eval (Int.negSucc t) = -((a i * (d * (t + 1) + 1) + b i : ℕ) : ℤ) := by
        simp only [G, eval_linearForm, c, Int.negSucc_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        ring
      rw [he, Int.natAbs_neg, Int.natAbs_natCast] at h
      exact h.nat_prime
    · have := Nat.le_mul_of_pos_left (t + 1) hd
      omega

/-- The two-form case yields the cubic irrationality criterion under Schinzel's hypothesis. -/
theorem k_eq_three_of_schinzel : type_of% @_root_.Erdos252.erdos_252.variants.k_eq_three :=
  k_eq_three_of_prime_tuples (prime_tuples_of_schinzel hs)

end ErdosSwarm.Erdos252
