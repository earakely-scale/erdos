import FormalConjectures.ErdosProblems.«538»

/-!
# Erdős Problem 538: the upper half of `matching_order`

We prove the first conjunct of `Erdos538.erdos_538.matching_order`: if `A ⊆ {1, …, N}` and
every `m` has at most `r` representations `m = p a` with `p` prime and `a ∈ A`, then
`log log (N + 1) · ∑_{a ∈ A} 1/a ≤ 2 r (1 + log (N²))`.

This is Erdős's observation. The pairs `(p, a)` with `p ≤ N` prime and `a ∈ A` have products
`p a ≤ N²`, and each product comes from at most `r` pairs. So
`(∑_{a ∈ A} 1/a) (∑_{p ≤ N} 1/p) ≤ r · H(N²) ≤ r (1 + log N²)` (`mass_mul_primeSum_le`).
The prime sum is at least `½ log log (N + 1)` (`log_log_le_two_mul_primeSum`). Every
`n ≤ N` is `(N+1)`-smooth, so the Euler product over smooth numbers gives
`log (N + 1) ≤ H(N) ≤ ∏_{p ≤ N} (1 - 1/p)⁻¹`. Each factor satisfies
`(1 - x)⁻¹ ≤ 1 + 2x ≤ exp (2x)` for `x ≤ ½`.

The second conjunct (a construction reaching the same order) is not proved here.
`matching_order_iff_construction` shows that FC's statement is equivalent to it.
-/

namespace ErdosSwarm.Erdos538

open _root_.Erdos538 Finset

/-- `n ↦ 1/n` as a monoid hom `ℕ →* ℝ` (it sends `0` to `0`). -/
noncomputable def recipHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by push_cast; exact mul_inv _ _

/-- The harmonic sum up to `N` is at most the Euler product over the primes `p ≤ N`. -/
theorem sum_inv_le_prod_primesBelow (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ ≤ ∏ p ∈ (N + 1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hlt : ∀ {p : ℕ}, p.Prime → ‖recipHom p‖ < 1 := by
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    simp only [recipHom, MonoidHom.coe_mk, OneHom.coe_mk, norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ h1
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    hlt (N + 1)).2
  have hle := sum_le_hasSum ((Icc 1 N).subtype (· ∈ (N + 1).smoothNumbers))
    (fun i _ => by simp [recipHom]) hs
  rw [Finset.sum_subtype_eq_sum_filter] at hle
  have hfilt : (Icc 1 N).filter (· ∈ (N + 1).smoothNumbers) = Icc 1 N := by
    refine Finset.filter_true_of_mem fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
  rw [hfilt] at hle
  simpa [recipHom] using hle

/-- `(1 - x)⁻¹ ≤ exp (2 x)` for `0 ≤ x ≤ 1/2`. -/
theorem inv_one_sub_le_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hpos : 0 < 1 - x := by linarith
  calc (1 - x)⁻¹ ≤ 2 * x + 1 := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith
    _ ≤ Real.exp (2 * x) := Real.add_one_le_exp _

/-- Mertens-type lower bound: `log log (N + 1) ≤ 2 ∑_{p ≤ N} 1/p`. -/
theorem log_log_le_two_mul_primeSum {N : ℕ} (hN : 1 ≤ N) :
    Real.log (Real.log (N + 1)) ≤ 2 * ∑ p ∈ (N + 1).primesBelow, (p : ℝ)⁻¹ := by
  have hH : Real.log (N + 1) ≤ ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ := by
    have h := log_add_one_le_harmonic N
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  have hP : ∏ p ∈ (N + 1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ ≤
      Real.exp (2 * ∑ p ∈ (N + 1).primesBelow, (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hp' := (Nat.prime_of_mem_primesBelow hp).two_le
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
      exact inv_nonneg.2 (by linarith)
    · have hp' := (Nat.prime_of_mem_primesBelow hp).two_le
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'
      refine inv_one_sub_le_exp (by positivity) ?_
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
  have hlog0 : 0 < Real.log (N + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc Real.log (Real.log (N + 1))
      ≤ Real.log (Real.exp (2 * ∑ p ∈ (N + 1).primesBelow, (p : ℝ)⁻¹)) :=
        Real.log_le_log hlog0 ((hH.trans (sum_inv_le_prod_primesBelow N)).trans hP)
    _ = 2 * ∑ p ∈ (N + 1).primesBelow, (p : ℝ)⁻¹ := Real.log_exp _

/-- Erdős's double count: `(∑_{a ∈ A} 1/a) (∑_{p ≤ N} 1/p) ≤ r · ∑_{m ≤ N²} 1/m`. -/
theorem mass_mul_primeSum_le {r N : ℕ} {A : Finset ℕ} (hA : Admissible r N A) :
    (reciprocalMass A : ℝ) * ∑ p ∈ (N + 1).primesBelow, (p : ℝ)⁻¹ ≤
      r * ∑ m ∈ Icc 1 (N * N), (m : ℝ)⁻¹ := by
  have hmass : (reciprocalMass A : ℝ) = ∑ a ∈ A, (a : ℝ)⁻¹ := by
    simp [reciprocalMass]
  rw [hmass, Finset.sum_mul_sum, ← Finset.sum_product']
  -- group the pairs `(a, p)` by the product `p * a`
  have hmaps : ∀ x ∈ A ×ˢ (N + 1).primesBelow, x.2 * x.1 ∈ Icc 1 (N * N) := by
    intro x hx
    rw [Finset.mem_product] at hx
    have ha := hA.1 x.1 hx.1
    have hp := Nat.prime_of_mem_primesBelow hx.2
    have hpN : x.2 < N + 1 := Nat.lt_of_mem_primesBelow hx.2
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.mul_pos hp.pos ha.1
    · exact Nat.mul_le_mul (by omega) ha.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hfib : ∀ x ∈ (A ×ˢ (N + 1).primesBelow).filter (fun x => x.2 * x.1 = m),
      (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ = (m : ℝ)⁻¹ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [← hx.2]
    push_cast
    rw [mul_inv, mul_comm]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hcard : ((A ×ˢ (N + 1).primesBelow).filter (fun x => x.2 * x.1 = m)).card ≤
      (representations A m).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.2, x.1)) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hx
      simp only [representations, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
        Finset.mem_range]
      have hp := Nat.prime_of_mem_primesBelow hx.1.2
      have ha := hA.1 x.1 hx.1.1
      refine ⟨⟨?_, hx.1.1⟩, hp, hx.2.symm⟩
      rw [← hx.2]
      have : x.2 ≤ x.2 * x.1 := Nat.le_mul_of_pos_right _ ha.1
      omega
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.2 hxy.1
  exact_mod_cast hcard.trans (hA.2 m)

/-- **Upper half of `erdos_538.matching_order`**: for every admissible `A`,
`log log (N + 1) · ∑_{a ∈ A} 1/a ≤ 2 r (1 + log (N²))`. -/
theorem matching_order_upper (r N : ℕ) (hN : 1 ≤ N) :
    ∀ A : Finset ℕ, Admissible r N A →
      Real.log (Real.log (N + 1)) * (reciprocalMass A : ℝ) ≤
        2 * r * (1 + Real.log (N * N)) := by
  intro A hA
  have hmass0 : (0 : ℝ) ≤ (reciprocalMass A : ℝ) := by
    simp only [reciprocalMass, Rat.cast_sum]
    exact Finset.sum_nonneg fun a _ => by positivity
  have hH : ∑ m ∈ Icc 1 (N * N), (m : ℝ)⁻¹ ≤ 1 + Real.log (N * N) := by
    have h := harmonic_le_one_add_log (N * N)
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  have h1 := mass_mul_primeSum_le hA
  have h2 := log_log_le_two_mul_primeSum hN
  calc Real.log (Real.log (N + 1)) * (reciprocalMass A : ℝ)
      ≤ (2 * ∑ p ∈ (N + 1).primesBelow, (p : ℝ)⁻¹) * (reciprocalMass A : ℝ) :=
        mul_le_mul_of_nonneg_right h2 hmass0
    _ = 2 * ((reciprocalMass A : ℝ) * ∑ p ∈ (N + 1).primesBelow, (p : ℝ)⁻¹) := by ring
    _ ≤ 2 * (r * ∑ m ∈ Icc 1 (N * N), (m : ℝ)⁻¹) := by linarith
    _ ≤ 2 * (r * (1 + Real.log (N * N))) := by
        have : (0 : ℝ) ≤ r := by positivity
        nlinarith
    _ = 2 * r * (1 + Real.log (N * N)) := by ring

/-- With the upper half proved, FC's `erdos_538.matching_order` is equivalent to its
construction half. -/
theorem matching_order_iff_construction :
    type_of% @_root_.Erdos538.erdos_538.matching_order ↔
      ∀ r N : ℕ, 2 ≤ r → 2 ≤ N → ∃ A : Finset ℕ, Admissible r N A ∧
        Real.log (N + 1) ≤
          4 + (8192 * (Nat.log 2 (Nat.log 2 N) + 1) : ℝ) * (reciprocalMass A : ℝ) :=
  ⟨fun h r N hr hN => (h r N hr hN).2,
    fun h r N hr hN => ⟨matching_order_upper r N (by omega), h r N hr hN⟩⟩

end ErdosSwarm.Erdos538
