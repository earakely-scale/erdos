import FormalConjectures.ErdosProblems.«990»

/-!
# Erdős Problem 990: Descartes-extremal sparse polynomials

For a finite exponent set `s ⊆ ℕ` and `t ≠ 0` in a field of characteristic zero,
`extremal s t = ∑ i ∈ s, w_i t⁻ⁱ Xⁱ` has support exactly `s` and a root at `t` of
multiplicity exactly `#s - 1` (`rootMultiplicity_extremal`). The weights are the Lagrange nodal
weights `w_i = ∏_{j ∈ s, j ≠ i} (i - j)⁻¹`. The `k`-th derivative at `t` equals
`t⁻ᵏ ∑_{i ∈ s} w_i (i)_k`, where `(i)_k` is the falling factorial. This is a divided
difference of the degree-`k` polynomial `descPochhammer k`
(`sum_nodalWeight_mul_eval`, via `Lagrange.eq_interpolate`). So it is `0` for
`k < #s - 1` and `1` for `k = #s - 1`.

`erdos_990_of_counterexample` shows that FC's main statement `Erdos990.erdos_990` follows from
`Erdos990.erdos_990.variants.counterexample`. Take `α = β = 0`. A positive root of
multiplicity `n - 1` puts `n - 1` roots at argument `0` (`le_rootArgCount_zero`). The bound
`C √(n log M)` with `M < 3` grows only like `√n`, so `n = m²` with `m ≥ 2 max C 0 + 2` breaks it.

The variant itself (some `s`, `t` with `M < 3`) is not proved here.
-/

namespace ErdosSwarm.Erdos990

open Polynomial Finset Lagrange

section DividedDifference

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

/-- Divided differences: for distinct nodes and `deg p < #s`,
`∑ i ∈ s, w_i * p (v i) = p.coeff (#s - 1)` where `w` is the nodal weight. -/
theorem sum_nodalWeight_mul_eval {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s) {p : F[X]}
    (hp : p.degree < #s) :
    ∑ i ∈ s, nodalWeight s v i * p.eval (v i) = p.coeff (#s - 1) := by
  conv_rhs => rw [eq_interpolate hvs hp]
  rw [interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C, finsetSum_coeff]
  refine sum_congr rfl fun i hi => ?_
  rw [← nodal_erase_eq_nodal_div hi, mul_comm (C _ * _), ← mul_assoc, ← C_mul, coeff_C_mul]
  have hd : (nodal (s.erase i) v).natDegree = #s - 1 := by
    rw [natDegree_nodal, card_erase_of_mem hi]
  rw [← hd, (nodal_monic (s := s.erase i) (v := v)).coeff_natDegree, mul_one, mul_comm]

end DividedDifference

section Extremal

variable {F : Type*} [Field F]

/-- The nodal weights of the exponent set `s ⊆ ℕ`, viewed in `F`. -/
noncomputable def wt (s : Finset ℕ) (i : ℕ) : F := nodalWeight s (fun j : ℕ => (j : F)) i

/-- The sparse polynomial with exponent set `s` and an `(#s - 1)`-fold root at `t`:
`∑ i ∈ s, wt s i * t⁻¹ ^ i * X ^ i`. -/
noncomputable def extremal (s : Finset ℕ) (t : F) : F[X] :=
  ∑ i ∈ s, C (wt s i * t⁻¹ ^ i) * X ^ i

theorem coeff_extremal (s : Finset ℕ) (t : F) (m : ℕ) :
    (extremal s t).coeff m = if m ∈ s then wt s m * t⁻¹ ^ m else 0 := by
  simp only [extremal, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [sum_eq_single m (fun b _ hb => by rw [if_neg (Ne.symm hb), mul_zero])
      (fun hm => absurd h hm), if_pos rfl, mul_one]
  · exact sum_eq_zero fun b hb => by
      rw [if_neg (fun e : m = b => h (e ▸ hb)), mul_zero]

theorem eval_iterate_derivative_extremal (s : Finset ℕ) {t : F} (ht : t ≠ 0) (k : ℕ) :
    (derivative^[k] (extremal s t)).eval t =
      t⁻¹ ^ k * ∑ i ∈ s, wt s i * (descPochhammer F k).eval (i : F) := by
  simp only [extremal, iterate_derivative_sum, iterate_derivative_C_mul,
    iterate_derivative_X_pow_eq_C_mul, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    mul_sum, descPochhammer_eval_eq_descFactorial]
  refine sum_congr rfl fun i _ => ?_
  rcases le_or_gt k i with h | h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add, inv_pow, inv_pow]
    field_simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

variable [CharZero F]

theorem wt_ne_zero {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) : (wt s i : F) ≠ 0 :=
  nodalWeight_ne_zero (fun _ _ _ _ h => Nat.cast_injective h) hi

theorem sum_wt_descPochhammer (s : Finset ℕ) {k : ℕ} (hk : k < #s) :
    ∑ i ∈ s, (wt s i : F) * (descPochhammer F k).eval (i : F) =
      if k + 1 = #s then 1 else 0 := by
  have hdeg : (descPochhammer F k).degree < #s := by
    rw [degree_eq_natDegree (monic_descPochhammer F k).ne_zero, descPochhammer_natDegree]
    exact_mod_cast hk
  rw [show (∑ i ∈ s, (wt s i : F) * (descPochhammer F k).eval (i : F)) =
      ∑ i ∈ s, nodalWeight s (fun j : ℕ => (j : F)) i *
        (descPochhammer F k).eval ((fun j : ℕ => (j : F)) i) from rfl,
    sum_nodalWeight_mul_eval (fun _ _ _ _ h => Nat.cast_injective h) hdeg]
  split_ifs with h
  · have := (monic_descPochhammer F k).coeff_natDegree
    rw [descPochhammer_natDegree] at this
    rw [← h, Nat.add_sub_cancel, this]
  · apply coeff_eq_zero_of_natDegree_lt
    rw [descPochhammer_natDegree]; omega

theorem support_extremal (s : Finset ℕ) {t : F} (ht : t ≠ 0) : (extremal s t).support = s := by
  ext m
  rw [mem_support_iff, coeff_extremal]
  split_ifs with h
  · simpa [h] using mul_ne_zero (wt_ne_zero h) (pow_ne_zero m (inv_ne_zero ht))
  · simp [h]

theorem extremal_ne_zero {s : Finset ℕ} (hs : s.Nonempty) {t : F} (ht : t ≠ 0) :
    extremal s t ≠ 0 := by
  intro h
  have := support_extremal s ht
  rw [h, support_zero] at this
  exact hs.ne_empty this.symm

/-- The extremal polynomial has a root of multiplicity exactly `#s - 1` at `t`. -/
theorem rootMultiplicity_extremal {s : Finset ℕ} (hs : s.Nonempty) {t : F} (ht : t ≠ 0) :
    (extremal s t).rootMultiplicity t = #s - 1 := by
  have h0 := extremal_ne_zero hs ht
  have hpos : 0 < #s := card_pos.mpr hs
  have hroot : ∀ k, k + 1 < #s → (derivative^[k] (extremal s t)).IsRoot t := by
    intro k hk
    rw [IsRoot.def, eval_iterate_derivative_extremal s ht, sum_wt_descPochhammer s (by omega),
      if_neg (by omega), mul_zero]
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have := ((lt_rootMultiplicity_iff_isRoot_iterate_derivative h0).1 hlt) (#s - 1) le_rfl
    rw [IsRoot.def, eval_iterate_derivative_extremal s ht, sum_wt_descPochhammer s (by omega),
      if_pos (by omega), mul_one] at this
    exact pow_ne_zero _ (inv_ne_zero ht) this
  · rcases Nat.lt_or_ge (#s) 2 with h1 | h2
    · omega
    · have : #s - 2 < (extremal s t).rootMultiplicity t :=
        (lt_rootMultiplicity_iff_isRoot_iterate_derivative h0).2 fun m hm => hroot m (by omega)
      omega

end Extremal

section Main

/-- A root `x > 0` of multiplicity `m` puts `m` roots at argument `0`. -/
theorem le_rootArgCount_zero (f : ℂ[X]) {x : ℝ} (hx : 0 < x) :
    f.rootMultiplicity (x : ℂ) ≤ Erdos990.rootArgCount f (Set.Icc 0 0) := by
  classical
  unfold Erdos990.rootArgCount
  rw [← count_roots, Multiset.count_eq_card_filter_eq]
  calc Multiset.card (f.roots.filter ((x : ℂ) = ·))
      ≤ Multiset.card (f.roots.filter fun z => (if Complex.arg z < 0 then Complex.arg z + 2 * Real.pi
          else Complex.arg z) ∈ Set.Icc (0 : ℝ) 0) := by
        refine Multiset.card_le_card (Multiset.monotone_filter_right _ ?_)
        rintro z rfl
        simp [Complex.arg_ofReal_of_nonneg hx.le]
    _ = _ := by convert (Multiset.countP_eq_card_filter _ f.roots).symm

/-- FC's main statement follows from the counterexample variant: take `α = β = 0`. -/
theorem erdos_990_of_counterexample
    (h : type_of% @_root_.Erdos990.erdos_990.variants.counterexample) :
    type_of% @_root_.Erdos990.erdos_990 := by
  rintro ⟨C, hC⟩
  set A : ℝ := max C 0 * 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set m : ℕ := ⌈A⌉₊ + 2 with hm
  have hmA : A + 2 ≤ m := by
    have := Nat.le_ceil A
    rw [hm]; push_cast; linarith
  obtain ⟨f, h0, hcard, hM, x, hx, hmul⟩ := h (m ^ 2) (by
    have : 1 ≤ m := by omega
    nlinarith)
  have key := hC f h0 0 0 le_rfl le_rfl (by positivity)
  have hcount : ((m ^ 2 - 1 : ℕ) : ℝ) ≤ (Erdos990.rootArgCount f (Set.Icc 0 0) : ℝ) := by
    exact_mod_cast hmul ▸ le_rootArgCount_zero f hx
  have hm1 : 1 ≤ m := by omega
  have hsub : ((m ^ 2 - 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  simp only [sub_self, zero_div, zero_mul, sub_zero] at key
  rw [abs_of_nonneg (by positivity), hcard] at key
  -- log (M f) ≤ 2
  have hM0 : 0 ≤ Erdos990.M f := by unfold Erdos990.M; positivity
  have hlog : Real.log (Erdos990.M f) ≤ 2 := by
    rcases hM0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]; norm_num
    · linarith [Real.log_le_sub_one_of_pos h]
  have hsqrt : Real.sqrt (((m ^ 2 : ℕ) : ℝ) * Real.log (Erdos990.M f)) ≤ 2 * m := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    nlinarith [sq_nonneg (m : ℝ)]
  have hCle : C * Real.sqrt (((m ^ 2 : ℕ) : ℝ) * Real.log (Erdos990.M f)) ≤ A * m := by
    calc C * _ ≤ max C 0 * Real.sqrt (((m ^ 2 : ℕ) : ℝ) * Real.log (Erdos990.M f)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max C 0 * (2 * m) := mul_le_mul_of_nonneg_left hsqrt (le_max_right _ _)
      _ = A * m := by rw [hA]; ring
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  nlinarith [hcount, key, hCle, hsub, hmA]

end Main

end ErdosSwarm.Erdos990
