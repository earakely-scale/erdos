import ErdosSwarm.Erdos30
import ErdosSwarm.Erdos530
import ErdosSwarm.Erdos530Spread

/-!
# Erdős Problem 30 lower bounds

Averaging translates of a cyclic Sidon set against an initial interval gives
a lower bound for the largest Sidon subset of that interval. With Ruzsa's set
modulo `p * (p - 1)`, this gives `h ((p - 1) ^ 2) ≥ p - 1` for every prime `p`, and with
Bertrand's postulate, `N ≤ 2 * h N * (h N + 1)` for every `N`.
Primes in every sufficiently large relative interval would give Singer's lower bound
`h N ≥ (1 - ε) * √N` for all sufficiently large `N`.
-/

namespace ErdosSwarm.Erdos30

open Finset ErdosSwarm.Erdos530

/-- A cyclic Sidon set modulo `m` meets some translate of an interval of length
`min N m` in at least the average number of points. Positive representatives
lift that intersection to a Sidon subset of `[1, N]`. -/
theorem min_mul_card_le_mul_h_of_isSidon (N : ℕ) {m : ℕ} [NeZero m]
    (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m))) :
    min N m * S.card ≤ m * _root_.Erdos30.h N := by
  classical
  let residue (j : ℕ) : ZMod m := (j : ZMod m) + 1
  let repr (x : ZMod m) : ℕ := (x - 1).val + 1
  have hsection (x : ZMod m) : (repr x : ZMod m) = x := by simp [repr]
  have hrepr {j : ℕ} (hj : j < min N m) : repr (residue j) = j + 1 := by
    simp [repr, residue, ZMod.val_natCast, Nat.mod_eq_of_lt (hj.trans_le (min_le_right N m))]
  let I := (range (min N m)).image residue
  have hI : I.card = min N m := by
    have hinj : Set.InjOn residue (range (min N m) : Set ℕ) := by
      intro a ha b hb hab
      have heq := congrArg repr hab
      rwa [hrepr (mem_range.mp ha), hrepr (mem_range.mp hb), Nat.add_right_cancel_iff] at heq
    exact (card_image_of_injOn hinj).trans (card_range _)
  obtain ⟨t, havg⟩ := exists_card_mul_card_le_card_mul_card_filter_sub_mem I S
  let V := I.filter fun x => x - t ∈ S
  have hV : IsSidon (V : Set (ZMod m)) := by
    apply Set.IsSidon.subset (isSidon_image_add_left t hS)
    intro x hx
    exact ⟨x - t, (mem_filter.mp hx).2, add_sub_cancel t x⟩
  have hsidon : IsSidon (V.image repr : Set ℕ) := by
    rw [coe_image]
    exact isSidon_image_of_section (Nat.castAddMonoidHom (ZMod m)) repr
      (fun x _ => hsection x) hV
  have hinterval : V.image repr ⊆ Icc 1 N := by
    rintro _ hx
    obtain ⟨x, hxV, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_filter.mp (show x ∈ V from hxV)).1
    have hj' := mem_range.mp hj
    rw [hrepr hj', mem_Icc]
    exact ⟨by omega, Nat.succ_le_of_lt (hj'.trans_le (min_le_left N m))⟩
  have hinj : Function.Injective repr := Function.LeftInverse.injective hsection
  have hcard := card_le_h hsidon hinterval
  rw [card_image_of_injective _ hinj] at hcard
  rw [ZMod.card, hI] at havg
  exact havg.trans (Nat.mul_le_mul_left m hcard)

/-- Averaging Ruzsa's set of density `1 / p` over intervals of length at most `p * (p - 1)`
gives an interval lower bound for every prime `p`. -/
theorem min_le_prime_mul_h (p : ℕ) (hp : p.Prime) (N : ℕ) :
    min N (p * (p - 1)) ≤ p * _root_.Erdos30.h N := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos := Nat.sub_pos_of_lt hp.one_lt
  have : NeZero (p * (p - 1)) := ⟨(Nat.mul_pos hp.pos hpos).ne'⟩
  obtain ⟨S, hcard, hS⟩ := exists_ruzsa_sidon (p := p)
  have hbound := min_mul_card_le_mul_h_of_isSidon N S hS
  rw [hcard, mul_right_comm p (p - 1) (_root_.Erdos30.h N)] at hbound
  exact Nat.le_of_mul_le_mul_right hbound hpos

/-- The interval of length `(p - 1) ^ 2` contains a Sidon set of at least `p - 1` elements. -/
theorem pred_prime_le_h_sq (p : ℕ) (hp : p.Prime) :
    p - 1 ≤ _root_.Erdos30.h ((p - 1) ^ 2) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  simp only [Nat.succ_sub_one]
  have hbound := min_le_prime_mul_h (q + 1) hp (q ^ 2)
  rw [Nat.succ_sub_one, min_eq_left (by
    rw [sq]
    exact Nat.mul_le_mul_right q (Nat.le_succ q))] at hbound
  by_contra! hlt
  -- If h + 1 ≤ q, then (q + 1) * h ≤ q² - 1, contradicting the interval bound.
  have hstep := Nat.mul_le_mul_left (q + 1) (Nat.succ_le_of_lt hlt)
  nlinarith only [hbound, hstep]

/-- The lower bound `p - 1 ≤ h N` for prime `p` holds for every `N ≥ (p - 1) ^ 2`. -/
theorem pred_prime_le_h_of_sq_le (p N : ℕ) (hp : p.Prime) (hN : (p - 1) ^ 2 ≤ N) :
    p - 1 ≤ _root_.Erdos30.h N :=
  (pred_prime_le_h_sq p hp).trans (h_mono hN)

/-- For every `N`, a prime `p` from Bertrand's postulate in `(h N + 1, 2 * (h N + 1)]` gives
`N ≤ p * h N`, hence `N ≤ 2 * h N * (h N + 1)`. -/
theorem le_two_mul_h_mul_succ (N : ℕ) :
    N ≤ 2 * _root_.Erdos30.h N * (_root_.Erdos30.h N + 1) := by
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (_root_.Erdos30.h N + 1) (Nat.succ_ne_zero _)
  have hbound := min_le_prime_mul_h p hp N
  have hpH : p * _root_.Erdos30.h N < p * (p - 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  have hN : N ≤ p * _root_.Erdos30.h N := by
    rcases le_total N (p * (p - 1)) with h | h
    · rwa [min_eq_left h] at hbound
    · rw [min_eq_right h] at hbound
      omega
  calc N ≤ p * _root_.Erdos30.h N := hN
    _ ≤ (2 * (_root_.Erdos30.h N + 1)) * _root_.Erdos30.h N := Nat.mul_le_mul_right _ hle
    _ = 2 * _root_.Erdos30.h N * (_root_.Erdos30.h N + 1) := by ring

/-- Real form of `le_two_mul_h_mul_succ`: `h N ≥ (√(2N + 1) - 1) / 2` for every `N`. -/
theorem sqrt_two_mul_add_one_le_h (N : ℕ) :
    (Real.sqrt (2 * N + 1) - 1) / 2 ≤ (_root_.Erdos30.h N : ℝ) := by
  have hN : (N : ℝ) ≤ 2 * _root_.Erdos30.h N * (_root_.Erdos30.h N + 1) := by
    exact_mod_cast le_two_mul_h_mul_succ N
  have hH : (0 : ℝ) ≤ _root_.Erdos30.h N := Nat.cast_nonneg _
  have hsq : Real.sqrt (2 * N + 1) ≤ 2 * _root_.Erdos30.h N + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  linarith

open Filter in
/-- Primes in all sufficiently large intervals `[(1 - δ) * x, x]` for each `δ > 0`
give Singer's asymptotic lower bound for the largest Sidon subset of `[1, N]`. -/
theorem singer_of_relative_prime_intervals
    (hprimes : ∀ δ > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ (1 - δ) * x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x) :
    type_of% @_root_.Erdos30.erdos_30.variants.singer := by
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hround : ∀ᶠ N : ℕ in atTop, 1 ≤ (ε / 2) * Real.sqrt N :=
    (hsqrt.const_mul_atTop hhalf).eventually_ge_atTop 1
  filter_upwards [hsqrt.eventually (hprimes (ε / 2) hhalf), hround] with N hprime hlarge
  obtain ⟨p, hp, hlower, hupper⟩ := hprime
  have hpsq : p ^ 2 ≤ N := by
    exact_mod_cast (Real.le_sqrt (Nat.cast_nonneg p) (Nat.cast_nonneg N)).mp hupper
  have hsq : (p - 1) ^ 2 ≤ N := (Nat.pow_le_pow_left (Nat.sub_le p 1) 2).trans hpsq
  calc
    (1 - ε) * Real.sqrt N ≤ ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      linarith only [hlower, hlarge]
    _ ≤ (_root_.Erdos30.h N : ℝ) := by
      exact_mod_cast (pred_prime_le_h_sq p hp).trans (h_mono hsq)

/-- The largest Sidon subset of `[1, N]` has at least `Nat.sqrt (N / 2)` elements. -/
theorem sqrt_div_two_le_h (N : ℕ) : Nat.sqrt (N / 2) ≤ _root_.Erdos30.h N := by
  apply Nat.lt_succ_iff.mp
  apply Nat.sqrt_lt.mpr
  calc
    N / 2 ≤ _root_.Erdos30.h N * (_root_.Erdos30.h N + 1) :=
      Nat.div_le_of_le_mul (by simpa only [Nat.mul_assoc] using le_two_mul_h_mul_succ N)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)

open Filter in
/-- The maximum size of a Sidon subset of `[1, N]` tends to infinity as `N` grows. -/
theorem tendsto_h_atTop : Tendsto _root_.Erdos30.h atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ⟨b ^ 2 * 2, fun N hN => ?_⟩
  have hsq : b ^ 2 ≤ N / 2 := (Nat.le_div_iff_mul_le (by decide)).2 hN
  exact (Nat.le_sqrt'.2 hsq).trans (sqrt_div_two_le_h N)

end ErdosSwarm.Erdos30
