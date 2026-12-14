import FormalConjectures.ErdosProblems.«409»

/-!
# Erdős Problem 409, σ variant, for `n ≤ 10000`

Formal Conjectures asks (`erdos_409.variants.sigma_termination`, research open) whether the
iteration `n ↦ σ(n) - 1` reaches a prime from every `n > 1`. This file proves it for
`1 < n ≤ 10000`, in both FC wordings:
* `sigma_termination_le_10000`: `erdos_409.variants.sigma_termination` with `n ≤ 10000` added;
* `sigma_prime_termination_le_10000`: `erdos_409.variants.sigma_prime_termination` with
  `n ≤ 10000` added.

Method:
* `sigma_eq`: `σ 1 n = sq n 1 n`, a divisor sum over `x` with `x² ≤ n` that pairs `x` with
  `n / x` (`sum_g`, via `Nat.sum_div_divisors`; `sq_eq`).
* `prime_of_isP`: trial division up to `√n` (`Nat.prime_def_le_sqrt`).
* `reaches f v`: a prime appears among the first `f` terms of `v, σ v - 1, …`
  (`exists_of_reaches`).
* `reach_0`, …, `reach_9`: `reaches 18 n` for `2 ≤ n ≤ 10000`, one `decide +kernel` per block
  of 1000. The longest orbit is that of `8373`, which needs 17 steps; the largest prime reached
  is `384143`, from `9216`.

`sq`, `pf` and `reaches` are written with `Nat.rec` and `Bool.rec`, which the kernel evaluates
about twice as fast as the equation compiler's structural recursion.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos409SigmaTenK

open scoped ArithmeticFunction.sigma

/-- The `x`-th term of the paired divisor sum: `x` if `x ∣ n` and `x² ≤ n`, plus `n / x`
if moreover `x² < n`. -/
def g (n x : ℕ) : ℕ :=
  (if x ∣ n ∧ x * x ≤ n then x else 0) + (if x ∣ n ∧ x * x < n then n / x else 0)

theorem sum_g (n : ℕ) (hn : 0 < n) : ∑ x ∈ Finset.range (n + 1), g n x = σ 1 n := by
  have hsub : ∀ f : ℕ → ℕ, (∑ x ∈ Finset.range (n + 1), if x ∣ n then f x else 0) =
      ∑ x ∈ n.divisors, f x := by
    intro f
    rw [← Finset.sum_filter, Nat.filter_dvd_eq_divisors hn.ne']
  have key : ∀ d ∈ n.divisors, (if d * d < n then n / d else 0) =
      (fun x => if n < x * x then x else 0) (n / d) := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    obtain ⟨e, rfl⟩ := hdn
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have he : d * e / d = e := Nat.mul_div_cancel_left e hd0
    simp only [he]
    have : d * d < d * e ↔ d * e < e * e := by
      constructor
      · intro h
        have h1 : d < e := Nat.lt_of_mul_lt_mul_left h
        exact Nat.mul_lt_mul_of_pos_right h1 (by omega)
      · intro h
        have h1 : d < e := Nat.lt_of_mul_lt_mul_right h
        exact Nat.mul_lt_mul_of_pos_left h1 hd0
    by_cases h : d * d < d * e
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  have e1 : ∑ x ∈ Finset.range (n + 1), g n x =
      (∑ x ∈ Finset.range (n + 1), if x ∣ n then (if x * x ≤ n then x else 0) else 0) +
      ∑ x ∈ Finset.range (n + 1), if x ∣ n then (if x * x < n then n / x else 0) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold g
    by_cases hx : x ∣ n <;> simp [hx]
  rw [e1, hsub, hsub, Finset.sum_congr rfl key,
    Nat.sum_div_divisors n (fun x => if n < x * x then x else 0),
    ← Finset.sum_add_distrib, ArithmeticFunction.sigma_one_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x * x ≤ n
  · rw [if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg h, if_pos (by omega), zero_add]

/-- `Bool.rec` as an `if`. -/
theorem brec_eq {α : Sort*} (x y : α) (b : Bool) :
    (Bool.rec x y b : α) = if b = true then y else x := by
  cases b <;> rfl

/-- `sq n d k`: the paired divisor sum over `x ≥ d` with `x² ≤ n` (fuel `k`). It is written
with `Nat.rec` and `Bool.rec` so that the kernel evaluates it quickly. -/
noncomputable def sq (n d k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih d => Bool.rec
      (Bool.rec 0 (Bool.rec (d + n / d) d (Nat.beq (d * d) n)) (Nat.beq (n % d) 0) + ih (d + 1))
      0 (Nat.blt n (d * d))) k d

theorem sq_succ (n d k : ℕ) : sq n d (k + 1) = if n < d * d then 0 else
    (if n % d = 0 then (if d * d = n then d else d + n / d) else 0) + sq n (d + 1) k := by
  show Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) 0
    (Bool.rec (motive := fun _ => ℕ) (d + n / d) d (Nat.beq (d * d) n)) (Nat.beq (n % d) 0) +
    sq n (d + 1) k) 0 (Nat.blt n (d * d)) = _
  simp only [brec_eq, Nat.blt_eq, Nat.beq_eq]

theorem g_eq_zero {n x : ℕ} (h : n < x * x) : g n x = 0 := by
  unfold g
  rw [if_neg (by omega), if_neg (by omega)]

theorem sq_eq (n : ℕ) : ∀ k d, n < d + k →
    sq n d k = ∑ x ∈ Finset.Ico d (n + 1), g n x := by
  intro k
  induction k with
  | zero =>
    intro d h
    rw [Finset.Ico_eq_empty (by omega)]
    rfl
  | succ k ih =>
    intro d h
    rw [sq_succ]
    by_cases hd : n < d * d
    · rw [if_pos hd]
      refine (Finset.sum_eq_zero fun x hx => g_eq_zero ?_).symm
      have hx' := (Finset.mem_Ico.1 hx).1
      exact lt_of_lt_of_le hd (Nat.mul_le_mul hx' hx')
    · rw [if_neg hd]
      have hdn : d ≤ n := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · omega
        · exact le_trans (Nat.le_mul_of_pos_left d hpos) (by omega)
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), ih (d + 1) (by omega)]
      congr 1
      unfold g
      by_cases hm : n % d = 0
      · have hdv : d ∣ n := Nat.dvd_of_mod_eq_zero hm
        rw [if_pos hm]
        by_cases he : d * d = n
        · rw [if_pos he, if_pos ⟨hdv, by omega⟩, if_neg (by omega), add_zero]
        · rw [if_neg he, if_pos ⟨hdv, by omega⟩, if_pos ⟨hdv, by omega⟩]
      · have hdv : ¬ d ∣ n := fun h => hm (Nat.mod_eq_zero_of_dvd h)
        rw [if_neg hm, if_neg (by tauto), if_neg (by tauto)]

theorem sigma_eq (n : ℕ) : σ 1 n = sq n 1 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  rw [sq_eq n n 1 (by omega), ← sum_g n hn, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp [g]

/-- `pf n d k`: no `x` with `d ≤ x` and `x² ≤ n` divides `n` (fuel `k`; out of fuel gives
`false`). -/
noncomputable def pf (n d k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => Bool.rec (Bool.rec (ih (d + 1)) false (Nat.beq (n % d) 0)) true
      (Nat.blt n (d * d))) k d

theorem pf_succ (n d k : ℕ) : pf n d (k + 1) = if n < d * d then true else
    (if n % d = 0 then false else pf n (d + 1) k) := by
  show Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (pf n (d + 1) k) false (Nat.beq (n % d) 0)) true
    (Nat.blt n (d * d)) = _
  simp only [brec_eq, Nat.blt_eq, Nat.beq_eq]

theorem pf_sound (n : ℕ) : ∀ k d, pf n d k = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro k
  induction k with
  | zero => intro d h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro d h m hdm hmn hdvd
    rw [pf_succ] at h
    by_cases hd : n < d * d
    · exact absurd (lt_of_lt_of_le hd (Nat.mul_le_mul hdm hdm)) (by omega)
    · rw [if_neg hd] at h
      by_cases hm : n % d = 0
      · rw [if_pos hm] at h
        exact absurd h Bool.false_ne_true
      · rw [if_neg hm] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact hm (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hlt hmn hdvd

/-- Trial division up to `√n`. -/
noncomputable def isP (n : ℕ) : Bool := Nat.ble 2 n && pf n 2 n

theorem prime_of_isP {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, Nat.ble_eq] at h
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h.1, fun m hm hms => pf_sound n n 2 h.2 m hm (Nat.le_sqrt.1 hms)⟩

/-- `reaches f v`: a prime appears among the first `f` terms of `v, σ v - 1, …`. -/
noncomputable def reaches (f v : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih v => isP v || ih (sq v 1 v - 1)) f v

theorem exists_of_reaches : ∀ f v, reaches f v = true → ∃ i, ((σ 1 · - 1)^[i] v).Prime
  | 0, _, h => absurd h Bool.false_ne_true
  | f + 1, v, h => by
    change (isP v || reaches f (sq v 1 v - 1)) = true at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, prime_of_isP h⟩
    · obtain ⟨i, hi⟩ := exists_of_reaches f _ h
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, sigma_eq]
      exact hi

/-- Blocks of 1000: `reaches 18 n` for `2 ≤ n ≤ 10000`. -/
theorem reach_0 : (List.range' 2 999).all (reaches 18) = true := by decide +kernel
theorem reach_1 : (List.range' 1001 1000).all (reaches 18) = true := by decide +kernel
theorem reach_2 : (List.range' 2001 1000).all (reaches 18) = true := by decide +kernel
theorem reach_3 : (List.range' 3001 1000).all (reaches 18) = true := by decide +kernel
theorem reach_4 : (List.range' 4001 1000).all (reaches 18) = true := by decide +kernel
theorem reach_5 : (List.range' 5001 1000).all (reaches 18) = true := by decide +kernel
theorem reach_6 : (List.range' 6001 1000).all (reaches 18) = true := by decide +kernel
theorem reach_7 : (List.range' 7001 1000).all (reaches 18) = true := by decide +kernel
theorem reach_8 : (List.range' 8001 1000).all (reaches 18) = true := by decide +kernel
theorem reach_9 : (List.range' 9001 1000).all (reaches 18) = true := by decide +kernel

theorem of_chunk {a m : ℕ} (h : (List.range' a m).all (reaches 18) = true) {n : ℕ}
    (h1 : a ≤ n) (h2 : n < a + m) : reaches 18 n = true :=
  List.all_eq_true.1 h n (List.mem_range'_1.2 ⟨h1, h2⟩)

/-- Every `2 ≤ n ≤ 10000` reaches a prime within 18 terms. -/
theorem all_reach (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 10000) : reaches 18 n = true := by
  by_cases c0 : n ≤ 1000
  · exact of_chunk reach_0 h1 (by omega)
  by_cases c1 : n ≤ 2000
  · exact of_chunk reach_1 (by omega) (by omega)
  by_cases c2 : n ≤ 3000
  · exact of_chunk reach_2 (by omega) (by omega)
  by_cases c3 : n ≤ 4000
  · exact of_chunk reach_3 (by omega) (by omega)
  by_cases c4 : n ≤ 5000
  · exact of_chunk reach_4 (by omega) (by omega)
  by_cases c5 : n ≤ 6000
  · exact of_chunk reach_5 (by omega) (by omega)
  by_cases c6 : n ≤ 7000
  · exact of_chunk reach_6 (by omega) (by omega)
  by_cases c7 : n ≤ 8000
  · exact of_chunk reach_7 (by omega) (by omega)
  by_cases c8 : n ≤ 9000
  · exact of_chunk reach_8 (by omega) (by omega)
  exact of_chunk reach_9 (by omega) (by omega)

/-- FC `erdos_409.variants.sigma_termination` with the extra hypothesis `n ≤ 10000`. -/
theorem sigma_termination_le_10000 (n : ℕ) (hn : n > 1) (hN : n ≤ 10000) :
    ∃ i, (σ 1 · - 1)^[i] n |>.Prime :=
  exists_of_reaches 18 n (all_reach n hn hN)

/-- FC `erdos_409.variants.sigma_prime_termination` with the extra hypothesis `n ≤ 10000`. -/
theorem sigma_prime_termination_le_10000 :
    ∀ n > 1, n ≤ 10000 → ∃ i, (σ 1 · - 1)^[i] n |>.Prime :=
  fun n hn hN => sigma_termination_le_10000 n hn hN

end ErdosSwarm.Erdos409SigmaTenK
