import FormalConjectures.ErdosProblems.«282»

/-!
# Erdős Problem 282: the greedy algorithm terminates for `A = ℕ` (Fibonacci)

FC's textbook fact `Erdos282.erdos_282.variants.fibonacci`: for a rational `x ∈ (0, 1)`, the
greedy unit-fraction algorithm with all denominators available reaches remainder `0`.

Write `x = a / b` in lowest terms and let `n = ⌈1 / x⌉`. The algorithm takes `n`, since every
natural number `≥ 1 / x` is still available. The remainder `x - 1 / n = (a n - b) / (b n)` has
numerator at most `a n - b < a`, because `n - 1 < b / a`. It is also `< 1 / (n (n - 1)) ≤ 1 / n`, so
every natural number `≥ 1 / (x - 1 / n)` is `> n` and was not used. Induction on the numerator
finishes the proof (`eventually_zero`). The proof works for any `A` that contains every natural
number `≥ 1 / x`.
-/

open _root_.Erdos282 Filter

namespace ErdosSwarm.Erdos282

/-- Once the remainder is `≤ 0`, it stays `0`. -/
lemma rem_of_nonpos (A : Set ℕ) {x : ℚ} (hx : x ≤ 0) (t : ℕ) :
    greedyUnitFractionRem A x t = 0 := by
  cases t <;> simp [greedyUnitFractionRem, hx]

/-- The greedy step picks `⌈1 / x⌉` when every natural number `≥ 1 / x` is available. -/
lemma sInf_eq_ceil {A : Set ℕ} {x : ℚ} (hA : ∀ m : ℕ, 1 / x ≤ m → m ∈ A) :
    sInf {n | n ∈ A ∧ 1 / x ≤ n} = ⌈1 / x⌉₊ := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨hA _ (Nat.le_ceil _), Nat.le_ceil _⟩
  · exact le_csInf ⟨_, hA _ (Nat.le_ceil _), Nat.le_ceil _⟩ fun m hm => Nat.ceil_le.2 hm.2

/-- The first remainder is `x - 1 / ⌈1 / x⌉`. -/
lemma rem_zero {A : Set ℕ} {x : ℚ} (hx0 : 0 < x) (hA : ∀ m : ℕ, 1 / x ≤ m → m ∈ A) :
    greedyUnitFractionRem A x 0 = x - 1 / (⌈1 / x⌉₊ : ℚ) := by
  rw [greedyUnitFractionRem, if_neg (not_le.2 hx0)]
  simp only [sInf_eq_ceil hA]

/-- After the first step the algorithm restarts from `x - 1 / ⌈1 / x⌉` without `⌈1 / x⌉`. -/
lemma rem_succ {A : Set ℕ} {x : ℚ} (hx0 : 0 < x) (hA : ∀ m : ℕ, 1 / x ≤ m → m ∈ A) (t : ℕ) :
    greedyUnitFractionRem A x (t + 1) =
      greedyUnitFractionRem (A \ {⌈1 / x⌉₊}) (x - 1 / (⌈1 / x⌉₊ : ℚ)) t := by
  rw [greedyUnitFractionRem, if_neg (not_le.2 hx0)]
  simp only [sInf_eq_ceil hA]

/-- One greedy step from `0 < x < 1` with `n = ⌈1 / x⌉`: the remainder is `< 1 / n`, and when it
is positive its numerator is smaller than that of `x`. -/
lemma step {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    x - 1 / (⌈1 / x⌉₊ : ℚ) < 1 / (⌈1 / x⌉₊ : ℚ) ∧
      (0 < x - 1 / (⌈1 / x⌉₊ : ℚ) → (x - 1 / (⌈1 / x⌉₊ : ℚ)).num < x.num) := by
  set n := ⌈1 / x⌉₊ with hn
  have h1x : 1 < 1 / x := by rw [lt_div_iff₀ hx0]; simpa using hx1
  have hn2 : 2 ≤ n := by
    rw [hn]; exact Nat.lt_ceil.2 (by exact_mod_cast h1x)
  have hnx : 1 / x ≤ n := Nat.le_ceil _
  have hnlt : (n : ℚ) < 1 / x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn2
  -- `x < 1 / (n - 1)`
  have hxn1 : x * (n - 1) < 1 := by
    have : (n : ℚ) - 1 < 1 / x := by linarith
    rw [lt_div_iff₀ hx0] at this; linarith
  refine ⟨?_, fun hpos => ?_⟩
  · rw [sub_lt_iff_lt_add, ← two_mul, mul_one_div, lt_div_iff₀ (by positivity)]
    nlinarith
  · -- numerator bound
    set a := x.num
    set b := (x.den : ℤ)
    have hb : (0 : ℤ) < b := by simp [b, x.den_pos]
    have ha : 0 < a := Rat.num_pos.2 hx0
    have hxab : x = (a : ℚ) / b := (Rat.num_div_den x).symm
    have hrem : x - 1 / (n : ℚ) = ((a * n - b : ℤ) : ℚ) / ((b * n : ℤ) : ℚ) := by
      rw [hxab]; push_cast; field_simp
    have hbn : (b * n : ℤ) ≠ 0 := by positivity
    have hnum_pos : 0 < a * n - b := by
      have : (0 : ℚ) < ((a * n - b : ℤ) : ℚ) / ((b * n : ℤ) : ℚ) := hrem ▸ hpos
      have hbnq : (0 : ℚ) < ((b * n : ℤ) : ℚ) := by positivity
      exact_mod_cast (div_pos_iff_of_pos_right hbnq).1 this
    have hlt : a * n - b < a := by
      have hq : (a : ℚ) * (n - 1) < b := by
        have hbq : (0 : ℚ) < b := by exact_mod_cast hb
        rw [hxab, div_mul_eq_mul_div, div_lt_iff₀ hbq] at hxn1; linarith
      have : ((a * n - b : ℤ) : ℚ) < a := by push_cast; linarith
      exact_mod_cast this
    rw [hrem, ← Rat.divInt_eq_div]
    have hdvd := Rat.num_dvd (a * n - b) hbn
    exact lt_of_le_of_lt (Int.le_of_dvd hnum_pos hdvd) hlt

/-- The greedy algorithm from `0 < x < 1` reaches `0` whenever every natural number `≥ 1 / x` is
available. -/
theorem eventually_zero : ∀ (p : ℕ) (x : ℚ), x.num < p → 0 < x → x < 1 →
    ∀ A : Set ℕ, (∀ m : ℕ, 1 / x ≤ m → m ∈ A) →
      ∃ T, ∀ t ≥ T, greedyUnitFractionRem A x t = 0 := by
  intro p
  induction p with
  | zero => intro x hp hx0; exact absurd (Rat.num_pos.2 hx0) (by omega)
  | succ p ih =>
    intro x hp hx0 hx1 A hA
    set n := ⌈1 / x⌉₊ with hn
    obtain ⟨hsmall, hnum⟩ := step hx0 hx1
    have hunf : ∀ t, greedyUnitFractionRem A x (t + 1) =
        greedyUnitFractionRem (A \ {n}) (x - 1 / (n : ℚ)) t := rem_succ hx0 hA
    rcases le_or_gt (x - 1 / (n : ℚ)) 0 with hle | hpos
    · refine ⟨1, fun t ht => ?_⟩
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
      rw [hunf]; exact rem_of_nonpos _ hle _
    · set r := x - 1 / (n : ℚ) with hr
      have hn1 : (1 : ℚ) ≤ n := by
        have : 1 / x ≤ n := Nat.le_ceil _
        have h1x : 1 < 1 / x := by rw [lt_div_iff₀ hx0]; simpa using hx1
        linarith
      have hr1 : r < 1 := lt_of_lt_of_le hsmall (by rw [div_le_one (by linarith)]; exact hn1)
      have hA' : ∀ m : ℕ, 1 / r ≤ m → m ∈ A \ {n} := by
        intro m hm
        have hnr : (n : ℚ) < 1 / r := by
          rw [lt_div_iff₀ hpos]; rw [lt_div_iff₀ (by linarith)] at hsmall; linarith
        have hmn : (n : ℚ) < m := lt_of_lt_of_le hnr hm
        refine ⟨hA m ?_, ?_⟩
        · exact le_trans (Nat.le_ceil _) hmn.le
        · simp only [Set.mem_singleton_iff]; rintro rfl; exact lt_irrefl _ hmn
      obtain ⟨T, hT⟩ := ih r (by have := hnum hpos; omega) hpos hr1 (A \ {n}) hA'
      refine ⟨T + 1, fun t ht => ?_⟩
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 1 T) ht)
      rw [hunf]; exact hT s (by omega)

/-- **Erdős #282, Fibonacci's observation.** For `x ∈ (0, 1)` the greedy algorithm with all
denominators available terminates. -/
theorem fibonacci {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    greedyUnitFractionRem .univ x =ᶠ[atTop] 0 := by
  obtain ⟨T, hT⟩ := eventually_zero (x.num.toNat + 1) x (by omega) hx.1 hx.2 .univ
    (fun _ _ => trivial)
  exact eventually_atTop.2 ⟨T, fun t ht => hT t ht⟩

end ErdosSwarm.Erdos282
