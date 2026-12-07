import FormalConjectures.ErdosProblems.«942»

/-!
# Erdős Problem 942: `limsup h(n) = ∞`

`h(n)` counts the powerful integers in `[n², (n + 1)²)`. FC's `Erdos942.erdos_942.variants.limsup`
(textbook) says `h` is unbounded.

Proof. Take `2k` primes `p ≥ N + 1` and put `β_p = p^{3/2}`. Simultaneous Dirichlet approximation
(pigeonhole on the fractional parts of `j / β_p`, `0 ≤ j ≤ Q^{2k}`) gives `d ≥ 1` and integers
`a_p` with `|d / β_p - a_p| < 1 / Q`, so `|d - a_p β_p| < 1/2` once `Q ≥ 2 β_p`. Then `a_p ≥ 1`,
`d ≥ N + 1`, and the powerful numbers `a_p² p³ = (a_p β_p)²` lie in
`((d - 1/2)², (d + 1/2)²) ⊆ [(d - 1)², (d + 1)²)`. They are distinct, since `p` is the only prime
with odd exponent in `a_p² p³`. So `h(d - 1) + h(d) ≥ 2k`, and one of them is at least `k`.
-/

namespace ErdosSwarm.Erdos942

open Filter _root_.Erdos942

/-- `a² p³` is powerful. -/
theorem powerful_sq_mul_cube (a p : ℕ) : Nat.Powerful (a ^ 2 * p ^ 3) := by
  intro q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hdvd : q ∣ a ^ 2 * p ^ 3 := Nat.dvd_of_mem_primeFactors hq
  rcases (Nat.Prime.dvd_mul hqp).1 hdvd with h | h
  · exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (hqp.dvd_of_dvd_pow h) 2) _
  · exact Dvd.dvd.mul_left
      ((pow_dvd_pow_of_dvd (hqp.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow p (by norm_num))) _

/-- `p` is the only prime with an odd exponent in `a² p³`, so `a² p³ = b² q³` forces `p = q`. -/
theorem eq_of_sq_mul_cube_eq {a b p q : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime)
    (hq : q.Prime) (h : a ^ 2 * p ^ 3 = b ^ 2 * q ^ 3) : p = q := by
  by_contra hne
  have h1 := congrArg (fun n => n.factorization p) h
  rw [Nat.factorization_mul (pow_ne_zero 2 ha) (pow_ne_zero 3 hp.ne_zero),
    Nat.factorization_mul (pow_ne_zero 2 hb) (pow_ne_zero 3 hq.ne_zero)] at h1
  simp [Nat.factorization_pow, hp.factorization, hq.factorization, Ne.symm hne] at h1
  omega

/-- Two consecutive values of `h` count the powerful numbers in `[e², (e + 2)²)`. -/
theorem h_add_h (e : ℕ) : erdos_942.h e + erdos_942.h (e + 1) =
    ((Finset.Ico (e ^ 2) ((e + 2) ^ 2)).filter Nat.Powerful).card := by
  unfold erdos_942.h
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
    ← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (Nat.pow_le_pow_left (by omega) 2)
      (Nat.pow_le_pow_left (by omega) 2)]

/-- Simultaneous Dirichlet approximation, by pigeonhole on fractional parts. -/
theorem exists_simultaneous (S : Finset ℕ) (α : ℕ → ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ d : ℕ, 0 < d ∧ ∀ p ∈ S, ∃ a : ℤ, |(d : ℝ) * α p - a| < 1 / Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlt : ∀ (j : ℕ) (p : ℕ), ⌊(Q : ℝ) * Int.fract ((j : ℝ) * α p)⌋₊ < Q := by
    intro j p
    rw [Nat.floor_lt (mul_nonneg hQr.le (Int.fract_nonneg _))]
    have := Int.fract_lt_one ((j : ℝ) * α p)
    nlinarith
  let F : Fin (Q ^ S.card + 1) → (S → Fin Q) := fun j p =>
    ⟨⌊(Q : ℝ) * Int.fract (((j : ℕ) : ℝ) * α p)⌋₊, hlt j p⟩
  have hcard : Fintype.card (S → Fin Q) < Fintype.card (Fin (Q ^ S.card + 1)) := by
    simp
  obtain ⟨i, i', hne, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
  have key : ∀ j j' : ℕ, j < j' →
      (∀ p ∈ S, ⌊(Q : ℝ) * Int.fract ((j : ℝ) * α p)⌋₊ =
        ⌊(Q : ℝ) * Int.fract ((j' : ℝ) * α p)⌋₊) →
      ∃ d : ℕ, 0 < d ∧ ∀ p ∈ S, ∃ a : ℤ, |(d : ℝ) * α p - a| < 1 / Q := by
    intro j j' hjj' hfl
    refine ⟨j' - j, by omega, fun p hp => ?_⟩
    refine ⟨⌊(j' : ℝ) * α p⌋ - ⌊(j : ℝ) * α p⌋, ?_⟩
    have h1 := hfl p hp
    set x := (Q : ℝ) * Int.fract ((j : ℝ) * α p)
    set y := (Q : ℝ) * Int.fract ((j' : ℝ) * α p)
    have hx0 : 0 ≤ x := mul_nonneg hQr.le (Int.fract_nonneg _)
    have hy0 : 0 ≤ y := mul_nonneg hQr.le (Int.fract_nonneg _)
    have hx1 := Nat.floor_le hx0
    have hx2 := Nat.lt_floor_add_one x
    have hy1 := Nat.floor_le hy0
    have hy2 := Nat.lt_floor_add_one y
    rw [h1] at hx1 hx2
    have hxy : |y - x| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hcast : (((j' - j : ℕ) : ℝ)) = (j' : ℝ) - j := by
      rw [Nat.cast_sub hjj'.le]
    rw [hcast]
    have e1 := Int.floor_add_fract ((j' : ℝ) * α p)
    have e2 := Int.floor_add_fract ((j : ℝ) * α p)
    have : ((j' : ℝ) - j) * α p - ((⌊(j' : ℝ) * α p⌋ - ⌊(j : ℝ) * α p⌋ : ℤ) : ℝ) =
        (y - x) / Q := by
      simp only [x, y]
      push_cast
      field_simp
      linarith
    rw [this, abs_div, abs_of_pos hQr, div_lt_div_iff_of_pos_right hQr]
    exact hxy
  have hfl : ∀ p ∈ S, ⌊(Q : ℝ) * Int.fract ((((i : ℕ)) : ℝ) * α p)⌋₊ =
      ⌊(Q : ℝ) * Int.fract ((((i' : ℕ)) : ℝ) * α p)⌋₊ := by
    intro p hp
    have := congrFun hF ⟨p, hp⟩
    simpa [F] using congrArg Fin.val this
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact key _ _ h hfl
  · exact key _ _ h fun p hp => (hfl p hp).symm


/-- For every `k` and `N` there is `e ≥ N` with `h e + h (e + 1) ≥ 2k`. -/
theorem exists_two_mul_le_h_add_h (k N : ℕ) :
    ∃ e ≥ N, 2 * k ≤ erdos_942.h e + erdos_942.h (e + 1) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨N, le_rfl, by simp⟩
  have hinf : {p : ℕ | p.Prime ∧ N + 1 ≤ p}.Infinite := by
    have := Nat.infinite_setOfPred_prime.sdiff (Set.finite_lt_nat (N + 1))
    refine this.mono ?_
    rintro p ⟨hp, hpN⟩
    exact ⟨hp, by simpa using hpN⟩
  obtain ⟨S, hSsub, hScard⟩ := hinf.exists_subset_card_eq (2 * k)
  have hS : ∀ p ∈ S, p.Prime ∧ N + 1 ≤ p := fun p hp => hSsub hp
  obtain ⟨p₀, hp₀⟩ : S.Nonempty := by
    rw [← Finset.card_pos, hScard]; omega
  let β : ℕ → ℝ := fun p => (p : ℝ) * Real.sqrt p
  let Q : ℕ := 2 * (∑ p ∈ S, p) ^ 2 + 1
  have hQ : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  -- basic facts about β
  have hβ : ∀ p ∈ S, (N + 1 : ℝ) ≤ β p ∧ 2 * β p ≤ Q ∧ β p ^ 2 = (p : ℝ) ^ 3 := by
    intro p hp
    obtain ⟨hpp, hpN⟩ := hS p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hs1 : 1 ≤ Real.sqrt p := Real.one_le_sqrt.2 hp1
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by positivity)
    have hsp : Real.sqrt p ≤ p := by nlinarith
    have hpsum : (p : ℝ) ≤ ∑ q ∈ S, (q : ℝ) := by
      have h := Finset.single_le_sum (fun q _ => Nat.zero_le q) hp
      have h' : ((p : ℕ) : ℝ) ≤ ((∑ q ∈ S, q : ℕ) : ℝ) := by exact_mod_cast h
      simpa using h'
    refine ⟨?_, ?_, ?_⟩
    · have : (N + 1 : ℝ) ≤ p := by exact_mod_cast hpN
      simp only [β]; nlinarith
    · simp only [β, Q]; push_cast
      have h0 : (0 : ℝ) ≤ p := by positivity
      nlinarith [mul_le_mul hsp hpsum (by positivity) (by linarith)]
    · simp only [β]; rw [mul_pow, hsq]; ring
  obtain ⟨d, hd0, hd⟩ := exists_simultaneous S (fun p => 1 / β p) Q hQ
  choose! a ha using hd
  -- each `a p * β p` is within `1/2` of `d`
  have hclose : ∀ p ∈ S, |(d : ℝ) - a p * β p| < 1 / 2 := by
    intro p hp
    obtain ⟨hβN, hβQ, -⟩ := hβ p hp
    have hβ0 : 0 < β p := by linarith
    have h1 := ha p hp
    have : (d : ℝ) - a p * β p = β p * ((d : ℝ) * (1 / β p) - a p) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hβ0]
    calc β p * |(d : ℝ) * (1 / β p) - a p| < β p * (1 / Q) :=
          mul_lt_mul_of_pos_left h1 hβ0
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ hQr]; linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hapos : ∀ p ∈ S, 0 < a p := by
    intro p hp
    obtain ⟨hβN, -, -⟩ := hβ p hp
    have h1 := hclose p hp
    rw [abs_lt] at h1
    by_contra hneg
    push Not at hneg
    have : (a p : ℝ) ≤ 0 := by exact_mod_cast hneg
    nlinarith
  have hdN : N + 1 ≤ d := by
    obtain ⟨hβN, -, -⟩ := hβ p₀ hp₀
    have h1 := hclose p₀ hp₀
    rw [abs_lt] at h1
    have ha1 : (1 : ℝ) ≤ a p₀ := by exact_mod_cast hapos p₀ hp₀
    have : (N : ℝ) < d := by nlinarith
    have : N < d := by exact_mod_cast this
    omega
  set e := d - 1 with he
  have hed : (e : ℝ) = d - 1 := by rw [he, Nat.cast_sub (by omega)]; simp
  let m : ℕ → ℕ := fun p => (a p).toNat ^ 2 * p ^ 3
  have hmem : ∀ p ∈ S, m p ∈ (Finset.Ico (e ^ 2) ((e + 2) ^ 2)).filter Nat.Powerful := by
    intro p hp
    obtain ⟨hβN, -, hβsq⟩ := hβ p hp
    have h1 := hclose p hp
    rw [abs_lt] at h1
    have hcast : ((a p).toNat : ℝ) = (a p : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hapos p hp).le
    have hmr : (m p : ℝ) = ((a p : ℝ) * β p) ^ 2 := by
      simp only [m]; push_cast; rw [hcast, mul_pow, hβsq]
    have ha1 : (1 : ℝ) ≤ a p := by exact_mod_cast hapos p hp
    have ht0 : 0 < (a p : ℝ) * β p := by nlinarith
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, powerful_sq_mul_cube _ _⟩
    · have : ((e ^ 2 : ℕ) : ℝ) ≤ (m p : ℝ) := by
        rw [hmr]; push_cast; rw [hed]; nlinarith
      exact_mod_cast this
    · have : (m p : ℝ) < (((e + 2) ^ 2 : ℕ) : ℝ) := by
        rw [hmr]; push_cast; rw [hed]; nlinarith
      exact_mod_cast this
  have hinj : Set.InjOn m S := by
    intro p hp q hq hpq
    have hap := hapos p hp
    have haq := hapos q hq
    exact eq_of_sq_mul_cube_eq (by omega) (by omega) (hS p hp).1 (hS q hq).1 hpq
  refine ⟨e, by omega, ?_⟩
  rw [h_add_h, ← hScard, ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card fun x hx => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact hmem p hp

/-- FC's `Erdos942.erdos_942.variants.limsup`: `limsup h(n) = ∞`. -/
theorem limsup_h_eq_top :
    atTop.limsup (((fun (n : ℕ) ↦ (n : ℕ∞)) ∘ erdos_942.h)) = ⊤ := by
  rw [ENat.eq_top_iff_forall_ge]
  intro k
  apply Filter.le_limsup_of_frequently_le _ (by isBoundedDefault)
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨e, he, hk⟩ := exists_two_mul_le_h_add_h k N
  by_cases h1 : k ≤ erdos_942.h e
  · exact ⟨e, he, by simpa using h1⟩
  · exact ⟨e + 1, by omega, by simp only [Function.comp_apply, Nat.cast_le]; omega⟩


end ErdosSwarm.Erdos942
