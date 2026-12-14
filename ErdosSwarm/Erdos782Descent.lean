import Mathlib

/-!
# Erdős #782: no four squares in arithmetic progression (the descent)

Fermat's theorem that four distinct squares are never in arithmetic progression reduces
(cc-amber-ibis's `Erdos782FourSquaresAP`) to `DescentStep`: there are no coprime `u, v > 0`
with `u² + v²` and `u² + 4uv + v²` both squares. This file proves it by an elementary descent
(paper proof: `experiments/erdos782/DESCENT.md`), with `F x y = x⁴ − x²y² + y⁴` and
`G p q = p⁴ + 14p²q² + q⁴`.

* `no_FG`: by strong induction on `N`, no `G p q = N²` (`p, q > 0` coprime, `p + q` odd) and no
  `F x y = N²` (`x, y > 0` coprime, `x ≠ y`). `G_step` splits `(e ∓ s)/2 = {3A², B²}` and uses the
  four-number lemma; `F_step` handles odd/odd (`G` at the same `N`) and odd/even (`{3a⁴, b⁴}`).
* `lemmaK`: `(γ² − β²)(γ² + 3β²) = □` with `β, γ > 0` coprime forces `β = γ`.
* `pap`: by strong induction on `N`, no `u > 0`, `v ≠ 0` coprime with `u² + v² = N²` and
  `u² + 4uv + v² = □`. With `u = m² − n²`, `v = 2mn`, `T = u + 2v`, the halves of `T ∓ d` are
  `{3A², B²}`. The sign `T > 0` ends in `lemmaK`, and `T < 0` gives a smaller solution.
* `descentStep`: the `DescentStep` form, `0 < v`, any integer `N`.
-/

namespace ErdosSwarm.Erdos782

/-- A positive factor of a square, coprime to its cofactor, is a square. -/
theorem sq_of_pos_coprime {a b c : ℤ} (ha : 0 < a) (h : IsCoprime a b) (heq : a * b = c ^ 2) :
    ∃ a0 : ℤ, 0 < a0 ∧ a = a0 ^ 2 := by
  obtain ⟨a0, h0 | h0⟩ := Int.sq_of_isCoprime h heq
  · refine ⟨|a0|, ?_, by rw [sq_abs]; exact h0⟩
    rcases eq_or_ne a0 0 with rfl | h1
    · simp at h0; omega
    · exact abs_pos.mpr h1
  · nlinarith [sq_nonneg a0]

/-- Positive coprime `h₁, h₂` with `h₁ h₂ = 3 k²` are `{3A², B²}` with `AB = |k|`. -/
theorem split_three {h₁ h₂ k : ℤ} (h1 : 0 < h₁) (h2 : 0 < h₂) (hc : IsCoprime h₁ h₂)
    (heq : h₁ * h₂ = 3 * k ^ 2) :
    ∃ A B : ℤ, 0 < A ∧ 0 < B ∧ IsCoprime A B ∧ A * B = |k| ∧
      ((h₁ = 3 * A ^ 2 ∧ h₂ = B ^ 2) ∨ (h₁ = B ^ 2 ∧ h₂ = 3 * A ^ 2)) := by
  have h3 : (3:ℤ) ∣ h₁ * h₂ := ⟨k ^ 2, heq⟩
  rcases Int.prime_three.dvd_mul.1 h3 with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · have hg : 0 < g := by linarith
    have hgh : g * h₂ = k ^ 2 := by linarith
    have hcg : IsCoprime g h₂ := hc.of_mul_left_right
    obtain ⟨A, hA, rfl⟩ := sq_of_pos_coprime hg hcg hgh
    obtain ⟨B, hB, rfl⟩ := sq_of_pos_coprime h2 hcg.symm (by rw [mul_comm]; exact hgh)
    refine ⟨A, B, hA, hB, (IsCoprime.pow_iff two_pos two_pos).1 hcg, ?_, Or.inl ⟨rfl, rfl⟩⟩
    have : (A * B) ^ 2 = |k| ^ 2 := by rw [sq_abs, ← hgh]; ring
    exact (pow_left_inj₀ (by positivity) (abs_nonneg k) two_ne_zero).1 this
  · have hg : 0 < g := by linarith
    have hgh : h₁ * g = k ^ 2 := by linarith
    have hcg : IsCoprime h₁ g := hc.of_mul_right_right
    obtain ⟨B, hB, rfl⟩ := sq_of_pos_coprime h1 hcg hgh
    obtain ⟨A, hA, rfl⟩ := sq_of_pos_coprime hg hcg.symm (by rw [mul_comm]; exact hgh)
    refine ⟨A, B, hA, hB, ((IsCoprime.pow_iff two_pos two_pos).1 hcg).symm, ?_,
      Or.inr ⟨rfl, rfl⟩⟩
    have : (A * B) ^ 2 = |k| ^ 2 := by rw [sq_abs, ← hgh]; ring
    exact (pow_left_inj₀ (by positivity) (abs_nonneg k) two_ne_zero).1 this

/-- The four-number lemma with positive entries: `pq = AB` gives `p = ac, q = bd, A = ab, B = cd`. -/
theorem four_numbers {p q A B : ℤ} (hp : 0 < p) (hq : 0 < q) (hA : 0 < A)
    (h : p * q = A * B) : ∃ a b c d : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      p = a * c ∧ q = b * d ∧ A = a * b ∧ B = c * d := by
  obtain ⟨a, b, ha, hb, hAab⟩ := exists_dvd_and_dvd_of_dvd_mul (show A ∣ p * q from ⟨B, h⟩)
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  have hab : a * b ≠ 0 := by rw [← hAab]; exact hA.ne'
  have hB' : B = c * d := by
    have : a * b * B = a * b * (c * d) := by linear_combination -h - B * hAab
    exact mul_left_cancel₀ hab this
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hp.ne'
  have hd0 : d ≠ 0 := right_ne_zero_of_mul hq.ne'
  refine ⟨|a|, |b|, |c|, |d|, abs_pos.2 ha0, abs_pos.2 hb0, abs_pos.2 hc0, abs_pos.2 hd0,
    ?_, ?_, ?_, ?_⟩
  · rw [← abs_mul, abs_of_pos hp]
  · rw [← abs_mul, abs_of_pos hq]
  · rw [← abs_mul, ← hAab, abs_of_pos hA]
  · have hB0 : 0 < B := by
      by_contra hn
      have hn' := not_lt.1 hn
      nlinarith [mul_pos hp hq]
    rw [← abs_mul, ← hB', abs_of_pos hB0]

theorem sq_mod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> ring_nf <;> omega

theorem odd_sq_mod_eight {x : ℤ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> ring_nf <;> omega

theorem even_sq_mod_four {x : ℤ} (hx : Even x) : x ^ 2 % 4 = 0 := by
  obtain ⟨k, rfl⟩ := hx
  ring_nf; omega

theorem odd_sq_mod_four {x : ℤ} (hx : Odd x) : x ^ 2 % 4 = 1 := Int.sq_mod_four_eq_one_of_odd hx

/-- Coprime integers are not both even. -/
theorem not_even_even {x y : ℤ} (h : IsCoprime x y) (hx : Even x) (hy : Even y) : False := by
  have h2 : (2:ℤ) ∣ x := hx.two_dvd
  have h2' : (2:ℤ) ∣ y := hy.two_dvd
  have := h.isUnit_of_dvd' h2 h2'
  exact Int.prime_two.not_isUnit this

/-- `3 ∣ p² + q²` forces `3 ∣ p` and `3 ∣ q`. -/
theorem three_dvd_of_sq_add_sq {p q : ℤ} (h : (3:ℤ) ∣ p ^ 2 + q ^ 2) : (3:ℤ) ∣ p ∧ (3:ℤ) ∣ q := by
  have h' : (p ^ 2 + q ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have hp : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hq : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hp, hq] at h' ⊢

/-- `3 ∣ x² − 2y²` forces `3 ∣ x` and `3 ∣ y`. -/
theorem three_dvd_of_sq_sub_two_sq {x y : ℤ} (h : (3:ℤ) ∣ x ^ 2 - 2 * y ^ 2) :
    (3:ℤ) ∣ x ∧ (3:ℤ) ∣ y := by
  have h' : (x ^ 2 - 2 * y ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have hp : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hq : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;>
    simp [pow_two, Int.sub_emod, Int.mul_emod, hp, hq] at h' ⊢

/-- `(3a² − b²)(a² + b²)` is never `1` mod `8`. -/
theorem zmod8_sign_minus : ∀ a b : ZMod 8, (3 * a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2) ≠ 1 := by
  decide


/-- `F(x, y) = x⁴ − x²y² + y⁴`. -/
def F (x y : ℤ) : ℤ := x ^ 4 - x ^ 2 * y ^ 2 + y ^ 4

/-- `G(p, q) = p⁴ + 14p²q² + q⁴ = F(p + q, p − q)`. -/
def G (p q : ℤ) : ℤ := p ^ 4 + 14 * p ^ 2 * q ^ 2 + q ^ 4

/-- From coprime `b, c` with `c² − b² = t a²`-type parity data: coprime `b, c` with `c² − b²`
even are both odd. -/
theorem odd_odd_of_coprime_of_even_sub {b c : ℤ} (h : IsCoprime b c)
    (he : (c ^ 2 - b ^ 2) % 4 = 0 ∨ (c ^ 2 - b ^ 2) % 2 = 0) : Odd b ∧ Odd c := by
  rcases Int.even_or_odd b with hb | hb <;> rcases Int.even_or_odd c with hc | hc
  · exact (not_even_even h hb hc).elim
  · have := even_sq_mod_four hb; have := odd_sq_mod_four hc; omega
  · have := odd_sq_mod_four hb; have := even_sq_mod_four hc; omega
  · exact ⟨hb, hc⟩

/-- Positive Pythagorean legs from the classification: `0 < 2rs` with `0 ≤ r` gives `r, s > 0`. -/
theorem pos_pos_of_two_mul_pos {r s : ℤ} (hr0 : 0 ≤ r) (h : 0 < 2 * r * s) : 0 < r ∧ 0 < s := by
  have hrs : 0 < r * s := by linarith [show 2 * r * s = 2 * (r * s) by ring]
  have hr : 0 < r := lt_of_le_of_ne hr0 (by rintro rfl; simp at hrs)
  refine ⟨hr, ?_⟩
  by_contra hneg
  have := mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.1 hneg)
  linarith

/-- The `t = 1`, `a` even case of the `G` step: a smaller `F` solution. -/
theorem G_core_one_even {N a b c d : ℤ}
    (ihF : ∀ M : ℤ, 0 < M → M < N → ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≠ y →
      F x y ≠ M ^ 2)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hab' : IsCoprime a b) (hae : Even a)
    (ht : c ^ 2 - b ^ 2 = a ^ 2 * 1) (ht2 : c ^ 2 + 3 * b ^ 2 = d ^ 2 * 1) (hdN : d < N) :
    False := by
  have hbo : Odd b := by
    rcases Int.even_or_odd b with hbe | hbo
    · exact (not_even_even hab' hae hbe).elim
    · exact hbo
  have hpt : PythagoreanTriple b a c := by
    unfold PythagoreanTriple; linear_combination -ht
  have hg : Int.gcd b a = 1 := Int.isCoprime_iff_gcd_eq_one.1 hab'.symm
  obtain ⟨r, s', hbr, har, hcr, hgr, hpar, hr0⟩ :=
    hpt.coprime_classification' hg (Int.odd_iff.1 hbo) hc
  obtain ⟨hr, hs'⟩ := pos_pos_of_two_mul_pos hr0 (har ▸ ha)
  have hd4 : d ^ 2 = 4 * F r s' := by
    unfold F; rw [hbr, hcr] at ht2; linear_combination -ht2
  obtain ⟨d', rfl⟩ : (2:ℤ) ∣ d :=
    Int.prime_two.dvd_of_dvd_pow (⟨2 * F r s', by rw [hd4]; ring⟩ : (2:ℤ) ∣ d ^ 2)
  have hF : F r s' = d' ^ 2 := by linarith
  have hne : r ≠ s' := by
    intro h
    have := Int.odd_iff.1 hbo
    rw [hbr, h, sub_self] at this
    omega
  exact ihF d' (by omega) (by omega) r s' hr hs' (Int.isCoprime_iff_gcd_eq_one.2 hgr) hne hF

/-- The `t = 1`, `a` odd case of the `G` step: a smaller `G` solution. -/
theorem G_core_one_odd {N a b c d : ℤ}
    (ihG : ∀ M : ℤ, 0 < M → M < N → ∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q →
      Odd (p + q) → G p q ≠ M ^ 2)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hab' : IsCoprime a b) (hao : Odd a)
    (ht : c ^ 2 - b ^ 2 = a ^ 2 * 1) (ht2 : c ^ 2 + 3 * b ^ 2 = d ^ 2 * 1) (hdN : d < N) :
    False := by
  have hpt : PythagoreanTriple a b c := by
    unfold PythagoreanTriple; linear_combination -ht
  have hg : Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one.1 hab'
  obtain ⟨r, s', har, hbr, hcr, hgr, hpar, hr0⟩ :=
    hpt.coprime_classification' hg (Int.odd_iff.1 hao) hc
  obtain ⟨hr, hs'⟩ := pos_pos_of_two_mul_pos hr0 (hbr ▸ hb)
  have hG' : G r s' = d ^ 2 := by
    unfold G; rw [hbr, hcr] at ht2; linear_combination ht2
  have hodd' : Odd (r + s') := Int.odd_iff.2 (by omega)
  exact ihG d hd hdN r s' hr hs' (Int.isCoprime_iff_gcd_eq_one.2 hgr) hodd' hG'

/-- The `t = 4` case of the `G` step: a smaller `F` solution. -/
theorem G_core_four {N a b c d : ℤ}
    (ihF : ∀ M : ℤ, 0 < M → M < N → ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≠ y →
      F x y ≠ M ^ 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hcb : IsCoprime c b)
    (ht : c ^ 2 - b ^ 2 = a ^ 2 * 4) (ht2 : c ^ 2 + 3 * b ^ 2 = d ^ 2 * 4) (hdN : d < N) :
    False := by
  obtain ⟨hbo, hco⟩ := odd_odd_of_coprime_of_even_sub hcb.symm (Or.inl (by omega))
  obtain ⟨R, hR⟩ : (2:ℤ) ∣ c + b := (hco.add_odd hbo).two_dvd
  obtain ⟨S, hS⟩ : (2:ℤ) ∣ c - b := (hco.sub_odd hbo).two_dvd
  have hc' : c = R + S := by linarith
  have hb' : b = R - S := by linarith
  have hRS : R * S = a ^ 2 := by
    have : 4 * (R * S) = 4 * a ^ 2 := by
      linear_combination ht - (c - b) * hR - 2 * R * hS
    linarith
  obtain ⟨u', v', huv'⟩ := hcb
  have hcopRS : IsCoprime R S := ⟨u' + v', u' - v', by
    linear_combination huv' - u' * hc' - v' * hb'⟩
  have hcb_lt : b < c := by nlinarith [pow_pos ha 2]
  have hS0 : 0 < S := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨ρ, hρ, hRρ⟩ := sq_of_pos_coprime hR0 hcopRS hRS
  obtain ⟨σ, hσ, hSσ⟩ := sq_of_pos_coprime hS0 hcopRS.symm (by rw [mul_comm]; exact hRS)
  have h4 : 4 * F ρ σ = 4 * d ^ 2 := by
    unfold F; rw [hc', hb', hRρ, hSσ] at ht2; linear_combination ht2
  have hF : F ρ σ = d ^ 2 := by linarith
  have hne : ρ ≠ σ := by
    intro h
    rw [h] at hRρ
    have : b = 0 := by rw [hb', hRρ, hSσ, sub_self]
    omega
  rw [hRρ, hSσ] at hcopRS
  exact ihF d hd hdN ρ σ hρ hσ ((IsCoprime.pow_iff two_pos two_pos).1 hcopRS) hne hF

/-- The case split on `t ∣ 4` in the `G` step. -/
theorem G_core {N a b c d t : ℤ}
    (ihG : ∀ M : ℤ, 0 < M → M < N → ∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q →
      Odd (p + q) → G p q ≠ M ^ 2)
    (ihF : ∀ M : ℤ, 0 < M → M < N → ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≠ y →
      F x y ≠ M ^ 2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hab' : IsCoprime a b)
    (hcb : IsCoprime c b) (ht : c ^ 2 - b ^ 2 = a ^ 2 * t) (ht2 : c ^ 2 + 3 * b ^ 2 = d ^ 2 * t)
    (htpos : 0 < t) (ht4 : t ∣ 4) (hdN : d < N) : False := by
  have ht_le : t ≤ 4 := Int.le_of_dvd (by norm_num) ht4
  interval_cases t
  · rcases Int.even_or_odd a with hae | hao
    · exact G_core_one_even ihF ha hc hd hab' hae ht ht2 hdN
    · exact G_core_one_odd ihG hb hc hd hab' hao ht ht2 hdN
  · obtain ⟨hbo, hco⟩ := odd_odd_of_coprime_of_even_sub hcb.symm (Or.inr (by omega))
    have := odd_sq_mod_eight hbo
    have := odd_sq_mod_eight hco
    have := sq_mod_four d
    omega
  · norm_num at ht4
  · exact G_core_four ihF ha hb hc hd hcb ht ht2 hdN

/-- One descent step for `G`. -/
theorem G_step {N : ℤ} (hN : 0 < N)
    (ihG : ∀ M : ℤ, 0 < M → M < N → ∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q →
      Odd (p + q) → G p q ≠ M ^ 2)
    (ihF : ∀ M : ℤ, 0 < M → M < N → ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≠ y →
      F x y ≠ M ^ 2)
    (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (hpq : IsCoprime p q) (hodd : Odd (p + q)) :
    G p q ≠ N ^ 2 := by
  intro hG
  set s := p ^ 2 + q ^ 2 with hs
  have hs_odd : Odd s := by
    have : s = (p + q) ^ 2 - 2 * (p * q) := by rw [hs]; ring
    rw [this]
    exact (hodd.pow).sub_even ⟨p * q, by ring⟩
  have hN2 : N ^ 2 = s ^ 2 + 12 * (p * q) ^ 2 := by rw [← hG, hs]; unfold G; ring
  have hNodd : Odd N := by
    have : Odd (N ^ 2) := by
      rw [hN2]; exact (hs_odd.pow).add_even ⟨6 * (p * q) ^ 2, by ring⟩
    exact (Int.odd_pow.1 this).resolve_right (by norm_num)
  obtain ⟨h₁, hh₁⟩ : (2:ℤ) ∣ N - s := (hNodd.sub_odd hs_odd).two_dvd
  obtain ⟨h₂, hh₂⟩ : (2:ℤ) ∣ N + s := (hNodd.add_odd hs_odd).two_dvd
  have hspos : 0 < s := by positivity
  have hpq0 : 0 < p * q := mul_pos hp hq
  have hNs : s < N := by nlinarith
  have h1pos : 0 < h₁ := by linarith
  have h2pos : 0 < h₂ := by linarith
  have hprod : h₁ * h₂ = 3 * (p * q) ^ 2 := by
    have : 4 * (h₁ * h₂) = 4 * (3 * (p * q) ^ 2) := by
      linear_combination (-(N + s)) * hh₁ + (-2 * h₁) * hh₂ + hN2
    linarith
  have h3s : ¬ (3:ℤ) ∣ s := by
    intro h3
    obtain ⟨h3p, h3q⟩ := three_dvd_of_sq_add_sq h3
    exact Int.prime_three.not_isUnit (hpq.isUnit_of_dvd' h3p h3q)
  have hcop : IsCoprime h₁ h₂ := by
    apply isCoprime_of_prime_dvd (by omega)
    intro z hz hz1 hz2
    have hzs : z ∣ s := by
      have : s = h₂ - h₁ := by linarith
      rw [this]; exact dvd_sub hz2 hz1
    have hz3 : z ∣ 3 * (p * q) ^ 2 := by rw [← hprod]; exact dvd_mul_of_dvd_left hz1 _
    rcases hz.dvd_mul.1 hz3 with hz3 | hzpq
    · have hc3 : IsCoprime (3:ℤ) s := (Int.prime_three.irreducible.coprime_iff_not_dvd).2 h3s
      exact hz.not_isUnit (hc3.isUnit_of_dvd' hz3 hzs)
    · have hzpq' := hz.dvd_of_dvd_pow hzpq
      rcases hz.dvd_mul.1 hzpq' with hzp | hzq
      · have : z ∣ q ^ 2 := by
          have : q ^ 2 = s - p ^ 2 := by rw [hs]; ring
          rw [this]; exact dvd_sub hzs (dvd_pow hzp two_ne_zero)
        exact hz.not_isUnit (hpq.isUnit_of_dvd' hzp (hz.dvd_of_dvd_pow this))
      · have : z ∣ p ^ 2 := by
          have : p ^ 2 = s - q ^ 2 := by rw [hs]; ring
          rw [this]; exact dvd_sub hzs (dvd_pow hzq two_ne_zero)
        exact hz.not_isUnit (hpq.isUnit_of_dvd' (hz.dvd_of_dvd_pow this) hzq)
  obtain ⟨A, B, hA, hB, hAB, hABpq, hcase⟩ := split_three h1pos h2pos hcop hprod
  rw [abs_of_pos hpq0] at hABpq
  have hpq_even : Even (p * q) := by
    rcases Int.even_or_odd p with hpe | hpo
    · exact hpe.mul_right q
    · have : Even q := by
        have := hodd.sub_odd hpo
        rwa [add_sub_cancel_left] at this
      exact this.mul_left p
  have hs4 : s % 4 = 1 := by
    rcases Int.even_or_odd p with hpe | hpo <;> rcases Int.even_or_odd q with hqe | hqo
    · exact absurd hodd (Int.not_odd_iff_even.2 (hpe.add hqe))
    · have := even_sq_mod_four hpe; have := odd_sq_mod_four hqo; omega
    · have := odd_sq_mod_four hpo; have := even_sq_mod_four hqe; omega
    · exact absurd hodd (Int.not_odd_iff_even.2 (hpo.add_odd hqo))
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · have hsAB : s = 3 * A ^ 2 - B ^ 2 := by linarith
    have hABe : Even (A * B) := hABpq ▸ hpq_even
    rcases Int.even_or_odd A with hAe | hAo <;> rcases Int.even_or_odd B with hBe | hBo
    · exact not_even_even hAB hAe hBe
    · have := even_sq_mod_four hAe; have := odd_sq_mod_four hBo; omega
    · have := odd_sq_mod_four hAo; have := even_sq_mod_four hBe; omega
    · exact absurd hABe (Int.not_even_iff_odd.2 (hAo.mul hBo))
  have hsAB : s = B ^ 2 - 3 * A ^ 2 := by linarith
  have hNAB : N = B ^ 2 + 3 * A ^ 2 := by linarith
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl, rfl, rfl, rfl⟩ := four_numbers hp hq hA hABpq.symm
  have h' : (a * c) ^ 2 + (b * d) ^ 2 = (c * d) ^ 2 - 3 * (a * b) ^ 2 := hs.symm.trans hsAB
  have key : d ^ 2 * (c ^ 2 - b ^ 2) = a ^ 2 * (c ^ 2 + 3 * b ^ 2) := by
    linear_combination (-1 : ℤ) * h'
  have had : IsCoprime a d := hpq.of_mul_left_left.of_mul_right_right
  have hcb : IsCoprime c b := hpq.of_mul_left_right.of_mul_right_left
  have hab' : IsCoprime a b := hpq.of_mul_left_left.of_mul_right_left
  have hdvd : a ^ 2 ∣ d ^ 2 * (c ^ 2 - b ^ 2) := Dvd.intro _ key.symm
  obtain ⟨t, ht⟩ := (had.pow : IsCoprime (a ^ 2) (d ^ 2)).dvd_of_dvd_mul_left hdvd
  have ht2 : c ^ 2 + 3 * b ^ 2 = d ^ 2 * t := by
    have : a ^ 2 * (c ^ 2 + 3 * b ^ 2) = a ^ 2 * (d ^ 2 * t) := by
      linear_combination -key + d ^ 2 * ht
    exact mul_left_cancel₀ (pow_ne_zero 2 ha.ne') this
  have hb4 : 4 * b ^ 2 = t * (d ^ 2 - a ^ 2) := by linear_combination ht2 - ht
  have hc4 : 4 * c ^ 2 = t * (3 * a ^ 2 + d ^ 2) := by linear_combination 3 * ht + ht2
  obtain ⟨u, v, huv⟩ := (hcb.symm.pow : IsCoprime (b ^ 2) (c ^ 2))
  have ht4 : t ∣ 4 := ⟨u * (d ^ 2 - a ^ 2) + v * (3 * a ^ 2 + d ^ 2), by
    linear_combination -4 * huv + u * hb4 + v * hc4⟩
  have htpos : 0 < t := by
    by_contra hneg
    have : d ^ 2 * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) (not_lt.1 hneg)
    nlinarith [pow_pos hc 2, sq_nonneg b]
  have hdN : d < N := by
    have h1 : d ≤ c * d := le_mul_of_one_le_left hd.le (by omega)
    have h2 : c * d ≤ (c * d) ^ 2 := le_self_pow₀ (by have := mul_pos hc hd; omega) two_ne_zero
    have h3 : 0 < (a * b) ^ 2 := by positivity
    linarith
  exact G_core ihG ihF ha hb hc hd hab' hcb ht ht2 htpos ht4 hdN

theorem odd_sq_zmod8 {x : ℤ} (hx : Odd x) : ((x : ZMod 8)) ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  push_cast
  generalize (k : ZMod 8) = K
  revert K
  decide

/-- The sign `+` branch of the even `F` step: `x² = (b² − a²)(b² + 3a²)` gives a smaller `G`
solution. -/
theorem F_even_plus {N x a b : ℤ}
    (ihG : ∀ M : ℤ, 0 < M → M < N → ∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q →
      Odd (p + q) → G p q ≠ M ^ 2)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hab : IsCoprime a b)
    (hx2 : x ^ 2 = (b ^ 2 - a ^ 2) * (b ^ 2 + 3 * a ^ 2)) (hxo : Odd x)
    (hN : N = 3 * a ^ 4 + b ^ 4) : False := by
  set f₁ := b ^ 2 - a ^ 2 with hf₁
  set f₂ := b ^ 2 + 3 * a ^ 2 with hf₂
  have hf2 : 0 < f₂ := by positivity
  have hf1 : 0 < f₁ := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hf2.le (not_lt.1 hneg)
    nlinarith [pow_pos hx 2]
  have hodd2 : Odd (f₁ * f₂) := hx2 ▸ hxo.pow
  obtain ⟨hf1o, -⟩ := Int.odd_mul.1 hodd2
  have hcopf : IsCoprime f₁ f₂ := by
    apply isCoprime_of_prime_dvd (by omega)
    intro z hz hz1 hz2
    have hz4a : z ∣ 4 * a ^ 2 := by
      have : 4 * a ^ 2 = f₂ - f₁ := by rw [hf₁, hf₂]; ring
      rw [this]; exact dvd_sub hz2 hz1
    have hz4b : z ∣ 4 * b ^ 2 := by
      have : 4 * b ^ 2 = 3 * f₁ + f₂ := by rw [hf₁, hf₂]; ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hz1 3) hz2
    have hz2' : ¬ z ∣ 2 := by
      intro h2
      obtain ⟨k, hk⟩ := hf1o
      have : z ∣ 1 := by
        have : (1:ℤ) = f₁ - 2 * k := by omega
        rw [this]; exact dvd_sub hz1 (dvd_mul_of_dvd_left h2 k)
      exact hz.not_isUnit (isUnit_of_dvd_one this)
    have hz4 : ¬ z ∣ 4 := by
      intro h
      have h' : z ∣ 2 * 2 := by norm_num; exact h
      rcases hz.dvd_mul.1 h' with h | h <;> exact hz2' h
    have hza := hz.dvd_of_dvd_pow ((hz.dvd_mul.1 hz4a).resolve_left hz4)
    have hzb := hz.dvd_of_dvd_pow ((hz.dvd_mul.1 hz4b).resolve_left hz4)
    exact hz.not_isUnit (hab.isUnit_of_dvd' hza hzb)
  obtain ⟨c₀, hc0, hfc⟩ := sq_of_pos_coprime hf1 hcopf hx2.symm
  obtain ⟨e₀, he0, hfe⟩ := sq_of_pos_coprime hf2 hcopf.symm (by rw [mul_comm]; exact hx2.symm)
  have hf1' : f₁ % 2 = 1 := Int.odd_iff.1 hf1o
  have hae : Even a := by
    rcases Int.even_or_odd a with hae | hao
    · exact hae
    · exfalso
      have h1 := odd_sq_mod_four hao
      have h2 := sq_mod_four c₀
      rcases Int.even_or_odd b with hbe | hbo
      · have h3 := even_sq_mod_four hbe; omega
      · have h3 := odd_sq_mod_four hbo; omega
  have hc0o : Odd c₀ := by
    have : Odd (c₀ ^ 2) := hfc ▸ hf1o
    exact (Int.odd_pow.1 this).resolve_right (by norm_num)
  have hpt : PythagoreanTriple c₀ a b := by
    unfold PythagoreanTriple; linear_combination -hfc
  have hcop0 : IsCoprime c₀ a := by
    apply isCoprime_of_prime_dvd (by omega)
    intro z hz hzc hza
    have : z ∣ b ^ 2 := by
      have : b ^ 2 = c₀ ^ 2 + a ^ 2 := by linear_combination hfc
      rw [this]; exact dvd_add (dvd_pow hzc two_ne_zero) (dvd_pow hza two_ne_zero)
    exact hz.not_isUnit (hab.isUnit_of_dvd' hza (hz.dvd_of_dvd_pow this))
  obtain ⟨r, s, hcr, har, hbr, hgr, hpar, hr0⟩ :=
    hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.1 hcop0) (Int.odd_iff.1 hc0o) hb
  obtain ⟨hr, hs⟩ := pos_pos_of_two_mul_pos hr0 (har ▸ ha)
  have hG' : G r s = e₀ ^ 2 := by
    unfold G; rw [← hfe, hf₂, har, hbr]; ring
  have hb2 : 2 ≤ b := by nlinarith [pow_pos hc0 2, pow_pos ha 2]
  have hlt : e₀ < N := by
    have h1 : e₀ ≤ e₀ ^ 2 := le_self_pow₀ (by omega) two_ne_zero
    have h2 : b ^ 2 < b ^ 4 := by nlinarith [pow_pos hb 2]
    have h3 : a ^ 2 ≤ a ^ 4 := by nlinarith [pow_pos ha 2]
    rw [← hfe, hf₂] at h1
    linarith
  exact ihG e₀ he0 hlt r s hr hs (Int.isCoprime_iff_gcd_eq_one.2 hgr)
    (Int.odd_iff.2 (by omega)) hG'

/-- The even case of the `F` step: `F(x, 2y₁) = N²` with `x` odd gives a smaller `G` solution. -/
theorem F_step_even {N x y₁ : ℤ}
    (ihG : ∀ M : ℤ, 0 < M → M < N → ∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q →
      Odd (p + q) → G p q ≠ M ^ 2)
    (hN : 0 < N) (hx : 0 < x) (hy₁ : 0 < y₁)
    (hxo : Odd x) (hxy : IsCoprime x (2 * y₁)) (hF : F x (2 * y₁) = N ^ 2) : False := by
  set w := x ^ 2 - 2 * y₁ ^ 2 with hw
  have hN2 : N ^ 2 = w ^ 2 + 12 * (y₁ ^ 2) ^ 2 := by rw [← hF, hw]; unfold F; ring
  have hwo : Odd w := by rw [hw]; exact (hxo.pow).sub_even ⟨y₁ ^ 2, by ring⟩
  have hNo : Odd N := by
    have : Odd (N ^ 2) := by rw [hN2]; exact (hwo.pow).add_even ⟨6 * (y₁ ^ 2) ^ 2, by ring⟩
    exact (Int.odd_pow.1 this).resolve_right (by norm_num)
  obtain ⟨h₁, hh₁⟩ : (2:ℤ) ∣ N - w := (hNo.sub_odd hwo).two_dvd
  obtain ⟨h₂, hh₂⟩ : (2:ℤ) ∣ N + w := (hNo.add_odd hwo).two_dvd
  have hprod : h₁ * h₂ = 3 * (y₁ ^ 2) ^ 2 := by
    have : 4 * (h₁ * h₂) = 4 * (3 * (y₁ ^ 2) ^ 2) := by
      linear_combination (-(N + w)) * hh₁ + (-2 * h₁) * hh₂ + hN2
    linarith
  have hsum : N = h₁ + h₂ := by linarith
  have hwh : w = h₂ - h₁ := by linarith
  have hprodpos : 0 < h₁ * h₂ := by rw [hprod]; positivity
  have h1pos : 0 < h₁ := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ h₂ by linarith) (not_lt.1 hneg)
    linarith [mul_comm h₁ h₂]
  have h2pos : 0 < h₂ := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos h1pos.le (not_lt.1 hneg)
    linarith
  have h3w : ¬ (3:ℤ) ∣ w := by
    intro h3
    obtain ⟨h3x, h3y⟩ := three_dvd_of_sq_sub_two_sq h3
    exact Int.prime_three.not_isUnit (hxy.isUnit_of_dvd' h3x (dvd_mul_of_dvd_right h3y 2))
  have hcop : IsCoprime h₁ h₂ := by
    apply isCoprime_of_prime_dvd (by omega)
    intro z hz hz1 hz2
    have hzw : z ∣ w := by rw [hwh]; exact dvd_sub hz2 hz1
    have hz3 : z ∣ 3 * (y₁ ^ 2) ^ 2 := by rw [← hprod]; exact dvd_mul_of_dvd_left hz1 _
    rcases hz.dvd_mul.1 hz3 with hz3 | hzy
    · exact hz.not_isUnit
        (((Int.prime_three.irreducible.coprime_iff_not_dvd).2 h3w).isUnit_of_dvd' hz3 hzw)
    · have hzy1 : z ∣ y₁ := hz.dvd_of_dvd_pow (hz.dvd_of_dvd_pow hzy)
      have hzx : z ∣ x := by
        have hx2 : x ^ 2 = w + 2 * y₁ ^ 2 := by rw [hw]; ring
        have : z ∣ x ^ 2 := by
          rw [hx2]; exact dvd_add hzw (dvd_mul_of_dvd_right (dvd_pow hzy1 two_ne_zero) 2)
        exact hz.dvd_of_dvd_pow this
      exact hz.not_isUnit (hxy.isUnit_of_dvd' hzx (dvd_mul_of_dvd_right hzy1 2))
  obtain ⟨A, B, hA, hB, hAB, hABy, hcase⟩ := split_three h1pos h2pos hcop hprod
  rw [abs_of_pos (by positivity)] at hABy
  obtain ⟨a, ha, rfl⟩ := sq_of_pos_coprime hA hAB hABy
  obtain ⟨b, hb, rfl⟩ := sq_of_pos_coprime hB hAB.symm (by rw [mul_comm]; exact hABy)
  have hab : IsCoprime a b := (IsCoprime.pow_iff two_pos two_pos).1 hAB
  have hx2 : x ^ 2 = w + 2 * (a ^ 2 * b ^ 2) := by rw [hw, ← hABy]; ring
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hx2' : x ^ 2 = (b ^ 2 - a ^ 2) * (b ^ 2 + 3 * a ^ 2) := by rw [hx2, hwh]; ring
    exact F_even_plus ihG hx ha hb hab hx2' hxo (by rw [hsum]; ring)
  · have hx2' : x ^ 2 = (3 * a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2) := by rw [hx2, hwh]; ring
    have h8 := odd_sq_zmod8 hxo
    have hc : ((x ^ 2 : ℤ) : ZMod 8) = (((3 * a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2) : ℤ) : ZMod 8) := by
      rw [hx2']
    push_cast at hc
    exact zmod8_sign_minus (a : ZMod 8) (b : ZMod 8) (hc ▸ h8)

/-- The odd case of the `F` step: `F(x, y)` with `x > y` both odd equals `G((x+y)/2, (x−y)/2)`. -/
theorem F_step_odd {N x y : ℤ}
    (hG0 : ∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q → Odd (p + q) → G p q ≠ N ^ 2)
    (hlt : y < x) (hy : 0 < y) (hxo : Odd x) (hyo : Odd y) (hxy : IsCoprime x y)
    (hF : F x y = N ^ 2) : False := by
  obtain ⟨p, hp⟩ : (2:ℤ) ∣ x + y := (hxo.add_odd hyo).two_dvd
  obtain ⟨q, hq⟩ : (2:ℤ) ∣ x - y := (hxo.sub_odd hyo).two_dvd
  have hx' : x = p + q := by linarith
  have hy' : y = p - q := by linarith
  obtain ⟨u, v, huv⟩ := hxy
  have hcop : IsCoprime p q := ⟨u + v, u - v, by linear_combination huv - u * hx' - v * hy'⟩
  have hGF : G p q = F x y := by rw [hx', hy']; unfold F G; ring
  exact hG0 p q (by linarith) (by linarith) hcop (hx' ▸ hxo) (hGF.trans hF)

/-- `F` is symmetric. -/
theorem F_comm (x y : ℤ) : F x y = F y x := by unfold F; ring

/-- The `F` step. -/
theorem F_step {N : ℤ} (hN : 0 < N)
    (hG0 : ∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q → Odd (p + q) → G p q ≠ N ^ 2)
    (ihG : ∀ M : ℤ, 0 < M → M < N → ∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q →
      Odd (p + q) → G p q ≠ M ^ 2)
    (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y) (hne : x ≠ y) :
    F x y ≠ N ^ 2 := by
  intro hF
  rcases Int.even_or_odd x with hxe | hxo <;> rcases Int.even_or_odd y with hye | hyo
  · exact not_even_even hxy hxe hye
  · obtain ⟨x₁, rfl⟩ := hxe
    have hx₁ : 0 < x₁ := by linarith
    exact F_step_even ihG hN hy hx₁ hyo (by rw [two_mul]; exact hxy.symm)
      (by rw [two_mul, ← F_comm]; exact hF)
  · obtain ⟨y₁, rfl⟩ := hye
    have hy₁ : 0 < y₁ := by linarith
    exact F_step_even ihG hN hx hy₁ hxo (by rw [two_mul]; exact hxy) (by rw [two_mul]; exact hF)
  · rcases lt_or_gt_of_ne hne with h | h
    · exact F_step_odd hG0 h hx hyo hxo hxy.symm (by rw [F_comm]; exact hF)
    · exact F_step_odd hG0 h hy hxo hyo hxy hF

theorem G_pos {p q : ℤ} (hp : 0 < p) : 0 < G p q := by unfold G; positivity

theorem F_pos {x y : ℤ} (hx : 0 < x) : 0 < F x y := by
  have : F x y = (x ^ 2 - y ^ 2) ^ 2 + x ^ 2 * y ^ 2 := by unfold F; ring
  rcases eq_or_ne y 0 with rfl | hy
  · unfold F; simp; positivity
  · rw [this]; have := pow_pos (abs_pos.2 hy) 2; rw [sq_abs] at this; positivity

/-- **No nontrivial `G = □` or `F = □`.** -/
theorem no_FG (n : ℕ) :
    (∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q → Odd (p + q) → G p q ≠ (n : ℤ) ^ 2) ∧
    (∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≠ y → F x y ≠ (n : ℤ) ^ 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun p q hp _ _ _ h => ?_, fun x y hx _ _ _ h => ?_⟩
    · have := G_pos (q := q) hp; rw [h] at this; simp at this
    · have := F_pos (y := y) hx; rw [h] at this; simp at this
  have hN : (0 : ℤ) < n := by exact_mod_cast hn
  have ihG : ∀ M : ℤ, 0 < M → M < n → ∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q →
      Odd (p + q) → G p q ≠ M ^ 2 := by
    intro M hM hMn p q hp hq hpq hodd
    have := (ih M.toNat (by omega)).1 p q hp hq hpq hodd
    rwa [Int.toNat_of_nonneg hM.le] at this
  have ihF : ∀ M : ℤ, 0 < M → M < n → ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≠ y →
      F x y ≠ M ^ 2 := by
    intro M hM hMn x y hx hy hxy hne
    have := (ih M.toNat (by omega)).2 x y hx hy hxy hne
    rwa [Int.toNat_of_nonneg hM.le] at this
  have hG0 : ∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q → Odd (p + q) → G p q ≠ (n : ℤ) ^ 2 :=
    fun p q hp hq hpq hodd => G_step hN ihG ihF p q hp hq hpq hodd
  exact ⟨hG0, fun x y hx hy hxy hne => F_step hN hG0 ihG x y hx hy hxy hne⟩

/-- `no_FG` for integer values. -/
theorem no_G {p q e : ℤ} (hp : 0 < p) (hq : 0 < q) (hpq : IsCoprime p q) (hodd : Odd (p + q))
    (he : 0 ≤ e) (h : G p q = e ^ 2) : False := by
  have := (no_FG e.toNat).1 p q hp hq hpq hodd
  rw [Int.toNat_of_nonneg he] at this
  exact this h

/-- `no_FG` for integer values. -/
theorem no_F {x y e : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y) (hne : x ≠ y)
    (he : 0 ≤ e) (h : F x y = e ^ 2) : False := by
  have := (no_FG e.toNat).2 x y hx hy hxy hne
  rw [Int.toNat_of_nonneg he] at this
  exact this h

/-- **Lemma K.** For coprime `β, γ > 0`, `(γ² − β²)(γ² + 3β²)` is a square only if `β = γ`. -/
theorem lemmaK {β γ x : ℤ} (hβ : 0 < β) (hγ : 0 < γ) (hβγ : IsCoprime β γ)
    (h : (γ ^ 2 - β ^ 2) * (γ ^ 2 + 3 * β ^ 2) = x ^ 2) : β = γ := by
  by_contra hne
  have hf2 : 0 < γ ^ 2 + 3 * β ^ 2 := by positivity
  rcases Int.even_or_odd β with hβe | hβo <;> rcases Int.even_or_odd γ with hγe | hγo
  · exact not_even_even hβγ hβe hγe
  · -- opposite parity: `x` is odd and `F_even_plus` gives a `G` solution
    have hf1o : Odd (γ ^ 2 - β ^ 2) := (hγo.pow).sub_even (hβe.pow_of_ne_zero two_ne_zero)
    have hf2o : Odd (γ ^ 2 + 3 * β ^ 2) := (hγo.pow).add_even ((hβe.pow_of_ne_zero two_ne_zero).mul_left 3)
    have hxo : Odd x := by
      have : Odd (x ^ 2) := h ▸ hf1o.mul hf2o
      exact (Int.odd_pow.1 this).resolve_right (by norm_num)
    have hx0 : x ≠ 0 := by rintro rfl; simp at hxo
    have ihG : ∀ M : ℤ, 0 < M → M < 3 * β ^ 4 + γ ^ 4 → ∀ p q : ℤ, 0 < p → 0 < q →
        IsCoprime p q → Odd (p + q) → G p q ≠ M ^ 2 :=
      fun M hM _ p q hp hq hpq hodd hG => no_G hp hq hpq hodd hM.le hG
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · exact F_even_plus ihG (neg_pos.2 hneg) hβ hγ hβγ (by rw [neg_sq]; exact h.symm) hxo.neg rfl
    · exact F_even_plus ihG hpos hβ hγ hβγ h.symm hxo rfl
  · -- `β` odd, `γ` even: `γ² − β² ≡ 3 (mod 4)` but the product is a square
    have h1 := odd_sq_mod_four hβo
    have h2 := even_sq_mod_four hγe
    have hf1o : Odd (γ ^ 2 - β ^ 2) := (hγe.pow_of_ne_zero two_ne_zero).sub_odd (hβo.pow)
    have hf2o : Odd (γ ^ 2 + 3 * β ^ 2) := (hγe.pow_of_ne_zero two_ne_zero).add_odd ((by decide : Odd (3:ℤ)).mul (hβo.pow))
    have hxo : Odd x := by
      have : Odd (x ^ 2) := h ▸ hf1o.mul hf2o
      exact (Int.odd_pow.1 this).resolve_right (by norm_num)
    have hx2 := odd_sq_mod_four hxo
    have hf1pos : 0 < γ ^ 2 - β ^ 2 := by
      by_contra hneg
      have := mul_nonpos_of_nonneg_of_nonpos hf2.le (not_lt.1 hneg)
      have := pow_pos (show 0 < |x| from abs_pos.2 (by rintro rfl; simp at hxo)) 2
      rw [sq_abs] at this
      linarith [mul_comm (γ ^ 2 - β ^ 2) (γ ^ 2 + 3 * β ^ 2)]
    -- `γ² − β²` and `γ² + 3β²` are coprime squares; `c² = γ² − β² ≡ 3 (mod 4)`
    have hcop : IsCoprime (γ ^ 2 - β ^ 2) (γ ^ 2 + 3 * β ^ 2) := by
      apply isCoprime_of_prime_dvd (by omega)
      intro z hz hz1 hz2
      have hz4a : z ∣ 4 * β ^ 2 := by
        have : 4 * β ^ 2 = (γ ^ 2 + 3 * β ^ 2) - (γ ^ 2 - β ^ 2) := by ring
        rw [this]; exact dvd_sub hz2 hz1
      have hz4b : z ∣ 4 * γ ^ 2 := by
        have : 4 * γ ^ 2 = 3 * (γ ^ 2 - β ^ 2) + (γ ^ 2 + 3 * β ^ 2) := by ring
        rw [this]; exact dvd_add (dvd_mul_of_dvd_right hz1 3) hz2
      have hz2' : ¬ z ∣ 2 := by
        intro h2
        obtain ⟨k, hk⟩ := hf1o
        have : z ∣ 1 := by
          have : (1:ℤ) = (γ ^ 2 - β ^ 2) - 2 * k := by omega
          rw [this]; exact dvd_sub hz1 (dvd_mul_of_dvd_left h2 k)
        exact hz.not_isUnit (isUnit_of_dvd_one this)
      have hz4 : ¬ z ∣ 4 := by
        intro h
        have h' : z ∣ 2 * 2 := by norm_num; exact h
        rcases hz.dvd_mul.1 h' with h | h <;> exact hz2' h
      have hza := hz.dvd_of_dvd_pow ((hz.dvd_mul.1 hz4a).resolve_left hz4)
      have hzb := hz.dvd_of_dvd_pow ((hz.dvd_mul.1 hz4b).resolve_left hz4)
      exact hz.not_isUnit (hβγ.isUnit_of_dvd' hza hzb)
    obtain ⟨c, -, hc⟩ := sq_of_pos_coprime hf1pos hcop h
    have := sq_mod_four c
    omega
  · -- both odd: `γ = R + S`, `β = R − S`, and `F(ρ, σ)` is a square
    obtain ⟨R, hR⟩ : (2:ℤ) ∣ γ + β := (hγo.add_odd hβo).two_dvd
    obtain ⟨S, hS⟩ : (2:ℤ) ∣ γ - β := (hγo.sub_odd hβo).two_dvd
    have hγ' : γ = R + S := by linarith
    have hβ' : β = R - S := by linarith
    have hT : (γ ^ 2 - β ^ 2) * (γ ^ 2 + 3 * β ^ 2) = 16 * ((R * S) * (R ^ 2 - R * S + S ^ 2)) := by
      rw [hγ', hβ']; ring
    obtain ⟨x', rfl⟩ : (4:ℤ) ∣ x := by
      have : (4:ℤ) ^ 2 ∣ x ^ 2 := by
        rw [← h, hT]; exact ⟨R * S * (R ^ 2 - R * S + S ^ 2), by norm_num⟩
      exact (Int.pow_dvd_pow_iff two_ne_zero).1 this
    have hprod : (R * S) * (R ^ 2 - R * S + S ^ 2) = x' ^ 2 := by
      have : 16 * ((R * S) * (R ^ 2 - R * S + S ^ 2)) = 16 * x' ^ 2 := by rw [← hT, h]; ring
      linarith
    obtain ⟨u, v, huv⟩ := hβγ
    have hcopRS : IsCoprime R S := ⟨u + v, v - u, by linear_combination huv - u * hβ' - v * hγ'⟩
    have hR0 : 0 < R := by linarith
    have hS0 : 0 < S := by
      have : β < γ := by
        rcases lt_trichotomy β γ with hlt | heq | hgt
        · exact hlt
        · exact absurd heq hne
        · exfalso
          have h1 : γ ^ 2 - β ^ 2 < 0 := by nlinarith
          have h2 : (γ ^ 2 - β ^ 2) * (γ ^ 2 + 3 * β ^ 2) < 0 := mul_neg_of_neg_of_pos h1 hf2
          nlinarith [sq_nonneg (4 * x')]
      linarith
    have hT0 : 0 < R ^ 2 - R * S + S ^ 2 := by nlinarith [sq_nonneg (R - S)]
    have hcopT : IsCoprime (R * S) (R ^ 2 - R * S + S ^ 2) := by
      apply IsCoprime.mul_left
      · apply isCoprime_of_prime_dvd (by omega)
        intro z hz hzR hzT
        have : z ∣ S ^ 2 := by
          have : S ^ 2 = (R ^ 2 - R * S + S ^ 2) - R * (R - S) := by ring
          rw [this]; exact dvd_sub hzT (dvd_mul_of_dvd_left hzR _)
        exact hz.not_isUnit (hcopRS.isUnit_of_dvd' hzR (hz.dvd_of_dvd_pow this))
      · apply isCoprime_of_prime_dvd (by omega)
        intro z hz hzS hzT
        have : z ∣ R ^ 2 := by
          have : R ^ 2 = (R ^ 2 - R * S + S ^ 2) - S * (S - R) := by ring
          rw [this]; exact dvd_sub hzT (dvd_mul_of_dvd_left hzS _)
        exact hz.not_isUnit (hcopRS.isUnit_of_dvd' (hz.dvd_of_dvd_pow this) hzS)
    obtain ⟨k, -, hk⟩ := sq_of_pos_coprime (mul_pos hR0 hS0) hcopT hprod
    obtain ⟨e, he, he'⟩ := sq_of_pos_coprime hT0 hcopT.symm (by rw [mul_comm]; exact hprod)
    obtain ⟨ρ, hρ, hRρ⟩ := sq_of_pos_coprime hR0 hcopRS hk
    obtain ⟨σ, hσ, hSσ⟩ := sq_of_pos_coprime hS0 hcopRS.symm (by rw [mul_comm]; exact hk)
    have hF : F ρ σ = e ^ 2 := by rw [← he', hRρ, hSσ]; unfold F; ring
    have hne' : ρ ≠ σ := by
      intro h'
      have : β = 0 := by rw [hβ', hRρ, hSσ, h', sub_self]
      omega
    rw [hRρ, hSσ] at hcopRS
    exact no_F hρ hσ ((IsCoprime.pow_iff two_pos two_pos).1 hcopRS) hne' he.le hF



/-- The `ε = +` case: `α²(γ² − 3β²) + 4αβγδ − δ²(γ² + β²) = 0` forces `β = γ = 1`, `α = δ`. -/
theorem plus_case {α β γ δ : ℤ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : δ ≠ 0)
    (hβγ : IsCoprime β γ)
    (heq : α ^ 2 * (γ ^ 2 - 3 * β ^ 2) + 4 * α * β * γ * δ - δ ^ 2 * (γ ^ 2 + β ^ 2) = 0) :
    β = 1 ∧ γ = 1 ∧ α = δ := by
  have hX : ((γ ^ 2 - 3 * β ^ 2) * α + 2 * β * γ * δ) ^ 2 =
      δ ^ 2 * ((γ ^ 2 - β ^ 2) * (γ ^ 2 + 3 * β ^ 2)) := by
    linear_combination (γ ^ 2 - 3 * β ^ 2) * heq
  obtain ⟨x, hx⟩ : δ ∣ (γ ^ 2 - 3 * β ^ 2) * α + 2 * β * γ * δ :=
    (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨_, hX⟩
  have hK : (γ ^ 2 - β ^ 2) * (γ ^ 2 + 3 * β ^ 2) = x ^ 2 := by
    have h2 : δ ^ 2 * ((γ ^ 2 - β ^ 2) * (γ ^ 2 + 3 * β ^ 2)) = δ ^ 2 * x ^ 2 := by
      rw [← hX, hx]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hδ) h2
  have hbg := lemmaK hβ hγ hβγ hK
  subst hbg
  have hu : IsUnit β := isCoprime_self.1 hβγ
  have hb1 : β = 1 := by
    rcases Int.isUnit_iff.1 hu with h | h
    · exact h
    · omega
  subst hb1
  have h2 : 2 * (α - δ) ^ 2 = 0 := by linear_combination -heq
  have : (α - δ) ^ 2 = 0 := by linarith
  have h3 : α - δ = 0 := (pow_eq_zero_iff two_ne_zero).1 this
  exact ⟨rfl, rfl, by linarith⟩

/-- The `ε = −` case: `α²(γ² + 3β²) + 4αβγδ + δ²(γ² − β²) = 0` gives `β = γ = 1`, `δ = −α`,
or a smaller solution `(r, s)` with `2Q² = β² + γ²`. -/
theorem minus_case {α β γ δ : ℤ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : δ ≠ 0)
    (hβγ : IsCoprime β γ)
    (heq : α ^ 2 * (γ ^ 2 + 3 * β ^ 2) + 4 * α * β * γ * δ + δ ^ 2 * (γ ^ 2 - β ^ 2) = 0)
    (ih : ∀ Q : ℤ, 0 < Q → 2 * Q ^ 2 = β ^ 2 + γ ^ 2 → ∀ r s P : ℤ, 0 < r → s ≠ 0 →
      IsCoprime r s → r ^ 2 + s ^ 2 = Q ^ 2 → r ^ 2 + 4 * r * s + s ^ 2 = P ^ 2 → False) :
    β = 1 ∧ γ = 1 ∧ δ = -α := by
  have hX : ((γ ^ 2 + 3 * β ^ 2) * α + 2 * β * γ * δ) ^ 2 =
      δ ^ 2 * ((3 * β ^ 2 - γ ^ 2) * (β ^ 2 + γ ^ 2)) := by
    linear_combination (γ ^ 2 + 3 * β ^ 2) * heq
  obtain ⟨x, hx⟩ : δ ∣ (γ ^ 2 + 3 * β ^ 2) * α + 2 * β * γ * δ :=
    (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨_, hX⟩
  have hK : (3 * β ^ 2 - γ ^ 2) * (β ^ 2 + γ ^ 2) = x ^ 2 := by
    have h2 : δ ^ 2 * ((3 * β ^ 2 - γ ^ 2) * (β ^ 2 + γ ^ 2)) = δ ^ 2 * x ^ 2 := by
      rw [← hX, hx]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hδ) h2
  rcases Int.even_or_odd β with hβe | hβo <;> rcases Int.even_or_odd γ with hγe | hγo
  · exact (not_even_even hβγ hβe hγe).elim
  · exfalso
    have h1 := even_sq_mod_four hβe
    have h2 := odd_sq_mod_four hγo
    have hA : (3 * β ^ 2 - γ ^ 2) % 4 = 3 := by omega
    have hB : (β ^ 2 + γ ^ 2) % 4 = 1 := by omega
    have : x ^ 2 % 4 = 3 := by rw [← hK, Int.mul_emod, hA, hB]; norm_num
    have := sq_mod_four x
    omega
  · exfalso
    have h1 := odd_sq_mod_four hβo
    have h2 := even_sq_mod_four hγe
    have hA : (3 * β ^ 2 - γ ^ 2) % 4 = 3 := by omega
    have hB : (β ^ 2 + γ ^ 2) % 4 = 1 := by omega
    have : x ^ 2 % 4 = 3 := by rw [← hK, Int.mul_emod, hA, hB]; norm_num
    have := sq_mod_four x
    omega
  · -- both odd: `β = r + s`, `γ = r − s`
    obtain ⟨r, hr⟩ : (2:ℤ) ∣ β + γ := (hβo.add_odd hγo).two_dvd
    obtain ⟨s, hs⟩ : (2:ℤ) ∣ β - γ := (hβo.sub_odd hγo).two_dvd
    have hβ' : β = r + s := by linarith
    have hγ' : γ = r - s := by linarith
    have hT : (3 * β ^ 2 - γ ^ 2) * (β ^ 2 + γ ^ 2) =
        4 * ((r ^ 2 + s ^ 2) * (r ^ 2 + 4 * r * s + s ^ 2)) := by
      rw [hβ', hγ']; ring
    obtain ⟨x', rfl⟩ : (2:ℤ) ∣ x := by
      have : (2:ℤ) ^ 2 ∣ x ^ 2 := by
        rw [← hK, hT]; exact ⟨(r ^ 2 + s ^ 2) * (r ^ 2 + 4 * r * s + s ^ 2), by norm_num⟩
      exact (Int.pow_dvd_pow_iff two_ne_zero).1 this
    have hprod : (r ^ 2 + s ^ 2) * (r ^ 2 + 4 * r * s + s ^ 2) = x' ^ 2 := by
      have : 4 * ((r ^ 2 + s ^ 2) * (r ^ 2 + 4 * r * s + s ^ 2)) = 4 * x' ^ 2 := by
        rw [← hT, hK]; ring
      linarith
    obtain ⟨a, b, hab⟩ := hβγ
    have hrs : IsCoprime r s := ⟨a + b, a - b, by linear_combination hab - a * hβ' - b * hγ'⟩
    have hr0 : 0 < r := by linarith
    by_cases hs0 : s = 0
    · subst hs0
      have hr1 : r = 1 := by
        rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hrs) with h | h
        · exact h
        · omega
      have hb : β = 1 := by linarith
      have hg : γ = 1 := by linarith
      subst hb hg
      refine ⟨rfl, rfl, ?_⟩
      have h4 : 4 * α * (α + δ) = 0 := by linear_combination heq
      have hα4 : 4 * α ≠ 0 := by positivity
      have := (mul_eq_zero.1 h4).resolve_left hα4
      linarith
    · -- `r` and `s` have opposite parity, so `r² + s²` is odd
      have hodd : Odd (r ^ 2 + s ^ 2) := by
        have : r ^ 2 + s ^ 2 = β ^ 2 - 2 * (r * s) := by rw [hβ']; ring
        rw [this]; exact hβo.pow.sub_even (even_two_mul _)
      have hQpos : 0 < r ^ 2 + s ^ 2 := by positivity
      have hcop : IsCoprime (r ^ 2 + s ^ 2) (r ^ 2 + 4 * r * s + s ^ 2) := by
        apply isCoprime_of_prime_dvd (by omega)
        intro z hz hz1 hz2
        have hz4 : z ∣ 4 * (r * s) := by
          have : 4 * (r * s) = (r ^ 2 + 4 * r * s + s ^ 2) - (r ^ 2 + s ^ 2) := by ring
          rw [this]; exact dvd_sub hz2 hz1
        have hz2' : ¬ z ∣ 2 := by
          intro h2
          obtain ⟨k, hk⟩ := hodd
          have : z ∣ 1 := by
            have : (1:ℤ) = (r ^ 2 + s ^ 2) - 2 * k := by omega
            rw [this]; exact dvd_sub hz1 (dvd_mul_of_dvd_left h2 k)
          exact hz.not_isUnit (isUnit_of_dvd_one this)
        have hz4' : ¬ z ∣ 4 := by
          intro h
          have h' : z ∣ 2 * 2 := by norm_num; exact h
          rcases hz.dvd_mul.1 h' with h | h <;> exact hz2' h
        rcases hz.dvd_mul.1 ((hz.dvd_mul.1 hz4).resolve_left hz4') with hzr | hzs
        · have : z ∣ s ^ 2 := by
            have : s ^ 2 = (r ^ 2 + s ^ 2) - r * r := by ring
            rw [this]; exact dvd_sub hz1 (dvd_mul_of_dvd_left hzr _)
          exact hz.not_isUnit (hrs.isUnit_of_dvd' hzr (hz.dvd_of_dvd_pow this))
        · have : z ∣ r ^ 2 := by
            have : r ^ 2 = (r ^ 2 + s ^ 2) - s * s := by ring
            rw [this]; exact dvd_sub hz1 (dvd_mul_of_dvd_left hzs _)
          exact hz.not_isUnit (hrs.isUnit_of_dvd' (hz.dvd_of_dvd_pow this) hzs)
      obtain ⟨Q, hQ, hQ'⟩ := sq_of_pos_coprime hQpos hcop hprod
      have hP0 : 0 ≤ r ^ 2 + 4 * r * s + s ^ 2 := by
        by_contra hneg
        have := mul_neg_of_pos_of_neg hQpos (not_le.1 hneg)
        nlinarith [sq_nonneg x']
      obtain ⟨P, hP⟩ : ∃ P : ℤ, r ^ 2 + 4 * r * s + s ^ 2 = P ^ 2 := by
        rcases hP0.lt_or_eq with hlt | heq0
        · obtain ⟨P, -, hP⟩ := sq_of_pos_coprime hlt hcop.symm (by rw [mul_comm]; exact hprod)
          exact ⟨P, hP⟩
        · exact ⟨0, by rw [← heq0]; ring⟩
      exact (ih Q hQ (by rw [← hQ', hβ', hγ']; ring) r s P hr0 hs0 hrs hQ' hP).elim

/-- `T = u + 2v` and `d² = T² − 3v²` with `u, v` coprime: `T` and `d` are coprime. -/
theorem T_d_coprime {u v T d : ℤ} (huv : IsCoprime u v) (hT : T = u + 2 * v)
    (hd : d ^ 2 = T ^ 2 - 3 * v ^ 2) : IsCoprime T d := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨rfl, rfl⟩
    have hv2 : v ^ 2 = 0 := by linarith
    have hv : v = 0 := (pow_eq_zero_iff two_ne_zero).1 hv2
    have hu : u = 0 := by linarith
    subst hu hv
    exact not_isCoprime_zero_zero huv
  · intro z hz hzT hzd
    have hu' : u = T - 2 * v := by linarith
    have h3 : z ∣ 3 * (v * v) := by
      have : 3 * (v * v) = T * T - d * d := by linear_combination hd
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hzT _) (dvd_mul_of_dvd_left hzd _)
    rcases hz.dvd_mul.1 h3 with hz3 | hzv
    · have h3z : (3:ℤ) ∣ z := (hz.associated_of_dvd Int.prime_three hz3).symm.dvd
      obtain ⟨t, ht⟩ := h3z.trans hzT
      obtain ⟨e, he⟩ := h3z.trans hzd
      have hv3 : v ^ 2 = 3 * (t ^ 2 - e ^ 2) := by
        have : 3 * v ^ 2 = 3 * (3 * (t ^ 2 - e ^ 2)) := by
          rw [show 3 * v ^ 2 = T ^ 2 - d ^ 2 by linarith, ht, he]; ring
        linarith
      have h3v : (3:ℤ) ∣ v := Int.prime_three.dvd_of_dvd_pow ⟨_, hv3⟩
      have h3u : (3:ℤ) ∣ u := by
        rw [hu', ht]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h3v _)
      exact Int.prime_three.not_isUnit (huv.isUnit_of_dvd' h3u h3v)
    · have hzv : z ∣ v := (hz.dvd_mul.1 hzv).elim id id
      have hzu : z ∣ u := by
        rw [hu']; exact dvd_sub hzT (dvd_mul_of_dvd_right hzv _)
      exact hz.not_isUnit (huv.isUnit_of_dvd' hzu hzv)

/-- `T² − d² = 12 (mn)²` split into `{3A², B²}`, with the sign of `T`. -/
theorem T_split {T d m n : ℤ} (hTd : IsCoprime T d) (hTo : Odd T) (hdo : Odd d) (hd0 : 0 ≤ d)
    (hmn : m * n ≠ 0) (h : T ^ 2 - d ^ 2 = 12 * (m * n) ^ 2) :
    ∃ A B : ℤ, 0 < A ∧ 0 < B ∧ IsCoprime A B ∧ A * B = |m * n| ∧
      (T = 3 * A ^ 2 + B ^ 2 ∨ T = -(3 * A ^ 2 + B ^ 2)) := by
  obtain ⟨h₁, hh1⟩ : (2:ℤ) ∣ T - d := (hTo.sub_odd hdo).two_dvd
  obtain ⟨h₂, hh2⟩ : (2:ℤ) ∣ T + d := (hTo.add_odd hdo).two_dvd
  have hprod : h₁ * h₂ = 3 * (m * n) ^ 2 := by
    have e1 : 4 * (h₁ * h₂) = 4 * (3 * (m * n) ^ 2) := by
      linear_combination h - (T + d) * hh1 - 2 * h₁ * hh2
    exact mul_left_cancel₀ (by norm_num) e1
  have hTh : T = h₁ + h₂ := by linarith
  have hdh : d = h₂ - h₁ := by linarith
  have hcop : IsCoprime h₁ h₂ := by
    obtain ⟨a, b, hab⟩ := hTd
    exact ⟨a - b, a + b, by linear_combination hab - a * hTh - b * hdh⟩
  have hpos : 0 < 3 * (m * n) ^ 2 := by positivity
  have hT0 : T ≠ 0 := by obtain ⟨k, hk⟩ := hTo; omega
  rcases lt_or_gt_of_ne hT0 with hneg | hpos'
  · have h1n : h₁ < 0 := by linarith
    have h2n : h₂ < 0 := by
      by_contra hc
      have : h₁ * h₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1n.le (not_lt.1 hc)
      linarith
    obtain ⟨A, B, hA, hB, hAB, hk, hc⟩ :=
      split_three (neg_pos.2 h1n) (neg_pos.2 h2n) hcop.neg_neg (by rw [neg_mul_neg]; exact hprod)
    refine ⟨A, B, hA, hB, hAB, hk, Or.inr ?_⟩
    rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> linarith
  · have h2p : 0 < h₂ := by linarith
    have h1p : 0 < h₁ := by
      by_contra hc
      have : h₁ * h₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h2p.le
      linarith
    obtain ⟨A, B, hA, hB, hAB, hk, hc⟩ := split_three h1p h2p hcop hprod
    refine ⟨A, B, hA, hB, hAB, hk, Or.inl ?_⟩
    rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> linarith

/-- One descent step for `u` odd. -/
theorem pap_step_odd {N : ℤ} (hN : 0 < N)
    (ih : ∀ Q : ℤ, 0 < Q → Q < N → ∀ r s P : ℤ, 0 < r → s ≠ 0 → IsCoprime r s →
      r ^ 2 + s ^ 2 = Q ^ 2 → r ^ 2 + 4 * r * s + s ^ 2 = P ^ 2 → False)
    {u v M : ℤ} (hu : 0 < u) (huo : Odd u) (hv : v ≠ 0) (huv : IsCoprime u v)
    (h1 : u ^ 2 + v ^ 2 = N ^ 2) (h2 : u ^ 2 + 4 * u * v + v ^ 2 = M ^ 2) : False := by
  have hpt : PythagoreanTriple u v N := by unfold PythagoreanTriple; linear_combination h1
  obtain ⟨m, n, hum, hvn, hNmn, -, -, -⟩ :=
    hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.1 huv) (Int.odd_iff.1 huo) hN
  have hm0 : m ≠ 0 := by rintro rfl; apply hv; rw [hvn]; ring
  have hn0 : n ≠ 0 := by rintro rfl; apply hv; rw [hvn]; ring
  obtain ⟨T, hT⟩ : ∃ T, T = u + 2 * v := ⟨_, rfl⟩
  have hd2 : |M| ^ 2 = T ^ 2 - 3 * v ^ 2 := by rw [sq_abs, ← h2, hT]; ring
  have hTo : Odd T := by rw [hT]; exact huo.add_even (even_two_mul v)
  have hvE : Even v := by rw [hvn]; exact ⟨m * n, by ring⟩
  have hdo : Odd |M| := by
    have : Odd (|M| ^ 2) := by
      rw [hd2]; exact hTo.pow.sub_even ((hvE.pow_of_ne_zero two_ne_zero).mul_left 3)
    exact (Int.odd_pow.1 this).resolve_right (by norm_num)
  obtain ⟨A, B, hA, hB, hcAB, hAB, hTAB⟩ :=
    T_split (T_d_coprime huv hT hd2) hTo hdo (abs_nonneg M) (mul_ne_zero hm0 hn0)
      (by rw [hd2, hvn]; ring)
  obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hm', hn', hA', hB'⟩ :=
    four_numbers (abs_pos.2 hm0) (abs_pos.2 hn0) hA (by rw [← abs_mul, hAB])
  obtain ⟨δ', hδ'sq, hmn'⟩ : ∃ δ' : ℤ, δ' ^ 2 = δ ^ 2 ∧ m * n = α * β * γ * δ' := by
    rcases abs_choice (m * n) with h | h
    · exact ⟨δ, rfl, by rw [← h, abs_mul, hm', hn']; ring⟩
    · refine ⟨-δ, by ring, ?_⟩
      have : m * n = -|m * n| := by linarith
      rw [this, abs_mul, hm', hn']; ring
  have hδ'0 : δ' ≠ 0 := by
    rintro rfl
    have := pow_pos hδ 2
    rw [← hδ'sq] at this
    simp at this
  have hm2 : m ^ 2 = α ^ 2 * γ ^ 2 := by rw [← sq_abs m, hm']; ring
  have hn2 : n ^ 2 = β ^ 2 * δ' ^ 2 := by rw [← sq_abs n, hn', hδ'sq]; ring
  have hTmn : T = m ^ 2 - n ^ 2 + 4 * (m * n) := by rw [hT, hum, hvn]; ring
  have hcopβγ : IsCoprime β γ := by
    rw [hA', hB'] at hcAB; exact hcAB.of_mul_left_right.of_mul_right_left
  have hmn_eq : m ^ 2 = n ^ 2 := by
    rcases hTAB with hTp | hTm
    · have e : m ^ 2 - n ^ 2 + 4 * (m * n) = 3 * A ^ 2 + B ^ 2 := hTmn.symm.trans hTp
      rw [hm2, hn2, hmn', hA', hB'] at e
      have heq : α ^ 2 * (γ ^ 2 - 3 * β ^ 2) + 4 * α * β * γ * δ' - δ' ^ 2 * (γ ^ 2 + β ^ 2) = 0 := by
        linear_combination e - γ ^ 2 * hδ'sq
      obtain ⟨hb1, hg1, had⟩ := plus_case hβ hγ hδ'0 hcopβγ heq
      rw [hm2, hn2, hb1, hg1, had]; ring
    · have e : m ^ 2 - n ^ 2 + 4 * (m * n) = -(3 * A ^ 2 + B ^ 2) := hTmn.symm.trans hTm
      rw [hm2, hn2, hmn', hA', hB'] at e
      have heq : α ^ 2 * (γ ^ 2 + 3 * β ^ 2) + 4 * α * β * γ * δ' + δ' ^ 2 * (γ ^ 2 - β ^ 2) = 0 := by
        linear_combination e + γ ^ 2 * hδ'sq
      have ih' : ∀ Q : ℤ, 0 < Q → 2 * Q ^ 2 = β ^ 2 + γ ^ 2 → ∀ r s P : ℤ, 0 < r → s ≠ 0 →
          IsCoprime r s → r ^ 2 + s ^ 2 = Q ^ 2 → r ^ 2 + 4 * r * s + s ^ 2 = P ^ 2 → False := by
        intro Q hQ hQ2 r s P hr hs hrs h1' h2'
        have hα2 : 1 ≤ α ^ 2 := one_le_pow₀ (by omega : (1:ℤ) ≤ α)
        have hδ2 : 1 ≤ δ' ^ 2 := by rw [hδ'sq]; exact one_le_pow₀ (by omega : (1:ℤ) ≤ δ)
        have e1 : γ ^ 2 ≤ α ^ 2 * γ ^ 2 := le_mul_of_one_le_left (sq_nonneg γ) hα2
        have e2 : β ^ 2 ≤ β ^ 2 * δ' ^ 2 := le_mul_of_one_le_right (sq_nonneg β) hδ2
        have hQQ : Q ≤ Q ^ 2 := by nlinarith [mul_nonneg hQ.le (show (0:ℤ) ≤ Q - 1 by omega)]
        have hQN : Q < N := by rw [hNmn, hm2, hn2]; linarith [pow_pos hQ 2]
        exact ih Q hQ hQN r s P hr hs hrs h1' h2'
      obtain ⟨hb1, hg1, hda⟩ := minus_case hα hβ hγ hδ'0 hcopβγ heq ih'
      rw [hm2, hn2, hb1, hg1, hda]; ring
  have : u = 0 := by rw [hum]; linarith
  omega

/-- **No coprime `u > 0`, `v ≠ 0` with `u² + v²` and `u² + 4uv + v²` both squares.** -/
theorem pap (N : ℕ) : ∀ u v M : ℤ, 0 < u → v ≠ 0 → IsCoprime u v →
    u ^ 2 + v ^ 2 = (N : ℤ) ^ 2 → u ^ 2 + 4 * u * v + v ^ 2 = M ^ 2 → False := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro u v M hu hv huv h1 h2
  have hN : (0 : ℤ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exfalso; push_cast at h1; nlinarith [sq_nonneg v]
    · exact_mod_cast hN
  have ih' : ∀ Q : ℤ, 0 < Q → Q < N → ∀ r s P : ℤ, 0 < r → s ≠ 0 → IsCoprime r s →
      r ^ 2 + s ^ 2 = Q ^ 2 → r ^ 2 + 4 * r * s + s ^ 2 = P ^ 2 → False := by
    intro Q hQ hQN r s P hr hs hrs hQ' hP'
    have := ih Q.toNat (by omega) r s P hr hs hrs
    rw [Int.toNat_of_nonneg hQ.le] at this
    exact this hQ' hP'
  rcases Int.even_or_odd u with hue | huo
  · have hvo : Odd v := by
      rcases Int.even_or_odd v with hve | hvo
      · exact (not_even_even huv hue hve).elim
      · exact hvo
    rcases lt_or_gt_of_ne hv with hvneg | hvpos
    · exact pap_step_odd hN ih' (u := -v) (v := -u) (M := M) (by linarith) hvo.neg
        (by omega) huv.symm.neg_neg (by linear_combination h1) (by linear_combination h2)
    · exact pap_step_odd hN ih' (M := M) hvpos hvo hu.ne' huv.symm (by linear_combination h1)
        (by linear_combination h2)
  · exact pap_step_odd hN ih' hu huo hv huv h1 h2

/-- The descent statement in integer form (matches `DescentStep` of `Erdos782FourSquaresAP`). -/
theorem descentStep : ∀ u v N M : ℤ, 0 < u → 0 < v → IsCoprime u v →
    u ^ 2 + v ^ 2 = N ^ 2 → u ^ 2 + 4 * u * v + v ^ 2 = M ^ 2 → False := by
  intro u v N M hu hv huv h1 h2
  exact pap N.natAbs u v M hu hv.ne' huv (by rw [Int.natCast_natAbs, sq_abs]; exact h1) h2

end ErdosSwarm.Erdos782
