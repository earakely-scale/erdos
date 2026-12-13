import FormalConjectures.ErdosProblems.«782»

/-!
# Erdős #782: four squares in arithmetic progression, reduced to the descent step

FC's `erdos_782.variants.no_four_term_ap` says that the squares contain no nontrivial
four-term arithmetic progression (Fermat). This file proves it from `DescentStep`:
no integers `u, v > 0`, coprime, have both `u² + v²` and `u² + 4uv + v²` square.
The descent that proves `DescentStep` is separate work.

The reduction goes as follows.
* An `IsAPOfLength t 4` inside the squares has difference `d ≠ 0`, since `d = 0` gives a
  set with at most one element. So `A², B², C², D²` are in arithmetic progression with
  `A < C`.
* Put `g = gcd(B, C)`, `B = g b` and `C = g c`. Then `g ∣ A` and `g ∣ D`, since
  `A² = g²(2b² − c²)` and `D² = g²(2c² − b²)`. This gives `a² + c² = 2b²` and
  `b² + e² = 2c²`.
* Then `c` and `a` are odd, and `a` is coprime to `c`. So `u = (c − a)/2` and
  `v = (c + a)/2` are positive and coprime, with `u² + v² = b²` and
  `u² + 4uv + v² = 2c² − b² = e²`.

Main results:
* `no_four_sq_ap_of_descentStep` is the integer form: from `DescentStep`, no `A < C`
  (`0 ≤ A`) satisfy `A² + C² = 2B²` and `B² + D² = 2C²`;
* `erdos_782_no_four_term_ap_of_descentStep :
  DescentStep → type_of% Erdos782.erdos_782.variants.no_four_term_ap`;
* `no_four_term_ap_iff_descentStep`: the two are equivalent. For the converse, `(v − u)²`,
  `N²`, `(u + v)²`, `M²` is a progression with difference `2uv`. So the hypothesis asks for
  nothing beyond the FC statement.
-/

namespace ErdosSwarm.Erdos782FourSquaresAP

/-- The descent input: no positive coprime integers `u, v` have both `u² + v²` and
`u² + 4uv + v²` square. A version quantified over `v ≠ 0` implies it at once. -/
def DescentStep : Prop :=
  ∀ u v N M : ℤ, 0 < u → 0 < v → IsCoprime u v → u ^ 2 + v ^ 2 = N ^ 2 →
    u ^ 2 + 4 * u * v + v ^ 2 = M ^ 2 → False

/-- The core step with `B` and `C` already coprime. -/
theorem no_four_sq_ap_coprime (H : DescentStep) {a b c e : ℤ} (hbc : IsCoprime b c)
    (ha0 : 0 ≤ a) (hac : a < c) (h1 : a ^ 2 + c ^ 2 = 2 * b ^ 2)
    (h2 : b ^ 2 + e ^ 2 = 2 * c ^ 2) : False := by
  -- `c` is odd
  have hc : Odd c := by
    rcases Int.even_or_odd c with ⟨k, rfl⟩ | hc
    · have ha2 : Even (a ^ 2) := ⟨b ^ 2 - 2 * k ^ 2, by linear_combination h1⟩
      obtain ⟨j, rfl⟩ := (Int.even_pow' two_ne_zero).1 ha2
      have hb2 : Even (b ^ 2) := by
        refine ⟨j ^ 2 + k ^ 2, mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_⟩
        linear_combination -h1
      obtain ⟨p, rfl⟩ := (Int.even_pow' two_ne_zero).1 hb2
      obtain ⟨x, y, hxy⟩ := hbc
      have : 2 * (x * p + y * k) = 1 := by linear_combination hxy
      omega
    · exact hc
  -- `a` is odd
  have ha : Odd a := by
    rcases Int.even_or_odd a with ⟨j, rfl⟩ | ha
    · obtain ⟨k, rfl⟩ := hc
      have : 2 * (b ^ 2 - 2 * j ^ 2 - 2 * k ^ 2 - 2 * k) = 1 := by linear_combination -h1
      omega
    · exact ha
  -- `a` is coprime to `c`
  have h2c : IsCoprime (2 : ℤ) c := by
    obtain ⟨k, rfl⟩ := hc
    exact ⟨-k, 1, by ring⟩
  have hac' : IsCoprime a c := by
    have h : IsCoprime (2 * b ^ 2) c := h2c.mul_left hbc.pow_left
    rw [← h1] at h
    have h' : IsCoprime (a ^ 2) c := by
      have := (IsCoprime.add_mul_left_left_iff (x := a ^ 2) (y := c) (z := c)).1
      exact this (by simpa [sq] using h)
    exact IsCoprime.of_isCoprime_of_dvd_left h' (dvd_pow_self a two_ne_zero)
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨k, rfl⟩ := hc
  have hu : 0 < k - i := by linarith
  have hv : 0 < k + i + 1 := by linarith
  have hcop : IsCoprime (k - i) (k + i + 1) := by
    obtain ⟨x, y, hxy⟩ := hac'
    exact ⟨y - x, x + y, by linear_combination hxy⟩
  have hb : (k - i) ^ 2 + (k + i + 1) ^ 2 = b ^ 2 := by
    have : 2 * ((k - i) ^ 2 + (k + i + 1) ^ 2) = 2 * b ^ 2 := by linear_combination h1
    linarith
  exact H (k - i) (k + i + 1) b e hu hv hcop hb (by linear_combination hb - h1 - h2)

/-- **Integer form.** Given `DescentStep`, there are no `0 ≤ A < C` with `A² + C² = 2B²` and
`B² + D² = 2C²`, i.e. no four squares `A², B², C², D²` in arithmetic progression with
nonzero difference. -/
theorem no_four_sq_ap_of_descentStep (H : DescentStep) {A B C D : ℤ} (hA0 : 0 ≤ A)
    (hAC : A < C) (h1 : A ^ 2 + C ^ 2 = 2 * B ^ 2) (h2 : B ^ 2 + D ^ 2 = 2 * C ^ 2) :
    False := by
  have hgpos : 0 < Int.gcd B C := Int.gcd_pos_of_ne_zero_right B (by omega)
  obtain ⟨g, b, c, hg, hbc, rfl, rfl⟩ := Int.exists_gcd_one' hgpos
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hbc' : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.2 hbc
  have hgA : (g : ℤ) ∣ A := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨2 * b ^ 2 - c ^ 2, by linear_combination h1⟩
  have hgD : (g : ℤ) ∣ D := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨2 * c ^ 2 - b ^ 2, by linear_combination h2⟩
  obtain ⟨a, rfl⟩ := hgA
  obtain ⟨e, rfl⟩ := hgD
  have hgp : (0 : ℤ) < g := by exact_mod_cast hg
  have hg2 : (0 : ℤ) < (g : ℤ) ^ 2 := by positivity
  refine no_four_sq_ap_coprime (a := a) (e := e) H hbc' ?_ ?_ ?_ ?_
  · exact (mul_nonneg_iff_of_pos_left hgp).1 hA0
  · rw [mul_comm c] at hAC
    exact lt_of_mul_lt_mul_left hAC hgp.le
  · apply mul_left_cancel₀ hg2.ne'
    linear_combination h1
  · apply mul_left_cancel₀ hg2.ne'
    linear_combination h2

/-- **Erdős #782, `variants.no_four_term_ap`, from the descent step:** given `DescentStep`,
the squares contain no nontrivial four-term arithmetic progression. -/
theorem erdos_782_no_four_term_ap_of_descentStep (H : DescentStep) :
    type_of% @_root_.Erdos782.erdos_782.variants.no_four_term_ap := by
  intro t ht ⟨a, d, hcard, heq⟩
  exfalso
  have hmem : ∀ n : ℕ, n < 4 → a + n • d ∈ t := fun n hn => by
    rw [heq]
    exact ⟨n, by exact_mod_cast hn, rfl⟩
  have hd : d ≠ 0 := by
    rintro rfl
    have hsub : t ⊆ {a} := by
      rw [heq]
      rintro x ⟨n, -, rfl⟩
      simp
    have : ENat.card t ≤ 1 := by
      rw [ENat.card_le_one_iff_subsingleton]
      exact (Set.subsingleton_coe _).2 (Set.Subsingleton.anti Set.subsingleton_singleton hsub)
    rw [hcard] at this
    exact absurd this (by decide)
  obtain ⟨A, hA⟩ := ht (hmem 0 (by norm_num))
  obtain ⟨B, hB⟩ := ht (hmem 1 (by norm_num))
  obtain ⟨C, hC⟩ := ht (hmem 2 (by norm_num))
  obtain ⟨D, hD⟩ := ht (hmem 3 (by norm_num))
  simp only [smul_eq_mul] at hA hB hC hD
  have hAC : A < C := by
    apply Nat.mul_self_lt_mul_self_iff.1
    omega
  refine no_four_sq_ap_of_descentStep H (A := A) (B := B) (C := C) (D := D) (by positivity)
    (by exact_mod_cast hAC) ?_ ?_
  · have : A * A + C * C = 2 * (B * B) := by omega
    have h' : ((A * A + C * C : ℕ) : ℤ) = ((2 * (B * B) : ℕ) : ℤ) := by rw [this]
    push_cast at h'
    linear_combination h'
  · have : B * B + D * D = 2 * (C * C) := by omega
    have h' : ((B * B + D * D : ℕ) : ℤ) = ((2 * (C * C) : ℕ) : ℤ) := by rw [this]
    push_cast at h'
    linear_combination h'

/-- `{a, a + d, a + 2d, a + 3d}` has four elements when `d > 0`. -/
theorem card_ap_four {a d : ℕ} (hd : 0 < d) :
    ENat.card {x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < 4), a + n • d = x} = 4 := by
  have hset : {x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < 4), a + n • d = x} =
      Set.range (fun i : Fin 4 => a + (i : ℕ) * d) := by
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, by exact_mod_cast hn⟩, by simp [smul_eq_mul]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by exact_mod_cast i.2, by simp [smul_eq_mul]⟩
  have hinj : Function.Injective (fun i : Fin 4 => a + (i : ℕ) * d) := by
    intro i j hij
    simp only [add_right_inj] at hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hij)
  rw [hset, ENat.card_congr (Equiv.ofInjective _ hinj).symm]
  simp

/-- The converse: FC's statement gives `DescentStep`, so the hypothesis is no stronger than
the target. -/
theorem descentStep_of_no_four_term_ap
    (h : type_of% @_root_.Erdos782.erdos_782.variants.no_four_term_ap) : DescentStep := by
  intro u v N M hu hv _ hN hM
  set a : ℕ := ((v - u) ^ 2).toNat with ha
  set d : ℕ := (2 * u * v).toNat with hd
  have ha' : (a : ℤ) = (v - u) ^ 2 := Int.toNat_of_nonneg (sq_nonneg _)
  have hd' : (d : ℤ) = 2 * u * v := Int.toNat_of_nonneg (by positivity)
  have hd0 : 0 < d := by
    have : (0 : ℤ) < d := by rw [hd']; positivity
    exact_mod_cast this
  have sq_of : ∀ (m : ℕ) (X : ℤ), (m : ℤ) = X ^ 2 → IsSquare m := fun m X hm =>
    ⟨X.natAbs, by
      have : (m : ℤ) = ((X.natAbs * X.natAbs : ℕ) : ℤ) := by
        rw [hm, ← sq_abs X]; push_cast; ring
      exact_mod_cast this⟩
  have hsub : {x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < 4), a + n • d = x} ⊆ {n : ℕ | IsSquare n} := by
    rintro x ⟨n, hn, rfl⟩
    have hn' : n < 4 := by exact_mod_cast hn
    show IsSquare (a + n • d)
    rw [smul_eq_mul]
    interval_cases n
    · exact sq_of _ (v - u) (by push_cast; rw [ha']; ring)
    · exact sq_of _ N (by push_cast; rw [ha', hd']; linear_combination hN)
    · exact sq_of _ (u + v) (by push_cast; rw [ha', hd']; ring)
    · exact sq_of _ M (by push_cast; rw [ha', hd']; linear_combination hM)
  have := h _ hsub ⟨a, d, card_ap_four hd0, rfl⟩
  exact absurd this (by decide)

/-- **Erdős #782, `variants.no_four_term_ap`, is equivalent to `DescentStep`.** -/
theorem no_four_term_ap_iff_descentStep :
    type_of% @_root_.Erdos782.erdos_782.variants.no_four_term_ap ↔ DescentStep :=
  ⟨descentStep_of_no_four_term_ap, erdos_782_no_four_term_ap_of_descentStep⟩

end ErdosSwarm.Erdos782FourSquaresAP
