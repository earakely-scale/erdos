import FormalConjectures.ErdosProblems.«302»

/-!
# Erdős #302: Cambie's set gives `f N ≥ 5N/8`, so `f N / N` does not tend to `1/2`

`f N` is the largest size of an `A ⊆ {1, …, N}` with no `1/a = 1/b + 1/c` for distinct
`a, b, c ∈ A`. Formal Conjectures states
* `erdos_302.variants.lower_five_eighths` (Cambie): `(5/8 − ε) N ≤ f N` for all large `N`;
* `erdos_302.parts.ii`: `f N / N` does not tend to `1/2`.

Cambie's set is `S ∪ L`, with `S` the odd `a` such that `4a ≤ N` and `L` the positive integers
in `[⌈N/2⌉, N]`.
Clearing denominators, `1/a = 1/b + 1/c` reads `b c = a (b + c)`.
* If `a` and one of `b, c` are odd, the two sides have different parity.
* If `a ∈ L`, then `b, c ≤ N ≤ 2a` and `b ≠ c` give `2bc < N (b + c) ≤ 2a (b + c)`.
* If `a ∈ S` and `b, c ∈ L`, then `4a ≤ N ≤ 2b, 2c` and `b ≠ c` give
  `4a (b + c) ≤ N (b + c) < 4bc`.

`S` has `⌊(⌊N/4⌋ + 1)/2⌋` elements and `L` has `N + 1 − ⌈N/2⌉` (for `N ≥ 1`), so
`8 |S ∪ L| ≥ 5N` for every `N`. Then `f N / N ≥ 5/8 > 1/2` for every `N ≥ 1`, which rules out the
limit `1/2`.
-/

open Filter Finset Erdos302
open scoped Topology

namespace ErdosSwarm.Erdos302

/-- Odd `a` with `4a ≤ N`, as `2x + 1` for `x < ⌊(⌊N/4⌋ + 1)/2⌋`. -/
def smallOdd (N : ℕ) : Finset ℕ := (range ((N / 4 + 1) / 2)).image (fun x => 2 * x + 1)

/-- The positive integers in `[⌈N/2⌉, N]`. -/
def upperHalf (N : ℕ) : Finset ℕ := Icc (max 1 ((N + 1) / 2)) N

/-- Cambie's set. -/
def cambie (N : ℕ) : Finset ℕ := smallOdd N ∪ upperHalf N

theorem mem_cambie {N a : ℕ} (ha : a ∈ cambie N) :
    (a % 2 = 1 ∧ 4 * a ≤ N) ∨ (N ≤ 2 * a ∧ 1 ≤ a ∧ a ≤ N) := by
  rcases mem_union.1 ha with h | h
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    rw [mem_range] at hx
    left
    omega
  · rw [upperHalf, mem_Icc] at h
    right
    omega

theorem cambie_subset (N : ℕ) : cambie N ⊆ Icc 1 N := by
  intro a ha
  rw [mem_Icc]
  rcases mem_cambie ha with h | h <;> omega

/-- `a` and `b` odd rule out `b c = a (b + c)`. -/
theorem parity {a b c : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (h : b * c = a * (b + c)) :
    False := by
  have h2 : b * c % 2 = a * (b + c) % 2 := by rw [h]
  rw [Nat.mul_mod, Nat.mul_mod a, Nat.add_mod, ha, hb] at h2
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> rw [hc] at h2 <;> norm_num at h2

theorem noTriple (N : ℕ) : NoUnitFractionTriple (cambie N) := by
  intro a ha b hb c hc _ _ hbc h
  have hsub := cambie_subset N
  have ha1 := (mem_Icc.1 (hsub ha)).1
  have hb1 := (mem_Icc.1 (hsub hb)).1
  have hc1 := (mem_Icc.1 (hsub hc)).1
  have hbN := (mem_Icc.1 (hsub hb)).2
  have hcN := (mem_Icc.1 (hsub hc)).2
  have ha0 : (a : ℚ) ≠ 0 := by positivity
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hc0 : (c : ℚ) ≠ 0 := by positivity
  have key : (b : ℚ) * c = a * (b + c) := by
    field_simp at h
    linarith
  have key' : b * c = a * (b + c) := by exact_mod_cast key
  have keyZ : (b : ℤ) * c = a * (b + c) := by exact_mod_cast key'
  rcases mem_cambie ha with ⟨ha2, ha4⟩ | ⟨haN, -, -⟩
  · rcases mem_cambie hb with ⟨hb2, -⟩ | ⟨hbL, -, -⟩
    · exact parity ha2 hb2 key'
    rcases mem_cambie hc with ⟨hc2, -⟩ | ⟨hcL, -, -⟩
    · exact parity ha2 hc2 (by rw [mul_comm, key', add_comm])
    have ha4' : (4 * a : ℤ) ≤ N := by exact_mod_cast ha4
    have hbL' : (N : ℤ) ≤ 2 * b := by exact_mod_cast hbL
    have hcL' : (N : ℤ) ≤ 2 * c := by exact_mod_cast hcL
    have hb0' : (0 : ℤ) < b := by exact_mod_cast hb1
    have hc0' : (0 : ℤ) < c := by exact_mod_cast hc1
    rcases lt_or_gt_of_ne hbc with hlt | hlt
    · have hlt' : (b : ℤ) < c := by exact_mod_cast hlt
      have hNc : (N : ℤ) < 2 * c := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hbL' hc0'.le, mul_lt_mul_of_pos_right hNc hb0',
        mul_le_mul_of_nonneg_right ha4' (by positivity : (0 : ℤ) ≤ b + c)]
    · have hlt' : (c : ℤ) < b := by exact_mod_cast hlt
      have hNb : (N : ℤ) < 2 * b := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hcL' hb0'.le, mul_lt_mul_of_pos_right hNb hc0',
        mul_le_mul_of_nonneg_right ha4' (by positivity : (0 : ℤ) ≤ b + c)]
  · have haN' : (N : ℤ) ≤ 2 * a := by exact_mod_cast haN
    have hbN' : (b : ℤ) ≤ N := by exact_mod_cast hbN
    have hcN' : (c : ℤ) ≤ N := by exact_mod_cast hcN
    have hb0' : (0 : ℤ) < b := by exact_mod_cast hb1
    have hc0' : (0 : ℤ) < c := by exact_mod_cast hc1
    rcases lt_or_gt_of_ne hbc with hlt | hlt
    · have hlt' : (b : ℤ) < c := by exact_mod_cast hlt
      have hbN'' : (b : ℤ) < N := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hcN' hb0'.le, mul_lt_mul_of_pos_right hbN'' hc0',
        mul_le_mul_of_nonneg_right haN' (by positivity : (0 : ℤ) ≤ b + c)]
    · have hlt' : (c : ℤ) < b := by exact_mod_cast hlt
      have hcN'' : (c : ℤ) < N := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hbN' hc0'.le, mul_lt_mul_of_pos_right hcN'' hb0',
        mul_le_mul_of_nonneg_right haN' (by positivity : (0 : ℤ) ≤ b + c)]

theorem card_cambie (N : ℕ) : 5 * N ≤ 8 * (cambie N).card := by
  have hdisj : Disjoint (smallOdd N) (upperHalf N) := by
    rw [disjoint_left]
    intro a h1 h2
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
    rw [mem_range] at hx
    rw [upperHalf, mem_Icc] at h2
    omega
  have h1 : (smallOdd N).card = (N / 4 + 1) / 2 := by
    rw [smallOdd, card_image_of_injective _ (fun x y hxy => by simpa using hxy), card_range]
  have h2 : (upperHalf N).card = N + 1 - max 1 ((N + 1) / 2) := by
    rw [upperHalf, Nat.card_Icc]
  rw [cambie, card_union_of_disjoint hdisj, h1, h2]
  omega

/-- `5 N ≤ 8 f N` for every `N`. -/
theorem five_le (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) (N : ℕ) :
    (5 : ℝ) * N ≤ 8 * f N := by
  have hle : (cambie N).card ≤ f N := (hf N).2 ⟨cambie N, cambie_subset N, noTriple N, rfl⟩
  have := card_cambie N
  exact_mod_cast (by omega : 5 * N ≤ 8 * f N)

/-- FC's `erdos_302.variants.lower_five_eighths`. -/
theorem lower_five_eighths : type_of% @Erdos302.erdos_302.variants.lower_five_eighths := by
  intro f hf ε hε
  refine Eventually.of_forall fun N => ?_
  have h := five_le f hf N
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- FC's `erdos_302.parts.ii`. -/
theorem parts_ii : type_of% @Erdos302.erdos_302.parts.ii := by
  intro f hf hlim
  obtain ⟨N, hlt, hN⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 9 / 16))).and
    (eventually_ge_atTop 1)).exists
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_lt_iff₀ hN'] at hlt
  have := five_le f hf N
  linarith

end ErdosSwarm.Erdos302
