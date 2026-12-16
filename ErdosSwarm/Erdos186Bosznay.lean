import FormalConjectures.ErdosProblems.«186»

/-!
# Erdős #186: the lower bound `N^{1/4} ≪ F(N)`

For `m ≥ 1` put `B = m³ + 1` and `a_i = i² + B·i` for `1 ≤ i ≤ m`. This set is non-averaging.
Suppose `∑_{t ∈ T} a_t = |T|·a_i` with `i ∉ T` and `T` nonempty. Put `D = ∑_{t ∈ T} (t - i)` and
`E = ∑_{t ∈ T} (t² - i²)`. Then `E + B·D = 0` and `|E| ≤ m · m² < B`, so `D = 0` and `E = 0`.
Hence `∑_{t ∈ T} (t - i)² = E - 2i·D = 0`, which forces every `t ∈ T` to equal `i`.

Every `a_i` is at most `m⁴ + m² + m ≤ 3m⁴`. So `F(N) ≥ m` whenever `3m⁴ ≤ N`, and
`m = ⌊√⌊√(N/3)⌋⌋` gives `N^{1/4} / 3 ≤ F(N)` for `N ≥ 3`.
-/

open Erdos186 Finset Filter

namespace ErdosSwarm.Erdos186

/-- The sequence `i² + B·i`. -/
def seq (B i : ℕ) : ℕ := i ^ 2 + B * i

theorem seq_strictMono (B : ℕ) : StrictMono (seq B) := by
  intro a b hab
  unfold seq
  have h1 : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab two_ne_zero
  have h2 : B * a ≤ B * b := Nat.mul_le_mul_left B hab.le
  omega

/-- The key step: no `a_i` is the mean of a nonempty set of other terms. -/
theorem sum_seq_ne (m i : ℕ) (T : Finset ℕ) (hT : T ⊆ Icc 1 m) (hi : i ∈ Icc 1 m)
    (hiT : i ∉ T) (hne : T.Nonempty) :
    (∑ t ∈ T, seq (m ^ 3 + 1) t) ≠ T.card * seq (m ^ 3 + 1) i := by
  intro h
  have hi' := Finset.mem_Icc.1 hi
  have h1 : (∑ t ∈ T, (((t : ℤ) ^ 2 - (i : ℤ) ^ 2) + ((m : ℤ) ^ 3 + 1) * ((t : ℤ) - i))) = 0 := by
    have hc : ((∑ t ∈ T, seq (m ^ 3 + 1) t : ℕ) : ℤ) = ((T.card * seq (m ^ 3 + 1) i : ℕ) : ℤ) := by
      rw [h]
    push_cast [seq] at hc
    have : (∑ t ∈ T, (((t : ℤ) ^ 2 - (i : ℤ) ^ 2) + ((m : ℤ) ^ 3 + 1) * ((t : ℤ) - i)))
        = (∑ t ∈ T, ((t : ℤ) ^ 2 + ((m : ℤ) ^ 3 + 1) * t))
          - ∑ _t ∈ T, ((i : ℤ) ^ 2 + ((m : ℤ) ^ 3 + 1) * i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [this, hc, Finset.sum_const, nsmul_eq_mul, sub_self]
  set D : ℤ := ∑ t ∈ T, ((t : ℤ) - i) with hD
  set E : ℤ := ∑ t ∈ T, ((t : ℤ) ^ 2 - (i : ℤ) ^ 2) with hE
  have hED : E + ((m : ℤ) ^ 3 + 1) * D = 0 := by
    rw [hE, hD, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact h1
  -- `|E| ≤ m³`.
  have hcard : T.card ≤ m := by
    simpa using Finset.card_le_card hT
  have hterm : ∀ t ∈ T, |(t : ℤ) ^ 2 - (i : ℤ) ^ 2| ≤ (m : ℤ) ^ 2 := by
    intro t ht
    have ht' := Finset.mem_Icc.1 (hT ht)
    have h0t : (0 : ℤ) ≤ (t : ℤ) ^ 2 := by positivity
    have h0i : (0 : ℤ) ≤ (i : ℤ) ^ 2 := by positivity
    have htm : (t : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 := by
      have : (t : ℤ) ≤ m := by exact_mod_cast ht'.2
      have h0 : (0 : ℤ) ≤ t := by positivity
      nlinarith
    have him : (i : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 := by
      have : (i : ℤ) ≤ m := by exact_mod_cast hi'.2
      have h0 : (0 : ℤ) ≤ i := by positivity
      nlinarith
    rw [abs_le]
    constructor <;> linarith
  have hEle : |E| ≤ (m : ℤ) ^ 3 := by
    calc |E| ≤ ∑ t ∈ T, |(t : ℤ) ^ 2 - (i : ℤ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ T, (m : ℤ) ^ 2 := Finset.sum_le_sum hterm
      _ = (T.card : ℤ) * (m : ℤ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℤ) * (m : ℤ) ^ 2 := by
          have : (T.card : ℤ) ≤ m := by exact_mod_cast hcard
          have h0 : (0 : ℤ) ≤ (m : ℤ) ^ 2 := by positivity
          nlinarith
      _ = (m : ℤ) ^ 3 := by ring
  -- So `D = 0`.
  have hD0 : D = 0 := by
    by_contra hDne
    have hB : (0 : ℤ) < (m : ℤ) ^ 3 + 1 := by positivity
    have habsD : 1 ≤ |D| := Int.one_le_abs hDne
    have : |E| = ((m : ℤ) ^ 3 + 1) * |D| := by
      have hE' : E = -(((m : ℤ) ^ 3 + 1) * D) := by linarith
      rw [hE', abs_neg, abs_mul, abs_of_pos hB]
    nlinarith
  have hE0 : E = 0 := by
    rw [hD0, mul_zero, add_zero] at hED
    exact hED
  -- Then `∑ (t - i)² = E - 2i·D = 0`.
  have hsq : (∑ t ∈ T, ((t : ℤ) - i) ^ 2) = 0 := by
    have : (∑ t ∈ T, ((t : ℤ) - i) ^ 2) = E - 2 * (i : ℤ) * D := by
      rw [hE, hD, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [this, hD0, hE0]
    ring
  obtain ⟨t, ht⟩ := hne
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (t : ℕ) _ => sq_nonneg ((t : ℤ) - i))).1 hsq t ht
  have hti : (t : ℤ) = i := by
    have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 hzero
    linarith
  have : t = i := by exact_mod_cast hti
  exact hiT (this ▸ ht)

/-- The set `{i² + (m³ + 1)·i : 1 ≤ i ≤ m}`. -/
def bosznaySet (m : ℕ) : Finset ℕ := (Icc 1 m).image (seq (m ^ 3 + 1))

theorem bosznaySet_card (m : ℕ) : (bosznaySet m).card = m := by
  unfold bosznaySet
  rw [Finset.card_image_of_injective _ (seq_strictMono _).injective]
  simp

theorem bosznaySet_nonAveraging (m : ℕ) : NonAveraging (bosznaySet m) := by
  intro a ha S hS hS2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
  have hSA : S ⊆ (Icc 1 m).image (seq (m ^ 3 + 1)) :=
    hS.trans (Finset.erase_subset _ _)
  obtain ⟨T, hT, rfl⟩ := Finset.subset_image_iff.1 hSA
  have hinj : Set.InjOn (seq (m ^ 3 + 1)) T := (seq_strictMono _).injective.injOn
  rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj]
  have hiT : i ∉ T := by
    intro hiT
    have := hS (Finset.mem_image_of_mem _ hiT)
    simp at this
  have hne : T.Nonempty := by
    rw [← Finset.card_pos]
    rw [Finset.card_image_of_injOn hinj] at hS2
    omega
  exact sum_seq_ne m i T hT hi hiT hne

theorem bosznaySet_subset {m N : ℕ} (hN : 3 * m ^ 4 ≤ N) : bosznaySet m ⊆ Icc 1 N := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
  have hi' := Finset.mem_Icc.1 hi
  have hm : 1 ≤ m := hi'.1.trans hi'.2
  have h1 : i ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hi'.2 2
  have h2 : (m ^ 3 + 1) * i ≤ (m ^ 3 + 1) * m := Nat.mul_le_mul_left _ hi'.2
  have h3 : m ^ 2 ≤ m ^ 4 := Nat.pow_le_pow_right hm (by norm_num)
  have h4 : m ≤ m ^ 4 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 4 := Nat.pow_le_pow_right hm (by norm_num)
  have h5 : (m ^ 3 + 1) * m = m ^ 4 + m := by ring
  have h6 : 1 ≤ i ^ 2 := Nat.one_le_pow _ _ hi'.1
  refine Finset.mem_Icc.2 ⟨?_, ?_⟩ <;> unfold seq <;> omega

/-- `F N ≥ m` whenever `3m⁴ ≤ N`. -/
theorem le_F {m N : ℕ} (hN : 3 * m ^ 4 ≤ N) : m ≤ F N := by
  have := card_le_F (bosznaySet_subset hN) (bosznaySet_nonAveraging m)
  rwa [bosznaySet_card] at this

/-- Bosznay's bound `N^{1/4} / 3 ≤ F(N)` for `N ≥ 3`. -/
theorem quarter_le_F {N : ℕ} (hN : 3 ≤ N) : (1 / 3 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ F N := by
  set s := Nat.sqrt (N / 3) with hs
  set m := Nat.sqrt s with hm
  have hs1 : 1 ≤ s := Nat.le_sqrt.2 (by omega)
  have hm1 : 1 ≤ m := Nat.le_sqrt.2 (by simpa using hs1)
  -- `3m⁴ ≤ N`.
  have hm4 : 3 * m ^ 4 ≤ N := by
    have a1 : m ^ 2 ≤ s := Nat.sqrt_le' s
    have a2 : s ^ 2 ≤ N / 3 := Nat.sqrt_le' (N / 3)
    have a3 : m ^ 4 ≤ s ^ 2 := by
      calc m ^ 4 = (m ^ 2) ^ 2 := by ring
        _ ≤ s ^ 2 := Nat.pow_le_pow_left a1 2
    omega
  -- `N ≤ (3m)⁴`.
  have hN81 : N ≤ (3 * m) ^ 4 := by
    have b1 : s < (m + 1) ^ 2 := Nat.lt_succ_sqrt' s
    have b2 : N / 3 < (s + 1) ^ 2 := Nat.lt_succ_sqrt' (N / 3)
    have b3 : (s + 1) ^ 2 ≤ ((m + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left b1 2
    have b4 : m + 1 ≤ 2 * m := by omega
    have b5 : ((m + 1) ^ 2) ^ 2 ≤ ((2 * m) ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left b4 2) 2
    have b6 : ((2 * m) ^ 2) ^ 2 = 16 * m ^ 4 := by ring
    have b7 : (3 * m) ^ 4 = 81 * m ^ 4 := by ring
    omega
  have hle : (m : ℝ) ≤ F N := by exact_mod_cast le_F hm4
  have hroot : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ 3 * m := by
    have h0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hcast : (N : ℝ) ≤ ((3 * m : ℕ) : ℝ) ^ (4 : ℕ) := by exact_mod_cast hN81
    have hq : ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    calc (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (((3 * m : ℕ) : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow h0 hcast (by norm_num)
      _ = ((3 * m : ℕ) : ℝ) := by
          rw [hq, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
      _ = 3 * m := by push_cast; ring
  linarith

/-- Erdős #186, Bosznay's lower bound `N^{1/4} ≪ F(N)`. -/
theorem erdos_186_variants_bosznay :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ F N :=
  ⟨1 / 3, by norm_num, eventually_atTop.2 ⟨3, fun _ hN => quarter_le_F hN⟩⟩

end ErdosSwarm.Erdos186
