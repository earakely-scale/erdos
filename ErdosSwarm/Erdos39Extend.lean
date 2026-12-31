import FormalConjectures.ErdosProblems.«39»

/-!
# Erdős Problem 39 with a prescribed beginning and a prescribed residue class

If some Sidon set answers Problem 39, then every finite Sidon set `F` is contained in one that
does, and all its elements outside `F` can be taken in any one residue class `r` modulo `d`. The
new set is `F ∪ {m * a + s : a ∈ A}`, where `s` is larger than all sums of two elements of `F`,
and `m` is larger than `s`. Only a constant factor is lost in the counting function.

This is only a reformulation: it constructs no new dense Sidon set.
-/

namespace ErdosSwarm.Erdos39

open Asymptotics Filter

/-- A Sidon set `F` with elements at most `T`, together with the image of a Sidon set under
`a ↦ m * a + s`, is a Sidon set if `2 * T < s < m`. -/
theorem isSidon_union_image_mul_add {F A : Set ℕ} (hF : IsSidon F) (hA : IsSidon A) {T s m : ℕ}
    (hT : ∀ a ∈ F, a ≤ T) (hs : 2 * T < s) (hm : s < m) :
    IsSidon (F ∪ (fun a => m * a + s) '' A) := by
  have hm0 : 0 < m := by omega
  -- a sum of a new element and one of `F` determines both
  have mixed : ∀ {x y a b : ℕ}, a ≤ T → b ≤ T → m * x + s + a = m * y + s + b → x = y ∧ a = b := by
    intro x y a b ha hb h
    have h1 : m * x + a = m * y + b := by omega
    have h2 := congrArg (· % m) h1
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (show a < m by omega),
      Nat.mod_eq_of_lt (show b < m by omega)] at h2
    exact ⟨Nat.eq_of_mul_eq_mul_left hm0 (by omega), h2⟩
  -- two new elements never have the same sum as a new element and one of `F`
  have two : ∀ {x y z a : ℕ}, a ≤ T → m * x + s + (m * y + s) ≠ m * z + s + a := by
    intro x y z a ha h
    have h1 : m * (x + y) + s = m * z + a := by rw [mul_add]; omega
    have h2 := congrArg (· % m) h1
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (show a < m by omega)] at h2
    omega
  rintro i₁ (hi₁ | ⟨x₁, hx₁, rfl⟩) j₁ (hj₁ | ⟨y₁, hy₁, rfl⟩) i₂ (hi₂ | ⟨x₂, hx₂, rfl⟩)
    j₂ (hj₂ | ⟨y₂, hy₂, rfl⟩) h <;> try dsimp only at h ⊢
  · exact hF _ hi₁ _ hj₁ _ hi₂ _ hj₂ h
  · have := hT _ hi₁; have := hT _ hi₂; omega
  · have := hT _ hj₁; have := hT _ hj₂; omega
  · obtain ⟨rfl, rfl⟩ := mixed (hT _ hi₁) (hT _ hj₁) (by omega : m * x₂ + s + i₁ = m * y₂ + s + j₁)
    exact Or.inl ⟨rfl, rfl⟩
  · have := hT _ hi₁; have := hT _ hi₂; omega
  · have := hT _ hi₁; have := hT _ hi₂; omega
  · obtain ⟨rfl, rfl⟩ := mixed (hT _ hi₁) (hT _ hj₂) (by omega : m * x₂ + s + i₁ = m * y₁ + s + j₂)
    exact Or.inr ⟨rfl, rfl⟩
  · exact absurd (by omega) (two (x := y₁) (y := y₂) (z := x₂) (hT _ hi₁))
  · have := hT _ hj₁; have := hT _ hj₂; omega
  · obtain ⟨rfl, rfl⟩ := mixed (hT _ hi₂) (hT _ hj₁) (by omega : m * x₁ + s + i₂ = m * y₂ + s + j₁)
    exact Or.inr ⟨rfl, rfl⟩
  · have := hT _ hj₁; have := hT _ hj₂; omega
  · exact absurd (by omega) (two (x := x₁) (y := x₂) (z := y₂) (hT _ hj₁))
  · obtain ⟨rfl, rfl⟩ := mixed (hT _ hi₂) (hT _ hj₂) (by omega : m * x₁ + s + i₂ = m * y₁ + s + j₂)
    exact Or.inl ⟨rfl, rfl⟩
  · exact absurd (by omega) (two (x := y₁) (y := y₂) (z := x₁) (hT _ hi₂))
  · exact absurd (by omega) (two (x := x₁) (y := x₂) (z := y₁) (hT _ hj₂))
  · have h1 : x₁ + x₂ = y₁ + y₂ := Nat.eq_of_mul_eq_mul_left hm0 (by rw [mul_add, mul_add]; omega)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hA _ hx₁ _ hy₁ _ hx₂ _ hy₂ h1
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- A power lower bound for the counting function of `A` passes to every set that contains
`{m * a + s : a ∈ A}`. -/
theorem isBigO_rpow_ncard_of_image_subset {A B : Set ℕ} {m s : ℕ} (hm : 0 < m)
    (hAB : (fun a => m * a + s) '' A ⊆ B) {e : ℝ}
    (h : (fun N : ℕ => (N : ℝ) ^ e) =O[atTop] fun N => ((Set.Icc 1 N ∩ A).ncard : ℝ)) :
    (fun N : ℕ => (N : ℝ) ^ e) =O[atTop] fun N => ((Set.Icc 1 N ∩ B).ncard : ℝ) := by
  have hdiv : Tendsto (fun N : ℕ => (N - s) / m) atTop atTop :=
    (Nat.tendsto_div_const_atTop hm.ne').comp (tendsto_sub_atTop_nat s)
  have hcount : ∀ N, (Set.Icc 1 ((N - s) / m) ∩ A).ncard ≤ (Set.Icc 1 N ∩ B).ncard := by
    intro N
    refine Set.ncard_le_ncard_of_injOn (fun a => m * a + s) ?_ ?_
      ((Set.finite_Icc 1 N).inter_of_left _)
    · rintro a ⟨⟨h1, h2⟩, ha⟩
      have h3 : a * m ≤ N - s := (Nat.le_div_iff_mul_le hm).1 h2
      have h4 : 0 < m * a := Nat.mul_pos hm h1
      rw [mul_comm] at h3
      exact ⟨⟨by omega, by omega⟩, hAB ⟨a, ha, rfl⟩⟩
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hab)
  have hpow : (fun N : ℕ => (N : ℝ) ^ e) =O[atTop] fun N : ℕ => (((N - s) / m : ℕ) : ℝ) ^ e := by
    refine IsBigO.of_bound (((2 * m + s : ℕ) : ℝ) ^ |e|) ?_
    filter_upwards [hdiv.eventually_ge_atTop 1] with N hN
    generalize hM : (N - s) / m = M at hN ⊢
    have hle : M ≤ N := hM ▸ (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hge : N ≤ (2 * m + s) * M := by
      have h1 := Nat.div_add_mod (N - s) m
      have h2 := Nat.mod_lt (N - s) hm
      rw [hM] at h1
      have h3 : m ≤ m * M := Nat.le_mul_of_pos_right m hN
      have h4 : s ≤ s * M := Nat.le_mul_of_pos_right s hN
      rw [add_mul, mul_assoc]
      omega
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hN
    have hC : (1 : ℝ) ≤ ((2 * m + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + s)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    obtain he | he := le_total 0 e
    · rw [abs_of_nonneg he, ← Real.mul_rpow (by positivity) hM0.le]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hge) he
    · calc (N : ℝ) ^ e ≤ (M : ℝ) ^ e :=
            Real.rpow_le_rpow_of_nonpos hM0 (by exact_mod_cast hle) he
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hC (abs_nonneg e))
  refine (hpow.trans (h.comp_tendsto hdiv)).trans (IsBigO.of_bound 1 (Eventually.of_forall ?_))
  intro N
  simpa using hcount N

/-- **Prescribed beginning.** For every finite Sidon set `F` and every residue class `r` modulo
`d > 0`, Problem 39 holds if and only if it is answered by a Sidon set that contains `F` and has
all its other elements in that class. The right side is the open part. -/
theorem erdos_39_iff_extends {F : Set ℕ} (hfin : F.Finite) (hF : IsSidon F) {d : ℕ} (hd : 0 < d)
    (r : ℕ) :
    (type_of% @_root_.Erdos39.erdos_39) ↔
      ∃ A : Set ℕ, F ⊆ A ∧ (∀ a ∈ A, a ∉ F → a ≡ r [MOD d]) ∧ A.Infinite ∧ IsSidon A ∧
        ∀ ε : ℝ, 0 < ε → (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop]
          fun N => ((Set.Icc 1 N ∩ A).ncard : ℝ) := by
  refine ⟨fun ⟨A, hinf, hA, h⟩ => ?_, fun ⟨A, _, _, hinf, hA, h⟩ => ⟨A, hinf, hA, h⟩⟩
  obtain ⟨T, hT⟩ := hfin.bddAbove
  obtain ⟨s, hs, hsr⟩ : ∃ s, 2 * T < s ∧ s ≡ r [MOD d] :=
    ⟨d * (2 * T + 1) + r, by nlinarith, by simp [Nat.ModEq]⟩
  have hm : s < d * (s + 1) := by nlinarith
  refine ⟨F ∪ (fun a => d * (s + 1) * a + s) '' A, Set.subset_union_left, ?_, ?_,
    isSidon_union_image_mul_add hF hA (fun a ha => hT ha) hs hm, fun ε hε =>
      isBigO_rpow_ncard_of_image_subset (by omega) Set.subset_union_right (h ε hε)⟩
  · rintro _ (ha | ⟨a, -, rfl⟩) hn
    · exact absurd ha hn
    · refine Nat.ModEq.trans ?_ hsr
      simp [Nat.ModEq, mul_assoc]
  · refine (hinf.image fun a _ b _ hab => ?_).mono Set.subset_union_right
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d * (s + 1)) (Nat.add_right_cancel hab)

end ErdosSwarm.Erdos39
