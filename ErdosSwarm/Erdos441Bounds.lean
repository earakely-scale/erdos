import ErdosSwarm.Erdos441Divisors

/-!
# Erdős #441: Erdős' bounds `√(9N/8) - 3 ≤ g N ≤ √(4N) + 1`

`g N` is the largest size of an `A ⊆ {1, …, N}` with `lcm(a, b) ≤ N` for all `a, b ∈ A`. This file
proves the two classical bounds that FC records as `erdos_441.variants.erdos_upper_bound` and
`erdos_441.variants.lower_bound`.

* Upper bound (`g_le_two_mul_sqrt_add_one`, `erdos_upper_bound`). If `a < b` and `lcm(a, b) ≤ N`,
  then `gcd(a, b) ∣ b - a`, so `a b ≤ (b - a) N` and the quotients separate: `N / b < N / a`
  (`div_lt_div_of_lcm_le`). At most `⌊√N⌋` elements lie in `[1, ⌊√N⌋]`, and `a ↦ N / a` is
  injective on the rest with values in `[0, ⌊√N⌋]`. So `g N ≤ 2⌊√N⌋ + 1 ≤ √(4N) + 1`.
* Lower bound (`three_mul_le_two_mul_g`, `lower_bound`). With `t = ⌊√⌊N/2⌋⌋`, so `2t² ≤ N`, the
  set `[1, t] ∪ 2·[1, t]` (Erdős' construction) is admissible: `lcm ≤ ab ≤ 2t²` for mixed pairs
  and `lcm(2i, 2j) = 2 lcm(i, j) ≤ 2t²`. It has at least `t + (t - ⌊t/2⌋)` elements, so
  `3t ≤ 2 g N`, and `N < 2(t + 2)²` gives `√(9N/8) ≤ g N + 3`.

These are Erdős' bounds as recorded on erdosproblems.com #441; the Lean proofs are the swarm's own.
-/

namespace ErdosSwarm.Erdos441

open _root_.Erdos441

/-- If `a < b` and `lcm a b ≤ N`, the quotients separate: `N / b < N / a`. The gcd divides
`b - a`, so `a * b = gcd * lcm ≤ (b - a) * N`, and then `(N / b + 1) * a ≤ N`. -/
theorem div_lt_div_of_lcm_le {N a b : ℕ} (ha : 0 < a) (hab : a < b) (hl : Nat.lcm a b ≤ N) :
    N / b < N / a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hg : Nat.gcd a (a + c + 1) ≤ c + 1 := by
    refine Nat.le_of_dvd (Nat.succ_pos c) ?_
    have h := Nat.dvd_sub (Nat.gcd_dvd_right a (a + c + 1)) (Nat.gcd_dvd_left a (a + c + 1))
    rwa [show a + c + 1 - a = c + 1 by omega] at h
  have hprod : a * (a + c + 1) ≤ (c + 1) * N := by
    rw [← Nat.gcd_mul_lcm a (a + c + 1)]
    exact Nat.mul_le_mul hg hl
  have hq : N / (a + c + 1) * (a + c + 1) ≤ N := Nat.div_mul_le_self N _
  have key : (N / (a + c + 1) + 1) * a * (a + c + 1) ≤ N * (a + c + 1) := by
    have h1 : N / (a + c + 1) * a * (a + c + 1) ≤ N * a := by
      calc N / (a + c + 1) * a * (a + c + 1) = N / (a + c + 1) * (a + c + 1) * a := by ring
        _ ≤ N * a := Nat.mul_le_mul_right a hq
    nlinarith
  have h2 : (N / (a + c + 1) + 1) * a ≤ N := Nat.le_of_mul_le_mul_right key (by omega)
  have h3 : N / (a + c + 1) + 1 ≤ N / a := (Nat.le_div_iff_mul_le ha).2 h2
  omega

/-- An admissible `A` has at most `2 ⌊√N⌋ + 1` elements: at most `⌊√N⌋` lie in `[1, ⌊√N⌋]`,
and `a ↦ N / a` is injective on the rest with values in `[0, ⌊√N⌋]`. -/
theorem card_le_two_mul_sqrt_add_one {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hl : ∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N) : A.card ≤ 2 * Nat.sqrt N + 1 := by
  set s := Nat.sqrt N with hs
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun a => a ≤ s)
  have hpos : ∀ a ∈ A, 1 ≤ a := fun a ha => (Finset.mem_Icc.1 (hA ha)).1
  have h1 : (A.filter (· ≤ s)).card ≤ s := by
    calc (A.filter (· ≤ s)).card ≤ (Finset.Icc 1 s).card := by
          refine Finset.card_le_card fun a ha => ?_
          rw [Finset.mem_filter] at ha
          exact Finset.mem_Icc.2 ⟨hpos a ha.1, ha.2⟩
      _ = s := by simp
  have hlt : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  have h2 : (A.filter (fun a => ¬ a ≤ s)).card ≤ s + 1 := by
    calc (A.filter (fun a => ¬ a ≤ s)).card ≤ (Finset.range (s + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun a => N / a) ?_ ?_
          · intro a ha
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha
            simp only [Finset.coe_range, Set.mem_Iio]
            have h3 : N / a ≤ N / (s + 1) := Nat.div_le_div_left (by omega) (by omega)
            have h4 : N / (s + 1) < s + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 hlt
            omega
          · intro a ha b hb hab
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with h | h
            · exact absurd hab (div_lt_div_of_lcm_le (hpos a ha.1) h (hl a ha.1 b hb.1)).ne'
            · exact absurd hab (div_lt_div_of_lcm_le (hpos b hb.1) h (hl b hb.1 a ha.1)).ne
      _ = s + 1 := Finset.card_range _
  omega

/-- `g N ≤ 2 ⌊√N⌋ + 1`. -/
theorem g_le_two_mul_sqrt_add_one (N : ℕ) : g N ≤ 2 * Nat.sqrt N + 1 :=
  csSup_le ⟨0, ∅, by simp⟩ fun _ ⟨_, hA, hl, hk⟩ => hk ▸ card_le_two_mul_sqrt_add_one hA hl

/-- **Erdős' upper bound** (FC `erdos_441.variants.erdos_upper_bound`): `g N ≤ √(4N) + 1`. -/
theorem erdos_upper_bound : ∃ C : ℝ, ∀ N : ℕ, (g N : ℝ) ≤ √(4 * N) + C := by
  refine ⟨1, fun N => ?_⟩
  have h1 : (g N : ℝ) ≤ 2 * (Nat.sqrt N : ℝ) + 1 := by exact_mod_cast g_le_two_mul_sqrt_add_one N
  have h2 : (Nat.sqrt N : ℝ) ≤ √(N : ℝ) := Real.nat_sqrt_le_real_sqrt
  have h3 : √(4 * (N : ℝ)) = 2 * √(N : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h3]
  linarith

/-- The set `[1, t] ∪ 2·[1, t]`, which contains Erdős' construction's two parts when
`t = ⌊√(N/2)⌋`. -/
def twoBlock (t : ℕ) : Finset ℕ := Finset.Icc 1 t ∪ (Finset.Icc 1 t).image (2 * ·)

theorem lcm_le_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b ≤ a * b :=
  Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd_mul a b)

/-- If `2 t² ≤ N`, then `twoBlock t` is admissible. -/
theorem twoBlock_admissible {N t : ℕ} (ht : 2 * t ^ 2 ≤ N) :
    twoBlock t ⊆ Finset.Icc 1 N ∧ ∀ a ∈ twoBlock t, ∀ b ∈ twoBlock t, Nat.lcm a b ≤ N := by
  have hmem : ∀ a ∈ twoBlock t, (1 ≤ a ∧ a ≤ t) ∨ ∃ i, 1 ≤ i ∧ i ≤ t ∧ a = 2 * i := by
    intro a ha
    simp only [twoBlock, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at ha
    rcases ha with h | ⟨i, hi, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, hi.1, hi.2, rfl⟩
  constructor
  · intro a ha
    rw [Finset.mem_Icc]
    rcases hmem a ha with h | ⟨i, hi1, hit, rfl⟩ <;> constructor <;> nlinarith
  · intro a ha b hb
    rcases hmem a ha with ⟨ha1, hat⟩ | ⟨i, hi1, hit, rfl⟩ <;>
      rcases hmem b hb with ⟨hb1, hbt⟩ | ⟨j, hj1, hjt, rfl⟩
    · calc Nat.lcm a b ≤ a * b := lcm_le_mul (by omega) (by omega)
        _ ≤ N := by nlinarith
    · calc Nat.lcm a (2 * j) ≤ a * (2 * j) := lcm_le_mul (by omega) (by omega)
        _ ≤ N := by nlinarith
    · calc Nat.lcm (2 * i) b ≤ 2 * i * b := lcm_le_mul (by omega) (by omega)
        _ ≤ N := by nlinarith
    · rw [Nat.lcm_mul_left]
      calc 2 * Nat.lcm i j ≤ 2 * (i * j) := Nat.mul_le_mul_left 2 (lcm_le_mul (by omega) (by omega))
        _ ≤ N := by nlinarith

/-- `twoBlock t` has at least `t + (t - t / 2)` elements: `[1, t]` and the doubles `2j` with
`t / 2 < j ≤ t`, which all exceed `t`. -/
theorem card_twoBlock_ge (t : ℕ) : t + (t - t / 2) ≤ (twoBlock t).card := by
  have hsub : Finset.Icc 1 t ∪ (Finset.Ioc (t / 2) t).image (2 * ·) ⊆ twoBlock t := by
    refine Finset.union_subset_union subset_rfl (Finset.image_subset_image fun j hj => ?_)
    rw [Finset.mem_Ioc] at hj
    exact Finset.mem_Icc.2 ⟨by omega, hj.2⟩
  have hdisj : Disjoint (Finset.Icc 1 t) ((Finset.Ioc (t / 2) t).image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_image] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    rw [Finset.mem_Ioc] at hj
    rw [Finset.mem_Icc] at ha
    omega
  have hinj : ((Finset.Ioc (t / 2) t).image (2 * ·)).card = t - t / 2 := by
    rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
    simp
  calc t + (t - t / 2) = (Finset.Icc 1 t ∪ (Finset.Ioc (t / 2) t).image (2 * ·)).card := by
        rw [Finset.card_union_of_disjoint hdisj, hinj]
        simp
    _ ≤ (twoBlock t).card := Finset.card_le_card hsub

/-- With `t = ⌊√⌊N/2⌋⌋`: `3 t ≤ 2 g N`. -/
theorem three_mul_le_two_mul_g (N : ℕ) : 3 * Nat.sqrt (N / 2) ≤ 2 * g N := by
  have ht : 2 * Nat.sqrt (N / 2) ^ 2 ≤ N := by
    have := Nat.sqrt_le' (N / 2)
    omega
  obtain ⟨hA, hl⟩ := twoBlock_admissible ht
  have h1 := card_le_g hA hl
  have h2 := card_twoBlock_ge (Nat.sqrt (N / 2))
  omega

/-- **Erdős' lower bound** (FC `erdos_441.variants.lower_bound`): `√(9N/8) - 3 ≤ g N`. -/
theorem lower_bound : ∃ C : ℝ, ∀ N : ℕ, √(9 / 8 * N) - C ≤ g N := by
  refine ⟨3, fun N => ?_⟩
  set t := Nat.sqrt (N / 2)
  have h1 : 3 * t ≤ 2 * g N := three_mul_le_two_mul_g N
  have h2 : N / 2 < (t + 1) * (t + 1) := Nat.lt_succ_sqrt (N / 2)
  have h3 : N ≤ 2 * (t + 2) ^ 2 := by nlinarith [Nat.div_add_mod N 2, Nat.mod_lt N two_pos]
  have h1' : (3 : ℝ) * t ≤ 2 * g N := by exact_mod_cast h1
  have h3' : (N : ℝ) ≤ 2 * ((t : ℝ) + 2) ^ 2 := by exact_mod_cast h3
  have hg : (0 : ℝ) ≤ g N + 3 := by positivity
  rw [sub_le_iff_le_add, Real.sqrt_le_left hg]
  nlinarith

end ErdosSwarm.Erdos441
