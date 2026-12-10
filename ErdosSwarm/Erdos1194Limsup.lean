import FormalConjectures.ErdosProblems.«1194»

/-! # `limsup a_n / n = ∞` for every perfect difference set (Erdős problem 1194)

Let `A` be a perfect difference set of positive integers, and let `a_n` be the larger element of
the representation `n = a_n - b_n`. Suppose `a_n < K n` for all `n ≥ N`.

* Close pairs are finite. If `b < a` in `A` and `K (a - b) ≤ a`, then `d = a - b < N`, so `a = a_d`
  for one of finitely many `d`. Hence above a bound `B` every pair `b < a` has `a < K (a - b)`.
* Sparse blocks. For `y ≥ B`, two elements of `A ∩ (y, 2y]` differ by more than `y / K`, so the
  block has at most `K` elements. Doubling `K + 1` times, `A ∩ (y, 2Ky]` has at most
  `L = (K + 1) K` elements.
* Many pairs. Every `d ∈ (y, 2y]` with `y ≥ N` is `a_d - b_d` with `a_d ∈ A ∩ (y, 2Ky]` and
  `b_d ∈ A ∩ [1, 2Ky]`. So `y ≤ L · |A ∩ [1, 2Ky]|`.
* Sidon. The ordered pairs of `A ∩ [1, X]` have distinct differences in `[-X, X]`, so
  `k² ≤ k + 2X + 1` for `k = |A ∩ [1, X]|`.

With `X = 2Ky` this gives `y² ≤ L² (6Ky + 1)`, which fails for large `y`. This is an elementary
replacement for the argument in [Er80] via Erdős's `liminf` bound for Sidon sets.
-/

open Filter

namespace ErdosSwarm.Erdos1194

open Classical in
/-- The elements of `A` in `(y, z]`. -/
noncomputable def block (A : Set ℕ) (y z : ℕ) : Finset ℕ :=
  (Finset.Ioc y z).filter (· ∈ A)

theorem mem_block {A : Set ℕ} {y z x : ℕ} : x ∈ block A y z ↔ x ∈ A ∧ y < x ∧ x ≤ z := by
  classical
  simp only [block, Finset.mem_filter, Finset.mem_Ioc]
  tauto

theorem card_block_le_sub (A : Set ℕ) (y z : ℕ) : (block A y z).card ≤ z - y := by
  classical
  simp only [block]
  exact le_trans (Finset.card_filter_le _ _) (by rw [Nat.card_Ioc])

/-- In a perfect difference set, equal differences of ordered pairs come from the same pair. -/
theorem eq_of_sub_eq {A : Set ℕ} (hA : Erdos1194.IsPerfectDifferenceSetInt A) {a b c e : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (he : e ∈ A) (hab : a ≠ b) (hce : c ≠ e)
    (h : (a : ℤ) - b = c - e) : a = c ∧ b = e := by
  have h1 : (a, b) ∈ A.offDiag := Set.mem_offDiag.2 ⟨ha, hb, hab⟩
  have h2 : (c, e) ∈ A.offDiag := Set.mem_offDiag.2 ⟨hc, he, hce⟩
  have := hA.2.injOn h1 h2 (show ((a : ℤ) - b) = c - e from h)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The larger elements of the differences `0 < d < N` are bounded. -/
theorem exists_bound_small {A : Set ℕ} (hA : Erdos1194.IsPerfectDifferenceSetInt A) (N : ℕ) :
    ∃ B, ∀ d < N, ∀ a ∈ A, ∀ b ∈ A, a = b + d → 0 < d → a ≤ B := by
  induction N with
  | zero => exact ⟨0, fun d hd => absurd hd (Nat.not_lt_zero d)⟩
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    rcases Nat.eq_zero_or_pos N with hN | hN
    · exact ⟨B, fun d hd a ha b hb hab hd0 => absurd hd0 (by omega)⟩
    · obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := hA.exists_isLargerElement hN
      refine ⟨max B a₀, fun d hd a ha b hb hab hd0 => ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hd) with hd | hdN
      · exact le_max_of_le_left (hB d hd a ha b hb hab hd0)
      · have := (eq_of_sub_eq hA ha hb ha₀ hb₀ (by omega) (by omega) (by omega)).1
        exact le_max_of_le_right this.le

/-- Above the bound `B`, every pair `b < a` of `A` has `a < K (a - b)`. -/
theorem lt_mul_sub {A : Set ℕ} {N K B : ℕ}
    (hK : ∀ n ≥ N, ∀ a ∈ A, ∀ b ∈ A, a = b + n → a < K * n)
    (hB : ∀ d < N, ∀ a ∈ A, ∀ b ∈ A, a = b + d → 0 < d → a ≤ B)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hba : b < a) (hBa : B < a) : a < K * (a - b) := by
  by_cases hd : N ≤ a - b
  · exact hK (a - b) hd a ha b hb (by omega)
  · exact absurd (hB (a - b) (by omega) a ha b hb (by omega) (by omega)) (by omega)

theorem lt_add_of_div_eq {x x' y : ℕ} (hy : 0 < y) (h : x / y = x' / y) : x < x' + y := by
  have h1 := Nat.lt_div_mul_add (a := x) hy
  have h2 := Nat.div_mul_le_self x' y
  rw [h] at h1
  omega

/-- For `y ≥ B`, the block `A ∩ (y, 2y]` has at most `K` elements. -/
theorem card_block_le {A : Set ℕ} {K B : ℕ} (hK0 : 0 < K)
    (hfar : ∀ a ∈ A, ∀ b ∈ A, b < a → B < a → a < K * (a - b))
    {y : ℕ} (hy : B ≤ y) : (block A y (2 * y)).card ≤ K := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [block]
  have hmaps : ∀ a ∈ block A y (2 * y), (a - y - 1) * K / y ∈ Finset.range K := by
    intro a ha
    rw [mem_block] at ha
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hy0]
    have : a - y - 1 < y := by omega
    calc (a - y - 1) * K < y * K := Nat.mul_lt_mul_of_pos_right this hK0
      _ = K * y := Nat.mul_comm _ _
  have key : ∀ a a', a ∈ block A y (2 * y) → a' ∈ block A y (2 * y) → a' < a →
      (a - y - 1) * K / y = (a' - y - 1) * K / y → False := by
    intro a a' ha ha' hlt h
    rw [mem_block] at ha ha'
    have h1 := lt_add_of_div_eq hy0 h
    have h2 := hfar a ha.1 a' ha'.1 hlt (by omega)
    have e : (a - y - 1) * K = (a' - y - 1) * K + (a - a') * K := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rw [e] at h1
    rw [Nat.mul_comm K] at h2
    generalize (a' - y - 1) * K = P at *
    generalize (a - a') * K = Q at *
    omega
  have hinj : Set.InjOn (fun a => (a - y - 1) * K / y) (block A y (2 * y) : Set ℕ) := by
    intro a ha a' ha' h
    rw [Finset.mem_coe] at ha ha'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key a' a ha' ha hlt h.symm
    · exact key a a' ha ha' hlt h
  calc _ ≤ (Finset.range K).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = K := Finset.card_range K

/-- For `y ≥ B`, the block `A ∩ (y, 2^s y]` has at most `s K` elements. -/
theorem card_block_pow_le {A : Set ℕ} {K B : ℕ} (hK0 : 0 < K)
    (hfar : ∀ a ∈ A, ∀ b ∈ A, b < a → B < a → a < K * (a - b))
    {y : ℕ} (hy : B ≤ y) (s : ℕ) : (block A y (2 ^ s * y)).card ≤ s * K := by
  induction s with
  | zero => simp [block]
  | succ s ih =>
    have hP : y ≤ 2 ^ s * y := Nat.le_mul_of_pos_left y (Nat.two_pow_pos s)
    have h2 := card_block_le hK0 hfar (y := 2 ^ s * y) (le_trans hy hP)
    have hsub : block A y (2 ^ (s + 1) * y) ⊆
        block A y (2 ^ s * y) ∪ block A (2 ^ s * y) (2 * (2 ^ s * y)) := by
      intro x hx
      have e : 2 ^ (s + 1) * y = 2 * (2 ^ s * y) := by ring
      rw [Finset.mem_union, mem_block, mem_block] at ⊢
      rw [mem_block, e] at hx
      obtain ⟨hxA, hyx, hxP⟩ := hx
      by_cases hc : x ≤ 2 ^ s * y
      · exact Or.inl ⟨hxA, hyx, hc⟩
      · exact Or.inr ⟨hxA, by omega, hxP⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ s * K + K := Nat.add_le_add ih h2
      _ = (s + 1) * K := by ring

/-- Every `d ∈ (y, 2y]` is a difference `a_d - b_d` with `a_d ∈ (y, 2Ky]` and `b_d ∈ [1, 2Ky]`. -/
theorem le_card_mul_card {A : Set ℕ} (hA : Erdos1194.IsPerfectDifferenceSetInt A) {N K : ℕ}
    (hK : ∀ n ≥ N, ∀ a ∈ A, ∀ b ∈ A, a = b + n → a < K * n) {y : ℕ} (hy : N ≤ y) :
    y ≤ (block A y (2 * K * y)).card * (block A 0 (2 * K * y)).card := by
  have hsub : Finset.Ioc y (2 * y) ⊆
      (block A y (2 * K * y) ×ˢ block A 0 (2 * K * y)).image (fun p => p.1 - p.2) := by
    intro d hd
    rw [Finset.mem_Ioc] at hd
    obtain ⟨a, ha, b, hb, hab⟩ := hA.exists_isLargerElement (n := d) (by omega)
    have hlt := hK d (by omega) a ha b hb hab
    have hKd : K * d ≤ 2 * K * y := by
      calc K * d ≤ K * (2 * y) := Nat.mul_le_mul_left K hd.2
        _ = 2 * K * y := by ring
    have hb0 : b ≠ 0 := fun h => hA.1 (h ▸ hb)
    rw [Finset.mem_image]
    refine ⟨(a, b), ?_, by simp only; omega⟩
    rw [Finset.mem_product, mem_block, mem_block]
    exact ⟨⟨ha, by omega, by omega⟩, hb, by omega, by omega⟩
  calc y = (Finset.Ioc y (2 * y)).card := by rw [Nat.card_Ioc]; omega
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = _ := Finset.card_product _ _

/-- The ordered pairs of `A ∩ [1, X]` have distinct differences in `[-X, X]`. -/
theorem card_mul_card_le {A : Set ℕ} (hA : Erdos1194.IsPerfectDifferenceSetInt A) (X : ℕ) :
    (block A 0 X).card * (block A 0 X).card ≤ (block A 0 X).card + 2 * X + 1 := by
  set S := block A 0 X with hS
  have hmaps : ∀ p ∈ S.offDiag, X + p.1 - p.2 ∈ Finset.range (2 * X + 1) := by
    intro p hp
    rw [Finset.mem_offDiag, hS, mem_block, mem_block] at hp
    rw [Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => X + p.1 - p.2) (S.offDiag : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hp ⟨c, e⟩ hq h
    rw [Finset.mem_coe, Finset.mem_offDiag, hS, mem_block, mem_block] at hp hq
    simp only at h hp hq
    obtain ⟨⟨ha, -, haX⟩, ⟨hb, -, hbX⟩, hab⟩ := hp
    obtain ⟨⟨hc, -, hcX⟩, ⟨he, -, heX⟩, hce⟩ := hq
    have := eq_of_sub_eq hA ha hb hc he hab hce (by omega)
    rw [this.1, this.2]
  have h := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.offDiag_card, Finset.card_range] at h
  have : S.card ≤ S.card * S.card := Nat.le_mul_self _
  omega

/-- The bound `a_n < K n` for all large `n` is impossible. -/
theorem false_of_lt_mul {A : Set ℕ} (hA : Erdos1194.IsPerfectDifferenceSetInt A) {N K : ℕ}
    (hK0 : 0 < K) (hK : ∀ n ≥ N, ∀ a ∈ A, ∀ b ∈ A, a = b + n → a < K * n) : False := by
  obtain ⟨B, hB⟩ := exists_bound_small hA N
  have hfar : ∀ a ∈ A, ∀ b ∈ A, b < a → B < a → a < K * (a - b) :=
    fun a ha b hb hba hBa => lt_mul_sub hK hB ha hb hba hBa
  have hblock : ∀ y, B ≤ y → (block A y (2 * K * y)).card ≤ (K + 1) * K := by
    intro y hy
    have hsub : block A y (2 * K * y) ⊆ block A y (2 ^ (K + 1) * y) := by
      intro x hx
      rw [mem_block] at hx ⊢
      refine ⟨hx.1, hx.2.1, le_trans hx.2.2 (Nat.mul_le_mul_right y ?_)⟩
      have := Nat.lt_two_pow_self (n := K)
      rw [pow_succ]
      omega
    exact le_trans (Finset.card_le_card hsub) (card_block_pow_le hK0 hfar hy (K + 1))
  set L := (K + 1) * K
  set y := L * L * (6 * K + 2) + N + B + 1 with hy
  have h1 := le_card_mul_card hA hK (y := y) (by omega)
  have h2 := card_mul_card_le hA (2 * K * y)
  have h3 := hblock y (by omega)
  have h4 := card_block_le_sub A 0 (2 * K * y)
  set c₁ := (block A y (2 * K * y)).card
  set c₂ := (block A 0 (2 * K * y)).card
  set X := 2 * K * y with hX
  have hA1 : y ≤ L * c₂ := le_trans h1 (Nat.mul_le_mul_right c₂ h3)
  have hA2 : y * y ≤ L * L * (c₂ * c₂) := by
    calc y * y ≤ (L * c₂) * (L * c₂) := Nat.mul_le_mul hA1 hA1
      _ = L * L * (c₂ * c₂) := by ring
  have hc : c₂ * c₂ ≤ 3 * X + 1 := by omega
  have hA3 : y * y ≤ L * L * (3 * X + 1) := le_trans hA2 (Nat.mul_le_mul_left _ hc)
  have hA4 : y * (L * L * (6 * K + 2) + 1) ≤ y * y := Nat.mul_le_mul_left y (by omega)
  have hy1 : 1 ≤ y := by omega
  have hA5 : L * L ≤ L * L * y := Nat.le_mul_of_pos_right _ hy1
  have e1 : y * (L * L * (6 * K + 2) + 1) = 3 * (L * L * X) + L * L * y + L * L * y + y := by
    rw [hX]; ring
  have e2 : L * L * (3 * X + 1) = 3 * (L * L * X) + L * L := by ring
  rw [e1] at hA4
  rw [e2] at hA3
  omega

/-- Erdős #1194, research solved ([Er80, p. 100]): for every perfect difference set `A` and
every `C`, `a_n ≥ C n` for infinitely many `n`. -/
theorem limsup_eq_top : type_of% @_root_.Erdos1194.erdos_1194.variants.limsup_eq_top := by
  intro A hA C
  by_contra hcon
  unfold Erdos1194.HasLargeElement at hcon
  rw [Filter.not_frequently, Filter.eventually_atTop] at hcon
  obtain ⟨N, hN⟩ := hcon
  obtain ⟨K, hK⟩ := exists_nat_ge (max C 1)
  have hK0 : 0 < K := by
    have : (1 : ℝ) ≤ K := le_trans (le_max_right C 1) hK
    exact_mod_cast lt_of_lt_of_le one_pos this
  refine false_of_lt_mul hA hK0 (N := N) fun n hn a ha b hb hab => ?_
  by_contra h2
  have h2 : K * n ≤ a := not_lt.1 h2
  refine hN n hn ⟨a, ⟨ha, b, hb, hab⟩, ?_⟩
  calc C * n ≤ K * n :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) hK) (Nat.cast_nonneg n)
    _ ≤ a := by exact_mod_cast h2

end ErdosSwarm.Erdos1194
