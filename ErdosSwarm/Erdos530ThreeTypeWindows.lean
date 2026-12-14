import ErdosSwarm.Erdos530RowWindows

/-!
# Erdős #530, three-type model: Lemma 0 (Sidon sets with disjoint difference sets)

Lemma 0 of `experiments/erdos530/upper-block-34/three-type/NOTES.md` §1: if `S_1, …, S_m ⊆ [0, L)`
are Sidon sets whose difference sets are pairwise disjoint and `n = ∑ |S_i|`, then

* `card_sq_mul_le_of_disjoint_differences`: `u n² ≤ m (L + u - 1) (n + u - 1)` for every `u ≥ 1`;
* `card_le_of_disjoint_differences`: `n ≤ √(m L) + √(m n)`, from `u = ⌈√(L n)⌉`.

Disjointness of the difference sets is stated as `hD`: for `i ≠ j`, `a, a' ∈ S i` and
`c, c' ∈ S j`, `a + c' = a' + c` (that is, `a - a' = c - c'`) forces `a = a'`.

Both follow from the accepted window count `ErdosSwarm.Erdos530RowWindows.card_sq_mul_le_of_rows`,
applied to the disjoint union `univ.sigma S` with row `Sigma.fst` and offset `Sigma.snd`: an
offset difference between two distinct points of one row is a nonzero difference of one `S i`,
so it determines the row (`hD`) and then the ordered pair (`IsSidon (S i)`). The square-root
step repeats the one of `sidon_card_le_of_progressions` in the same file. The quadratic step
`n ≤ √(m L) + m/2 + √(m √(m L) + m²/4)` is `ErdosSwarm.Erdos530Window.window_bound`.

Status. These statements are Lean-checked. They are the note's display with `L + u - 1` in place
of `L + u` and `n + u - 1` in place of `n + u` (both slightly stronger). The `√3` upper baseline
of the note also needs Lemma 1 (i), which is not in this file. Erdős Problem 530 is open.
-/

namespace ErdosSwarm.Erdos530ThreeType

open Finset

/-- Lemma 0, window form: `m` Sidon sets in `[0, L)` with pairwise disjoint difference sets and
total size `n` satisfy `u n² ≤ m (L + u - 1) (n + u - 1)` for every `u ≥ 1`. -/
theorem card_sq_mul_le_of_disjoint_differences {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) {L u : ℕ} (hu : 0 < u) (hL : ∀ i, ∀ a ∈ S i, a < L)
    (hS : ∀ i, IsSidon (S i : Set ℕ))
    (hD : ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ a' ∈ S i, ∀ c ∈ S j, ∀ c' ∈ S j, a + c' = a' + c → a = a') :
    u * (∑ i, (S i).card) ^ 2 ≤ Fintype.card ι * (L + u - 1) * (∑ i, (S i).card + u - 1) := by
  have key := ErdosSwarm.Erdos530RowWindows.card_sq_mul_le_of_rows (univ.sigma S) Sigma.fst
    Sigma.snd (L := L) hu ?_ ?_
  · rwa [card_sigma] at key
  · rintro ⟨i, a⟩ ha
    exact hL i a (mem_sigma.mp ha).2
  · rintro ⟨i, a⟩ ha ⟨i', a'⟩ ha' ⟨j, c⟩ hc ⟨j', c'⟩ hc' hrow hrow' hne hoff
    dsimp only at hrow hrow' hoff
    subst hrow hrow'
    have ha0 := (mem_sigma.mp ha).2
    have ha0' := (mem_sigma.mp ha').2
    have hc0 := (mem_sigma.mp hc).2
    have hc0' := (mem_sigma.mp hc').2
    by_cases hij : i = j
    · subst hij
      rcases hS i a (mem_coe.mpr ha0) a' (mem_coe.mpr ha0') c' (mem_coe.mpr hc0') c
        (mem_coe.mpr hc0) hoff with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd (by rw [h1]) hne
      · exact ⟨by rw [h1], by rw [h2]⟩
    · exact absurd (by rw [hD i j hij a ha0 a' ha0' c hc0 c' hc0' hoff]) hne

/-- Lemma 0, square-root form: `m` Sidon sets in `[0, L)` with pairwise disjoint difference sets
and total size `n` satisfy `n ≤ √(m L) + √(m n)`. -/
theorem card_le_of_disjoint_differences {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) {L : ℕ} (hL : ∀ i, ∀ a ∈ S i, a < L)
    (hS : ∀ i, IsSidon (S i : Set ℕ))
    (hD : ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ a' ∈ S i, ∀ c ∈ S j, ∀ c' ∈ S j, a + c' = a' + c → a = a') :
    ((∑ i, (S i).card : ℕ) : ℝ) ≤
      Real.sqrt (Fintype.card ι * L) + Real.sqrt (Fintype.card ι * (∑ i, (S i).card : ℕ)) := by
  have hw : ∀ u : ℕ, 0 < u → u * (∑ i, (S i).card) ^ 2 ≤
      Fintype.card ι * (L + u - 1) * (∑ i, (S i).card + u - 1) := fun u hu =>
    card_sq_mul_le_of_disjoint_differences S hu hL hS hD
  have hLn : ∑ i, (S i).card ≠ 0 → 1 ≤ L := by
    intro hne
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨a, ha⟩ := card_ne_zero.mp hi
    have := hL i a ha
    omega
  generalize ∑ i, (S i).card = n at hw hLn ⊢
  generalize Fintype.card ι = k at hw ⊢
  rcases Nat.eq_zero_or_pos n with h0 | hs1
  · rw [h0, Nat.cast_zero]
    positivity
  have hL1 : 1 ≤ L := hLn (by omega)
  set s : ℝ := (n : ℝ) with hs
  have hs0 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs1
  have hL0 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL1
  set p : ℝ := Real.sqrt L with hp
  set r : ℝ := Real.sqrt s with hr
  have hp2 : p ^ 2 = L := Real.sq_sqrt (by linarith)
  have hr2 : r ^ 2 = s := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  set u : ℕ := ⌈p * r⌉₊ with hu
  have hu1 : 0 < u := Nat.ceil_pos.mpr (mul_pos hp0 hr0)
  have hu_ge : p * r ≤ u := Nat.le_ceil _
  have hu_lt : (u : ℝ) < p * r + 1 := Nat.ceil_lt_add_one (mul_pos hp0 hr0).le
  have window := hw u hu1
  have hcast₁ : ((L + u - 1 : ℕ) : ℝ) = (L : ℝ) + u - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hcast₂ : ((n + u - 1 : ℕ) : ℝ) = s + u - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have window_real := Nat.cast_le (α := ℝ).mpr window
  push_cast [hcast₁, hcast₂] at window_real
  change (u : ℝ) * s ^ 2 ≤ (k : ℝ) * ((L : ℝ) + u - 1) * (s + u - 1) at window_real
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hu0 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  -- `s² (p r) ≤ k (p r) (p + r)²`
  have h1 : s ^ 2 * (p * r) ≤ (k : ℝ) * (p * r) * (p + r) ^ 2 := by
    calc s ^ 2 * (p * r) ≤ s ^ 2 * u := by gcongr
      _ = (u : ℝ) * s ^ 2 := mul_comm _ _
      _ ≤ (k : ℝ) * ((L : ℝ) + u - 1) * (s + u - 1) := window_real
      _ ≤ (k : ℝ) * (p ^ 2 + p * r) * (r ^ 2 + p * r) := by
          rw [hp2, hr2]
          gcongr <;> linarith
      _ = (k : ℝ) * (p * r) * (p + r) ^ 2 := by ring
  have h2 : s ^ 2 ≤ (Real.sqrt k * (p + r)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hk0]
    have hpr : 0 < p * r := mul_pos hp0 hr0
    by_contra! hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hpr]
  have h3 : s ≤ Real.sqrt k * (p + r) :=
    le_of_sq_le_sq h2 (by positivity)
  calc s ≤ Real.sqrt k * (p + r) := h3
    _ = Real.sqrt (k * L) + Real.sqrt (k * s) := by
        rw [Real.sqrt_mul hk0, Real.sqrt_mul hk0]
        ring

end ErdosSwarm.Erdos530ThreeType
