import Mathlib.Tactic

/-!
# Erdős #588: counting the good ordered pairs modulo `n`

A counting lemma with no geometry, for the sharp bound `f₃(n) ≥ (n² - 3n)/6`. In the planned
configuration the points are indexed by `j < n`, and three different indices `i, j, l` are
collinear exactly when `n ∣ i + j + l + 1`.

For `i, j < n` there is exactly one `l < n` with `n ∣ i + j + l + 1`, namely
`sylvesterThird n i j = n - 1 - (i + j) % n` (`dvd_add_iff_eq_sylvesterThird`). An ordered pair
`(i, j)` is *good* when `i ≠ j` and this `l` differs from both. A pair is bad only if `i = j`, or
`l = i` (then `j` is determined by `i`), or `l = j` (then `i` is determined by `j`): at most `3n`
pairs. Hence at least `n² - 3n` ordered pairs are good (`sq_sub_le_card_goodPairs`,
`sq_le_card_goodPairs_add`).
-/

open scoped Finset

namespace ErdosSwarm.Erdos588

/-- The index of the third point on the line through points `i` and `j`: the `l < n` with
`n ∣ i + j + l + 1`. -/
def sylvesterThird (n i j : ℕ) : ℕ := n - 1 - (i + j) % n

theorem sylvesterThird_lt {n : ℕ} (hn : 0 < n) (i j : ℕ) : sylvesterThird n i j < n := by
  unfold sylvesterThird
  omega

theorem sylvesterThird_comm (n i j : ℕ) : sylvesterThird n i j = sylvesterThird n j i := by
  unfold sylvesterThird
  rw [add_comm]

private theorem eq_of_dvd_of_lt_two_mul {n m : ℕ} (h : n ∣ m) (h0 : 0 < m) (h2 : m < 2 * n) :
    m = n := by
  obtain ⟨c, rfl⟩ := h
  have hc1 : c < 2 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h0
  have : c = 1 := by omega
  rw [this, mul_one]

/-- For `l < n`: `n ∣ i + j + l + 1` exactly when `l` is `sylvesterThird n i j`. -/
theorem dvd_add_iff_eq_sylvesterThird {n : ℕ} (i j : ℕ) {l : ℕ} (hl : l < n) :
    n ∣ i + j + l + 1 ↔ l = sylvesterThird n i j := by
  have hn : 0 < n := by omega
  have hmod := Nat.mod_lt (i + j) hn
  have hdiv := Nat.div_add_mod (i + j) n
  have e : i + j + l + 1 = n * ((i + j) / n) + ((i + j) % n + l + 1) := by omega
  rw [e, Nat.dvd_add_right (Dvd.intro _ rfl)]
  unfold sylvesterThird
  constructor
  · intro h
    have := eq_of_dvd_of_lt_two_mul h (by omega) (by omega)
    omega
  · intro h
    have : (i + j) % n + l + 1 = n := by omega
    rw [this]

/-- The good ordered pairs: `i ≠ j`, both below `n`, with a third index `l < n` different from
both such that `n ∣ i + j + l + 1`. -/
def goodPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p : ℕ × ℕ =>
    p.1 ≠ p.2 ∧ ∃ l ∈ Finset.range n, l ≠ p.1 ∧ l ≠ p.2 ∧ n ∣ p.1 + p.2 + l + 1

/-- Membership in `goodPairs`, with the third index named. -/
theorem mem_goodPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ goodPairs n ↔ p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 ∧
      sylvesterThird n p.1 p.2 ≠ p.1 ∧ sylvesterThird n p.1 p.2 ≠ p.2 := by
  simp only [goodPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, hne, l, hl, hl1, hl2, hdvd⟩
    rw [dvd_add_iff_eq_sylvesterThird p.1 p.2 hl] at hdvd
    exact ⟨h1, h2, hne, hdvd ▸ hl1, hdvd ▸ hl2⟩
  · rintro ⟨h1, h2, hne, hl1, hl2⟩
    have hl := sylvesterThird_lt (by omega : 0 < n) p.1 p.2
    exact ⟨⟨h1, h2⟩, hne, _, hl, hl1, hl2, (dvd_add_iff_eq_sylvesterThird p.1 p.2 hl).2 rfl⟩

/-- At most `3n` of the `n²` ordered pairs are not good. -/
theorem sq_le_card_goodPairs_add (n : ℕ) : n ^ 2 ≤ #(goodPairs n) + 3 * n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set U : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range n with hU
  set D : Finset (ℕ × ℕ) := U.filter fun x ↦ x.1 = x.2 with hD
  set B₁ : Finset (ℕ × ℕ) := U.filter fun x ↦ sylvesterThird n x.1 x.2 = x.1 with hB₁
  set B₂ : Finset (ℕ × ℕ) := U.filter fun x ↦ sylvesterThird n x.1 x.2 = x.2 with hB₂
  have hUmem : ∀ x ∈ U, x.1 < n ∧ x.2 < n := fun x hx ↦ by
    simpa [hU, Finset.mem_product] using hx
  have hcover : U ⊆ goodPairs n ∪ D ∪ B₁ ∪ B₂ := by
    intro x hx
    obtain ⟨h1, h2⟩ := hUmem x hx
    simp only [hD, hB₁, hB₂, Finset.mem_union, Finset.mem_filter, hx, true_and, mem_goodPairs]
    tauto
  have hDcard : #D ≤ n := by
    have := Finset.card_le_card_of_injOn (s := D) (t := Finset.range n) Prod.fst
      (fun x hx ↦ Finset.mem_range.2 (hUmem x (Finset.mem_filter.1 hx).1).1) ?_
    · simpa using this
    · intro x hx y hy hxy
      have ex := (Finset.mem_filter.1 hx).2
      have ey := (Finset.mem_filter.1 hy).2
      exact Prod.ext hxy (by rw [← ex, ← ey]; exact hxy)
  have hmodeq : ∀ a b b' : ℕ, b < n → b' < n → (a + b) % n = (a + b') % n → b = b' := by
    intro a b b' hb hb' h
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' a h) hb hb'
  have hB₁card : #B₁ ≤ n := by
    have := Finset.card_le_card_of_injOn (s := B₁) (t := Finset.range n) Prod.fst
      (fun x hx ↦ Finset.mem_range.2 (hUmem x (Finset.mem_filter.1 hx).1).1) ?_
    · simpa using this
    · intro x hx y hy hxy
      obtain ⟨hxU, ex⟩ := Finset.mem_filter.1 hx
      obtain ⟨hyU, ey⟩ := Finset.mem_filter.1 hy
      have hxy' : x.1 = y.1 := hxy
      refine Prod.ext hxy' (hmodeq x.1 x.2 y.2 (hUmem x hxU).2 (hUmem y hyU).2 ?_)
      have hx1 := (hUmem x hxU).1
      have hm1 := Nat.mod_lt (x.1 + x.2) hn
      have hm2 := Nat.mod_lt (y.1 + y.2) hn
      unfold sylvesterThird at ex ey
      rw [← hxy'] at ey hm2
      omega
  have hB₂card : #B₂ ≤ n := by
    have := Finset.card_le_card_of_injOn (s := B₂) (t := Finset.range n) Prod.snd
      (fun x hx ↦ Finset.mem_range.2 (hUmem x (Finset.mem_filter.1 hx).1).2) ?_
    · simpa using this
    · intro x hx y hy hxy
      obtain ⟨hxU, ex⟩ := Finset.mem_filter.1 hx
      obtain ⟨hyU, ey⟩ := Finset.mem_filter.1 hy
      have hxy' : x.2 = y.2 := hxy
      refine Prod.ext (hmodeq x.2 x.1 y.1 (hUmem x hxU).1 (hUmem y hyU).1 ?_) hxy'
      have hx2 := (hUmem x hxU).2
      have hm1 := Nat.mod_lt (x.1 + x.2) hn
      have hm2 := Nat.mod_lt (y.1 + y.2) hn
      unfold sylvesterThird at ex ey
      rw [← hxy'] at ey hm2
      rw [add_comm x.2 x.1, add_comm x.2 y.1]
      omega
  have hUcard : #U = n ^ 2 := by
    rw [hU, Finset.card_product, Finset.card_range, sq]
  have := Finset.card_le_card hcover
  have u1 := Finset.card_union_le (goodPairs n ∪ D ∪ B₁) B₂
  have u2 := Finset.card_union_le (goodPairs n ∪ D) B₁
  have u3 := Finset.card_union_le (goodPairs n) D
  omega

/-- **The count.** At least `n² - 3n` ordered pairs `(i, j)` of different indices below `n` have a
third index `l < n`, different from both, with `n ∣ i + j + l + 1` (natural subtraction). -/
theorem sq_sub_le_card_goodPairs (n : ℕ) :
    n ^ 2 - 3 * n ≤ ((Finset.range n ×ˢ Finset.range n).filter fun p : ℕ × ℕ =>
      p.1 ≠ p.2 ∧ ∃ l ∈ Finset.range n, l ≠ p.1 ∧ l ≠ p.2 ∧ n ∣ p.1 + p.2 + l + 1).card := by
  have := sq_le_card_goodPairs_add n
  unfold goodPairs at this
  omega

end ErdosSwarm.Erdos588
