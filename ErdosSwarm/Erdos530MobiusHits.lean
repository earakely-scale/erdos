import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Hit columns of a Möbius grid: the counting steps of MOBTERM_TAU9 §§1–2

Erdős #530, refinement programme. The paper note is
`experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU9.md`. Its Theorem (M) says that deleting
at most `k - 2` sites from the `k × k` Möbius grid, `k = 2m + 1`, leaves a subdivision of `K₄`
whose four triangles lift to odd cycles. The proof mixes graph constructions with counting on the
columns mod `k`. This file does the counting only: `B` is the set of columns hit on the middle
row, and `f r` is the column hit on the mirror pair of rows `r`.

Lean-checked here:

* `shortGap_of_card`: §1, "For `m ≥ 5`, spacing all `m - 1` middle hits at least three apart would
  require `3(m - 1) > 2m + 1` columns", so two middle hits have cyclic distance one or two.
* `shortGap_of_walk`: §2, from "They form a walk of `m - 1` steps" to "This contradicts the
  spacing". If the hit columns of successive pairs differ by `0` or `±1` and every two consecutive
  columns include a hit (condition (C)), then the middle row has a short gap.
* `five_cases`: §2, "The case `k = 5`": with the hit of pair 1 at column 1 and the outer hit at
  column 0, 1 or 2, condition (C) leaves only the outer and middle columns `(0,3)` and `(2,4)`.

Theorem (M) itself is **not** Lean-checked. The reduction to one hit on each mirror pair, the
grid-minor lemma, the detour paths and the `K₄` subdivisions remain on paper. The bounds on Sidon
subsets are unchanged.
-/

namespace ErdosSwarm.Erdos530MobiusHits

/-- Two middle hits at cyclic distance one or two. -/
def ShortGap {k : ℕ} (B : Finset (ZMod k)) : Prop := ∃ a ∈ B, a + 1 ∈ B ∨ a + 2 ∈ B

/-- For `m ≥ 5`, any `m - 1` columns mod `2m + 1` include two at cyclic distance one or two:
otherwise `B`, `B + 1` and `B + 2` are pairwise disjoint. -/
theorem shortGap_of_card {m : ℕ} (hm : 5 ≤ m) (B : Finset (ZMod (2 * m + 1)))
    (hB : m - 1 ≤ B.card) : ShortGap B := by
  classical
  by_contra h
  have h1 : ∀ a ∈ B, a + 1 ∉ B := fun a ha h' => h ⟨a, ha, Or.inl h'⟩
  have h2 : ∀ a ∈ B, a + 2 ∉ B := fun a ha h' => h ⟨a, ha, Or.inr h'⟩
  have card (t : ZMod (2 * m + 1)) : (B.image (· + t)).card = B.card :=
    Finset.card_image_of_injective _ (add_left_injective t)
  have d1 : Disjoint B (B.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx'
    exact h1 a ha hx
  have d2 : Disjoint (B ∪ B.image (· + 1)) (B.image (· + 2)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact h2 a ha hx
    · obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hx
      have e' : b = a + 1 := by
        have : b + 1 = a + 1 + 1 := by rw [e]; ring
        exact add_right_cancel this
      exact h1 a ha (e' ▸ hb)
  have hle := Finset.card_le_univ ((B ∪ B.image (· + 1)) ∪ B.image (· + 2))
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, card, card,
    ZMod.card] at hle
  omega

/-- A cyclic walk with `n + 1` values lies in a block of `n + 1` consecutive columns. -/
private theorem walk_block {k m : ℕ} (f : ℕ → ZMod k)
    (hf : ∀ r, r + 1 < m → f (r + 1) = f r ∨ f (r + 1) = f r + 1 ∨ f (r + 1) = f r - 1)
    (n : ℕ) (hn : n < m) :
    ∃ lo e : ℤ, f n = e ∧ lo ≤ e ∧ e ≤ lo + n ∧
      ∀ r ≤ n, ∃ j : ℤ, f r = j ∧ lo ≤ j ∧ j ≤ lo + n := by
  induction n with
  | zero =>
    obtain ⟨e, he⟩ := ZMod.intCast_surjective (f 0)
    refine ⟨e, e, he.symm, le_rfl, by simp, fun r hr => ⟨e, ?_, le_rfl, by simp⟩⟩
    rw [Nat.le_zero.1 hr, he]
  | succ n ih =>
    obtain ⟨lo, e, he, h1, h2, hall⟩ := ih (by omega)
    obtain ⟨e', he', h3, h4⟩ : ∃ e' : ℤ, f (n + 1) = e' ∧ e - 1 ≤ e' ∧ e' ≤ e + 1 := by
      rcases hf n hn with h | h | h
      · exact ⟨e, by rw [h, he], by omega, by omega⟩
      · exact ⟨e + 1, by rw [h, he]; push_cast; rfl, by omega, le_rfl⟩
      · exact ⟨e - 1, by rw [h, he]; push_cast; rfl, le_rfl, by omega⟩
    refine ⟨min lo e', e', he', min_le_right _ _, by push_cast; omega, fun r hr => ?_⟩
    rcases Nat.lt_or_eq_of_le hr with hr | rfl
    · obtain ⟨j, hj, h5, h6⟩ := hall r (by omega)
      exact ⟨j, hj, by omega, by push_cast; omega⟩
    · exact ⟨e', he', min_le_right _ _, by push_cast; omega⟩

/-- For `m ≥ 3`, if the hit columns `f 0, …, f (m - 1)` move by at most one at each step and
every two consecutive columns include a hit, then `B` has a short gap: four consecutive columns
avoid `f`, and covering the three edges between them needs two elements of `B` that are close. -/
theorem shortGap_of_walk {m : ℕ} (hm : 3 ≤ m) (f : ℕ → ZMod (2 * m + 1))
    (B : Finset (ZMod (2 * m + 1)))
    (hf : ∀ r, r + 1 < m → f (r + 1) = f r ∨ f (r + 1) = f r + 1 ∨ f (r + 1) = f r - 1)
    (hC : ∀ c, (c ∈ B ∨ ∃ r < m, f r = c) ∨ (c + 1 ∈ B ∨ ∃ r < m, f r = c + 1)) :
    ShortGap B := by
  obtain ⟨lo, -, -, -, -, hall⟩ := walk_block f hf (m - 1) (by omega)
  have free (i : ℤ) (h0 : 0 ≤ i) (h3 : i ≤ 3) :
      ¬ ∃ r < m, f r = ((lo + m + i : ℤ) : ZMod (2 * m + 1)) := by
    rintro ⟨r, hr, e⟩
    obtain ⟨j, hj, h1, h2⟩ := hall r (by omega)
    rw [hj, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    have := Int.le_of_dvd (by omega) e
    push_cast at this
    omega
  have f0 := free 0 le_rfl (by norm_num)
  have f1 := free 1 (by norm_num) (by norm_num)
  have f2 := free 2 (by norm_num) (by norm_num)
  have f3 := free 3 (by norm_num) le_rfl
  obtain ⟨c, hc⟩ : ∃ c : ZMod (2 * m + 1), c = ((lo + m : ℤ) : ZMod (2 * m + 1)) := ⟨_, rfl⟩
  have e0 : ((lo + m + 0 : ℤ) : ZMod (2 * m + 1)) = c := by rw [hc, add_zero]
  have e1 : ((lo + m + 1 : ℤ) : ZMod (2 * m + 1)) = c + 1 := by rw [hc]; push_cast; ring
  have e2 : ((lo + m + 2 : ℤ) : ZMod (2 * m + 1)) = c + 1 + 1 := by rw [hc]; push_cast; ring
  have e3 : ((lo + m + 3 : ℤ) : ZMod (2 * m + 1)) = c + 1 + 1 + 1 := by
    rw [hc]; push_cast; ring
  rw [e0] at f0
  rw [e1] at f1
  rw [e2] at f2
  rw [e3] at f3
  have g0 : c ∈ B ∨ c + 1 ∈ B := (hC c).imp (Or.resolve_right · f0) (Or.resolve_right · f1)
  have g1 : c + 1 ∈ B ∨ c + 1 + 1 ∈ B :=
    (hC (c + 1)).imp (Or.resolve_right · f1) (Or.resolve_right · f2)
  have g2 : c + 1 + 1 ∈ B ∨ c + 1 + 1 + 1 ∈ B :=
    (hC (c + 1 + 1)).imp (Or.resolve_right · f2) (Or.resolve_right · f3)
  have two (a : ZMod (2 * m + 1)) : a + 1 + 1 = a + 2 := by ring
  by_cases h1 : c + 1 ∈ B
  · exact ⟨c + 1, h1, g2.imp id fun h => two (c + 1) ▸ h⟩
  · exact ⟨c, g0.resolve_right h1, Or.inr (two c ▸ g1.resolve_left h1)⟩

/-- The case `k = 5`: with pair 1 hit at column 1 and the outer pair at column 0, 1 or 2, the
covering condition leaves the outer and middle columns `(0, 3)` and `(2, 4)`. -/
theorem five_cases (a b : ZMod 5) (ha : a = 0 ∨ a = 1 ∨ a = 2)
    (hC : ∀ c : ZMod 5, (c = a ∨ c = 1 ∨ c = b) ∨ (c + 1 = a ∨ c + 1 = 1 ∨ c + 1 = b)) :
    (a = 0 ∧ b = 3) ∨ (a = 2 ∧ b = 4) := by
  revert a b; decide

end ErdosSwarm.Erdos530MobiusHits
