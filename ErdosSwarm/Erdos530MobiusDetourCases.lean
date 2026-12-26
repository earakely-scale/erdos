import ErdosSwarm.Erdos530MobiusDetour
import ErdosSwarm.Erdos530MobiusShift
import Mathlib.Data.ZMod.Basic

/-!
# Erdős #530 BOUND P9da: the detour cases of MOBTERM_TAU9 §2 in original coordinates

Paper: `experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU9.md` §2. `detour_outward` and `detour_five` of
`Erdos530MobiusDetour` need the hits in a normalised position. Here the strip shift of `Erdos530MobiusShift` moves
hits in any position there.

**Lean-checked here:**

* `hasOddK4_of_far`: if the mirror pairs `r` and `r + 1` have at most the hits `p` and `q`, and the columns of `p` and
  `q` differ by more than one cyclically, then `mob k` has an odd-face `K₄` subdivision avoiding `T`;
* `hasOddK4_of_five`: the same for the family of three-hit sets left over at `k = 5`.

**Proof.** The shift runs through all `2 k` sites of a mirror pair of rows, so some number of shifts takes `q` to
`(r + 1, 1)`. In the far case `p` then misses the columns `0`, `1`, `2`, and `detour_outward` applies. At `k = 5` the
shifted set is one of four: the two of `detour_five`, and two more where `detour_outward` applies.

**Not proved here:** Theorem (M) of MOBTERM_TAU9. No bound on Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

variable {k : ℕ}

/-- `HasOddK4` is invariant under the strip shift. -/
theorem hasOddK4_shift_iff (hk3 : 3 ≤ k) {T : Finset (Fin k × Fin k)} :
    HasOddK4 (mob k) (T.image (shift k)) ↔ HasOddK4 (mob k) T := by
  have h := hasOddK4_map_iff (shiftIso hk3) (T := T)
  rw [Finset.map_eq_image] at h
  exact h

/-- `HasOddK4` is invariant under any number of strip shifts. -/
theorem hasOddK4_shift_iterate_iff (hk3 : 3 ≤ k) (n : ℕ) {T : Finset (Fin k × Fin k)} :
    HasOddK4 (mob k) (T.image (shift k)^[n]) ↔ HasOddK4 (mob k) T := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ', ← Finset.image_image, hasOddK4_shift_iff hk3, ih]

/-- The shift adds one to the column, modulo `k`. -/
theorem shift_col_cast (p : Fin k × Fin k) : ((shift k p).2.val : ZMod k) = p.2.val + 1 := by
  rcases shift_spec p with ⟨-, -, h⟩ | ⟨h, -, h'⟩
  · rw [h, Nat.cast_add, Nat.cast_one]
  · rw [h', Nat.cast_zero, ← Nat.cast_one, ← Nat.cast_add, h, ZMod.natCast_self]

/-- The far case, by induction on the number `n` of shifts that take `q` to `(r + 1, 1)`. -/
theorem hasOddK4_of_far_aux (hk : Odd k) {r : ℕ} (hr : 2 * (r + 1) + 1 < k) (n : ℕ) :
    ∀ (T : Finset (Fin k × Fin k)) (p q : Fin k × Fin k), T.card ≤ k - 2 →
      (∀ x ∈ T, (x.1.val = r ∨ x.1.val + r + 1 = k) → x = p) →
      (∀ x ∈ T, (x.1.val = r + 1 ∨ x.1.val + (r + 1) + 1 = k) → x = q) →
      ((q.1.val = r + 1 ∧ (q.2.val + n = 1 ∨ (2 ≤ q.2.val ∧ q.2.val + n = 2 * k + 1))) ∨
        (q.1.val + (r + 1) + 1 = k ∧ q.2.val + n = k + 1)) →
      (p.2.val : ZMod k) ≠ q.2.val → (p.2.val : ZMod k) ≠ q.2.val + 1 →
      (p.2.val : ZMod k) ≠ q.2.val - 1 → HasOddK4 (mob k) T := by
  induction n with
  | zero =>
    intro T p q hT hp hq hn h0 h1 h2
    have hq2 := q.2.isLt
    have hq1 : q.1.val = r + 1 ∧ q.2.val = 1 := by omega
    have hp2 : 2 < p.2.val := by
      rw [hq1.2] at h0 h1 h2
      by_contra h
      obtain h | h | h : p.2.val = 0 ∨ p.2.val = 1 ∨ p.2.val = 2 := by omega
      · exact h2 (by rw [h]; simp)
      · exact h0 (by rw [h])
      · exact h1 (by rw [h, Nat.cast_one, one_add_one_eq_two, Nat.cast_ofNat])
    obtain ⟨c, d, hcd, hf⟩ := exists_two_free (by omega) T hT Prod.snd
    refine detour_outward hk T ⟨r, by omega⟩ ⟨r + 1, by omega⟩ ⟨k - 1 - (r + 1), by omega⟩ c d rfl
      (by rw [Fin.lt_def]; simp only; omega) (by simp only; omega) hcd ?_ ?_ ?_
      fun y => ⟨fun h => (hf _ h).1 rfl, fun h => (hf _ h).2 rfl⟩
    · intro x hx h
      rw [← hp _ h (.inl rfl)] at hp2
      simp only at hp2
      omega
    · intro x hx h
      rw [← hq _ h (.inl rfl)] at hq1
      exact hx hq1.2
    · intro x h
      rw [← hq _ h (.inr (by simp only; omega))] at hq1
      simp only at hq1
      omega
  | succ n ih =>
    intro T p q hT hp hq hn h0 h1 h2
    rw [← hasOddK4_shift_iff (by omega)]
    refine ih _ (shift k p) (shift k q) (Finset.card_image_le.trans hT) ?_ ?_ ?_ ?_ ?_ ?_
    · intro y hy h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hs := shift_spec x
      rw [hp x hx (by omega)]
    · intro y hy h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hs := shift_spec x
      rw [hq x hx (by omega)]
    · have hs := shift_spec q
      have := q.2.isLt
      omega
    · rw [shift_col_cast, shift_col_cast]
      exact fun h => h0 (add_right_cancel h)
    · rw [shift_col_cast, shift_col_cast]
      exact fun h => h1 (add_right_cancel h)
    · rw [shift_col_cast, shift_col_cast]
      exact fun h => h2 (eq_sub_of_add_eq (h.trans (add_sub_cancel_right _ _)))

/-- **The far case of MOBTERM_TAU9 §2.** The mirror pair `r` has at most the hit `p`, the next pair `r + 1` has
at most the hit `q`, and the columns of `p` and `q` are neither equal nor cyclically adjacent. -/
theorem hasOddK4_of_far {k : ℕ} (hk : Odd k) {T : Finset (Fin k × Fin k)} (hT : T.card ≤ k - 2)
    {r : ℕ} (hr : 2 * (r + 1) + 1 < k) {p q : Fin k × Fin k}
    (hp : ∀ x ∈ T, (x.1.val = r ∨ x.1.val + r + 1 = k) → x = p)
    (hq : ∀ x ∈ T, (x.1.val = r + 1 ∨ x.1.val + (r + 1) + 1 = k) → x = q)
    (hqr : q.1.val = r + 1 ∨ q.1.val + (r + 1) + 1 = k)
    (h0 : (p.2.val : ZMod k) ≠ q.2.val) (h1 : (p.2.val : ZMod k) ≠ q.2.val + 1)
    (h2 : (p.2.val : ZMod k) ≠ q.2.val - 1) : HasOddK4 (mob k) T := by
  have hq2 := q.2.isLt
  obtain ⟨n, hn⟩ : ∃ n, (q.1.val = r + 1 ∧ (q.2.val + n = 1 ∨ (2 ≤ q.2.val ∧ q.2.val + n = 2 * k + 1))) ∨
      (q.1.val + (r + 1) + 1 = k ∧ q.2.val + n = k + 1) := by
    rcases hqr with h | h
    · by_cases h' : q.2.val ≤ 1
      · exact ⟨1 - q.2.val, by omega⟩
      · exact ⟨2 * k + 1 - q.2.val, by omega⟩
    · exact ⟨k + 1 - q.2.val, by omega⟩
  exact hasOddK4_of_far_aux hk hr n T p q hT hp hq hn h0 h1 h2

/-- **The three-hit family of MOBTERM_TAU9 §2 at `k = 5`.** One hit in each mirror pair, in cyclically adjacent
columns, and one in the middle row. -/
theorem hasOddK4_of_five {p q s : Fin 5 × Fin 5} (hp : p.1.val = 0 ∨ p.1.val = 4)
    (hq : q.1.val = 1 ∨ q.1.val = 3) (hs : s.1 = 2)
    (h : (p.2 = q.2 - 1 ∧ s.2 = q.2 + 2) ∨ (p.2 = q.2 + 1 ∧ s.2 = q.2 + 3)) :
    HasOddK4 (mob 5) {p, q, s} := by
  have hout : HasOddK4 (mob 5) {(4, 0), (1, 1), (2, 3)} ∧ HasOddK4 (mob 5) {(4, 2), (1, 1), (2, 4)} :=
    ⟨detour_outward (by decide) _ 0 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
    detour_outward (by decide) _ 0 1 3 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩
  have key : ∀ a : Fin 5, (a = 0 ∨ a = 4) → ∀ b : Fin 5, (b = 1 ∨ b = 3) → ∀ c : Fin 5,
      (∃ n : Fin 10, ({(a, c - 1), (b, c), (2, c + 2)} : Finset (Fin 5 × Fin 5)).image (shift 5)^[n] =
          {(0, 0), (1, 1), (2, 3)} ∨
        ({(a, c - 1), (b, c), (2, c + 2)} : Finset (Fin 5 × Fin 5)).image (shift 5)^[n] =
          {(4, 0), (1, 1), (2, 3)}) ∧
      ∃ n : Fin 10, ({(a, c + 1), (b, c), (2, c + 3)} : Finset (Fin 5 × Fin 5)).image (shift 5)^[n] =
          {(0, 2), (1, 1), (2, 4)} ∨
        ({(a, c + 1), (b, c), (2, c + 3)} : Finset (Fin 5 × Fin 5)).image (shift 5)^[n] =
          {(4, 2), (1, 1), (2, 4)} := by
    decide +kernel
  obtain ⟨a, x⟩ := p
  obtain ⟨b, c⟩ := q
  obtain ⟨m, y⟩ := s
  obtain rfl : m = 2 := hs
  obtain ⟨⟨n, hn⟩, ⟨n', hn'⟩⟩ := key a (by simp only at hp; omega) b (by simp only at hq; omega) c
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain rfl : x = c - 1 := hx
    obtain rfl : y = c + 2 := hy
    rw [← hasOddK4_shift_iterate_iff (by decide) n]
    rcases hn with hn | hn <;> rw [hn]
    exacts [detour_five.1, hout.1]
  · obtain rfl : x = c + 1 := hx
    obtain rfl : y = c + 3 := hy
    rw [← hasOddK4_shift_iterate_iff (by decide) n']
    rcases hn' with hn' | hn' <;> rw [hn']
    exacts [detour_five.2, hout.2]

/-- Example at `k = 7`: `q = (5, 0)` lies in the lower row of its pair. -/
example : HasOddK4 (mob 7) {(5, 0), (2, 6), (0, 3), (3, 3), (3, 1)} :=
  hasOddK4_of_far (r := 0) (p := (0, 3)) (q := (5, 0)) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Example at `k = 5`: both outer hits lie in the lower rows, across the seam from each other. -/
example : HasOddK4 (mob 5) {(4, 4), (3, 0), (2, 2)} :=
  hasOddK4_of_five (by decide) (by decide) rfl (by decide)

end ErdosSwarm.Erdos530MobiusGrid
