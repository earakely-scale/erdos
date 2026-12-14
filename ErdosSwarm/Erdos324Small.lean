import FormalConjectures.ErdosProblems.«324»

/-!
# Erdős Problem 324, the quintic variant, for pairs with `b ≤ 200`

Formal Conjectures asks (`erdos_324.variants.quintic`, research open) whether the sums
`a ^ 5 + b ^ 5` with `a < b` are pairwise distinct. This file proves that no collision involves a
pair with `b ≤ 200` (`quintic_le_200`). Only one of the two pairs is bounded. The other may be
arbitrary, and in fact it then has `d < 2 ^ (1/5) * b`. The set version restricted to `b ≤ 200`
is `quintic_injOn_le_200`.

Method:
* If `a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5` with `a < b`, `c < d` and `b ≠ d`, let `(u, v)` be the pair
  with the smaller second entry and `(x, y)` the other. Then `y > v` and `x ^ 5 + y ^ 5 = s` with
  `s = u ^ 5 + v ^ 5`, so `y ^ 5 ≤ s`.
* `checkPair u v` walks `y = v + 1, v + 2, …` while `y ^ 5 ≤ s` and shows that `s - y ^ 5` is no
  fifth power: `notFifth` finds `r` with `r ^ 5 < s - y ^ 5 < (r + 1) ^ 5`. The guess `r` comes
  from a bisection (`root5Aux`), but soundness (`notFifth_sound`) only uses the two inequalities.
* `checkRange lo len` runs `checkPair a b` for all `a < b` with `lo ≤ b < lo + len`. The chunks
  `chunk_0` … `chunk_3` cover `b < 201` and are checked by `decide +kernel`. They walk 67638
  triples `(a, b, y)` in all. That count grows like `N ^ 3`, which is why the bound is 200.
* If `b = d`, then `a ^ 5 = c ^ 5` and `a = c`.

No `native_decide`; the main theorems use only the axioms `propext` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos324Small

/-- A guess for the integer fifth root of `t`, by bisection on `[lo, hi)` with fuel. Soundness
does not depend on it. -/
def root5Aux (t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) ^ 5 ≤ t then root5Aux t f ((lo + hi) / 2) hi
    else root5Aux t f lo ((lo + hi) / 2)

/-- `t` lies strictly between two consecutive fifth powers; the guess bisects `[0, hi)`. -/
def notFifth (t hi : ℕ) : Bool :=
  decide ((root5Aux t 64 0 hi) ^ 5 < t) && decide (t < (root5Aux t 64 0 hi + 1) ^ 5)

theorem notFifth_sound {t hi : ℕ} (h : notFifth t hi = true) (x : ℕ) : x ^ 5 ≠ t := by
  simp only [notFifth, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  intro hx
  rcases Nat.lt_or_ge (root5Aux t 64 0 hi) x with hlt | hge
  · have : (root5Aux t 64 0 hi + 1) ^ 5 ≤ x ^ 5 := Nat.pow_le_pow_left hlt 5
    omega
  · have : x ^ 5 ≤ (root5Aux t 64 0 hi) ^ 5 := Nat.pow_le_pow_left hge 5
    omega

/-- For `y, y + 1, …` while `y ^ 5 ≤ s` (with fuel), `s - y ^ 5` is no fifth power. -/
def checkYs (s hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, y => if s < y ^ 5 then true else notFifth (s - y ^ 5) hi && checkYs s hi f (y + 1)

theorem checkYs_sound {s hi : ℕ} :
    ∀ (f y : ℕ), checkYs s hi f y = true → ∀ x z, y ≤ z → x ^ 5 + z ^ 5 = s → False
  | 0, y, h => by simp [checkYs] at h
  | f + 1, y, h => by
    intro x z hyz hs
    unfold checkYs at h
    split_ifs at h with hlt
    · have : y ^ 5 ≤ z ^ 5 := Nat.pow_le_pow_left hyz 5
      omega
    · simp only [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hyz with rfl | hlt'
      · exact notFifth_sound h.1 x (by omega)
      · exact checkYs_sound f (y + 1) h.2 x z hlt' hs

/-- No pair `(x, y)` with `y > b` has `x ^ 5 + y ^ 5 = a ^ 5 + b ^ 5`. -/
def checkPair (a b : ℕ) : Bool := checkYs (a ^ 5 + b ^ 5) a (b + 2) (b + 1)

theorem checkPair_sound {a b : ℕ} (h : checkPair a b = true) {x y : ℕ} (hy : b < y)
    (hs : x ^ 5 + y ^ 5 = a ^ 5 + b ^ 5) : False :=
  checkYs_sound _ _ h x y hy hs

/-- `checkPair a b` for all `a < b` with `lo ≤ b < lo + len`. -/
def checkRange (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun b => (List.range b).all fun a => checkPair a b

theorem checkRange_sound {lo len a b : ℕ} (h : checkRange lo len = true) (hab : a < b)
    (hlo : lo ≤ b) (hhi : b < lo + len) : checkPair a b = true := by
  simp only [checkRange, List.all_eq_true, List.mem_range', List.mem_range] at h
  exact h b ⟨b - lo, by omega, by omega⟩ a hab

theorem chunk_0 : checkRange 0 141 = true := by decide +kernel
theorem chunk_1 : checkRange 141 27 = true := by decide +kernel
theorem chunk_2 : checkRange 168 18 = true := by decide +kernel
theorem chunk_3 : checkRange 186 15 = true := by decide +kernel

theorem check_le (N : ℕ) (hN : ∀ a b, a < b → b ≤ N → checkPair a b = true) :
    ∀ a b c d : ℕ, a < b → c < d → b ≤ N → a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → a = c ∧ b = d := by
  intro a b c d hab hcd hb hs
  rcases lt_trichotomy b d with h | rfl | h
  · exact (checkPair_sound (hN a b hab hb) h hs.symm).elim
  · have h5 : a ^ 5 = c ^ 5 := by omega
    exact ⟨Nat.pow_left_injective (by norm_num) h5, rfl⟩
  · exact (checkPair_sound (hN c d hcd (by omega)) h hs).elim

theorem pairs_le_200 : ∀ a b, a < b → b ≤ 200 → checkPair a b = true := by
  intro a b hab hb
  rcases Nat.lt_or_ge b 141 with h | h
  · exact checkRange_sound chunk_0 hab (Nat.zero_le _) (by omega)
  rcases Nat.lt_or_ge b 168 with h' | h'
  · exact checkRange_sound chunk_1 hab h (by omega)
  rcases Nat.lt_or_ge b 186 with h'' | h''
  · exact checkRange_sound chunk_2 hab h' (by omega)
  · exact checkRange_sound chunk_3 hab h'' (by omega)

/-- FC `erdos_324.variants.quintic` for every collision that involves a pair with `b ≤ 200`.
The other pair `(c, d)` is unrestricted. -/
theorem quintic_le_200 :
    ∀ a b c d : ℕ, a < b → c < d → b ≤ 200 → a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → a = c ∧ b = d :=
  check_le 200 pairs_le_200

/-- The set form: `(a, b) ↦ a ^ 5 + b ^ 5` is injective on `{(a, b) | a < b ∧ b ≤ 200}`. -/
theorem quintic_injOn_le_200 :
    {(a, b) : ℕ × ℕ | a < b ∧ b ≤ 200}.InjOn fun (a, b) => a ^ 5 + b ^ 5 := by
  rintro ⟨a, b⟩ ⟨hab, hb⟩ ⟨c, d⟩ ⟨hcd, -⟩ hs
  obtain ⟨rfl, rfl⟩ := quintic_le_200 a b c d hab hcd hb hs
  rfl

end ErdosSwarm.Erdos324Small
