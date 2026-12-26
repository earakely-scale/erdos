import ErdosSwarm.Erdos530MobiusHits
import ErdosSwarm.Erdos530MobiusShift

/-!
# Erdős #530 BOUND P9cw: which construction of MOBTERM_TAU9 applies to `T`

Paper: `experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU9.md` §§1–2. The grid `mob k` and
`HasOddK4` come from `Erdos530MobiusGrid`, the reduction to condition (C) from
`Erdos530MobiusShift`, and the counting on the columns mod `k` from `Erdos530MobiusHits`.

**Lean-checked here**, for a set `T` of at most `k - 2` sites of the `k × k` Möbius grid:

* `pair_hit`, `column_hit`: §1, "we may assume that every mirror pair is hit and that (C)". If `T`
  has no odd-face `K₄` subdivision in its complement, both hold.
* `cases_of_seven_le`: for odd `k ≥ 7` there is such a subdivision already, or `T` has two hits on
  one mirror pair (`DoublePair`), or two middle hits at cyclic distance one or two (`MiddleGap`), or
  hits on successive mirror pairs more than one column apart (`FarPairs`). This is the paper's case
  split: "If a mirror pair has two hits" and "Short gap" in §1, and in §2 the detours that are not
  blocked, with the contradiction reached when every detour is blocked.
* `cases_five`: §2, "The case `k = 5`". The same split with one more outcome, three hits `p`, `q`,
  `s` on the outer pair, on pair 1 and on the middle row, in one of two column patterns.

**Not Lean-checked here:** that `DoublePair` and `MiddleGap` lead to a smaller grid by Lemma R, that
`FarPairs` and the last family at `k = 5` admit a detour, and the induction on `k`. So Theorem (M)
is not yet formalised. No bound on Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

/-- The site `p` lies on the mirror pair of rows `r` and `k - 1 - r`. -/
def OnPair {k : ℕ} (r : ℕ) (p : Fin k × Fin k) : Prop := p.1.val = r ∨ p.1.val + r + 1 = k

/-- Some mirror pair of rows, other than the middle row, has two hits. -/
def DoublePair {k : ℕ} (T : Finset (Fin k × Fin k)) : Prop :=
  ∃ r, 2 * r + 1 < k ∧ ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ OnPair r p ∧ OnPair r q

/-- Two hits on the middle row have cyclic distance one or two. -/
def MiddleGap {k : ℕ} (T : Finset (Fin k × Fin k)) : Prop :=
  ∃ p ∈ T, ∃ q ∈ T, 2 * p.1.val + 1 = k ∧ 2 * q.1.val + 1 = k ∧
    ((q.2.val : ZMod k) = p.2.val + 1 ∨ (q.2.val : ZMod k) = p.2.val + 2)

/-- Two successive mirror pairs have hits that are more than one column apart, cyclically. -/
def FarPairs {k : ℕ} (T : Finset (Fin k × Fin k)) : Prop :=
  ∃ r, 2 * (r + 1) + 1 < k ∧ ∃ p ∈ T, ∃ q ∈ T, OnPair r p ∧ OnPair (r + 1) q ∧
    (p.2.val : ZMod k) ≠ q.2.val ∧ (p.2.val : ZMod k) ≠ q.2.val + 1 ∧
    (p.2.val : ZMod k) ≠ q.2.val - 1

variable {k : ℕ} {T : Finset (Fin k × Fin k)}

/-- Every mirror pair of rows is hit, unless `T` has an odd-face `K₄` in its complement. -/
theorem pair_hit (hk : Odd k) (hk3 : 3 ≤ k) (hT : T.card ≤ k - 2) (h : ¬ HasOddK4 (mob k) T)
    (r : ℕ) (hr : 2 * r + 1 < k) : ∃ p ∈ T, OnPair r p := by
  by_contra hf
  refine h (reduction hk hk3 T hT (.inl ⟨⟨r, by omega⟩, ⟨k - 1 - r, by omega⟩, ?_, ?_, ?_⟩))
  · exact Fin.mk_lt_mk.2 (by omega)
  · simp only
    omega
  · exact fun x => ⟨fun hx => hf ⟨_, hx, .inl rfl⟩,
      fun hx => hf ⟨_, hx, .inr (by simp only; omega)⟩⟩

/-- Condition (C): of every two cyclically adjacent columns one is hit, unless `T` has an odd-face
`K₄` in its complement. -/
theorem column_hit (hk : Odd k) (hk3 : 3 ≤ k) (hT : T.card ≤ k - 2) (h : ¬ HasOddK4 (mob k) T)
    (c : ZMod k) : ∃ p ∈ T, (p.2.val : ZMod k) = c ∨ (p.2.val : ZMod k) = c + 1 := by
  have : NeZero k := ⟨by omega⟩
  by_contra hf
  refine h (reduction hk hk3 T hT (.inr ⟨⟨c.val, c.val_lt⟩,
    ⟨(c.val + 1) % k, Nat.mod_lt _ (by omega)⟩, rfl, fun y => ⟨fun hy => hf ⟨_, hy, .inl ?_⟩,
      fun hy => hf ⟨_, hy, .inr ?_⟩⟩⟩))
  · exact ZMod.natCast_zmod_val c
  · simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]

/-- MOBTERM_TAU9 §§1–2 for odd `k ≥ 7`: one of the constructions applies to `T`. -/
theorem cases_of_seven_le {k : ℕ} (hk : Odd k) (hk7 : 7 ≤ k) (T : Finset (Fin k × Fin k))
    (hT : T.card ≤ k - 2) :
    HasOddK4 (mob k) T ∨ DoublePair T ∨ MiddleGap T ∨ FarPairs T := by
  classical
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h0, h1, h2, h3⟩ := hcon
  obtain ⟨m, rfl⟩ := hk
  have hP := pair_hit ⟨m, rfl⟩ (by omega) hT h0
  have hC := column_hit ⟨m, rfl⟩ (by omega) hT h0
  choose! g hgT hg using hP
  -- successive pairs are hit at most one column apart
  have walk : ∀ r, r + 1 < m →
      ((g (r + 1)).2.val : ZMod (2 * m + 1)) = (g r).2.val ∨
      ((g (r + 1)).2.val : ZMod (2 * m + 1)) = (g r).2.val + 1 ∨
      ((g (r + 1)).2.val : ZMod (2 * m + 1)) = (g r).2.val - 1 := by
    intro r hr
    by_contra hne
    simp only [not_or] at hne
    refine h3 ⟨r, by omega, g r, hgT r (by omega), g (r + 1), hgT _ (by omega), hg r (by omega),
      hg _ (by omega), fun e => hne.1 e.symm, fun e => hne.2.2 ?_, fun e => hne.2.1 ?_⟩
    · rw [e, add_sub_cancel_right]
    · rw [e, sub_add_cancel]
  -- every hit lies on the middle row or is the chosen hit of its mirror pair
  have key (p) (hp : p ∈ T) (c : ZMod (2 * m + 1)) (e : (p.2.val : ZMod (2 * m + 1)) = c) :
      c ∈ (T.filter fun p => p.1.val = m).image (fun p => (p.2.val : ZMod (2 * m + 1))) ∨
        ∃ r < m, ((g r).2.val : ZMod (2 * m + 1)) = c := by
    have hlt := p.1.isLt
    by_cases hpm : p.1.val = m
    · exact .inl (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hpm⟩, e⟩)
    · obtain ⟨r, hr, hpr⟩ : ∃ r < m, OnPair r p := by
        rcases Nat.lt_or_ge p.1.val m with h | h
        · exact ⟨_, h, .inl rfl⟩
        · exact ⟨2 * m - p.1.val, by omega, .inr (by omega)⟩
      refine .inr ⟨r, hr, ?_⟩
      by_cases hpg : g r = p
      · rw [hpg, e]
      · exact absurd ⟨r, by omega, g r, hgT r (by omega), p, hp, hpg, hg r (by omega), hpr⟩ h1
  obtain ⟨a, ha, hab⟩ := Erdos530MobiusHits.shortGap_of_walk (m := m) (by omega)
    (fun r => ((g r).2.val : ZMod (2 * m + 1)))
    ((T.filter fun p => p.1.val = m).image fun p => (p.2.val : ZMod (2 * m + 1))) walk fun c => by
      obtain ⟨p, hp, e | e⟩ := hC c
      · exact .inl (key p hp _ e)
      · exact .inr (key p hp _ e)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨hp, hpm⟩ := Finset.mem_filter.1 hp
  rcases hab with hb | hb
  · obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hb
    obtain ⟨hq, hqm⟩ := Finset.mem_filter.1 hq
    exact h2 ⟨p, hp, q, hq, by omega, by omega, .inl e⟩
  · obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hb
    obtain ⟨hq, hqm⟩ := Finset.mem_filter.1 hq
    exact h2 ⟨p, hp, q, hq, by omega, by omega, .inr e⟩

/-- `five_cases` with pair 1 hit at any column `d`, by translating the columns. -/
private theorem five_shift (a d b : ZMod 5) (ha : a = d ∨ a = d + 1 ∨ a = d - 1)
    (hC : ∀ c : ZMod 5, (c = a ∨ c = d ∨ c = b) ∨ (c + 1 = a ∨ c + 1 = d ∨ c + 1 = b)) :
    (a = d - 1 ∧ b = d + 2) ∨ (a = d + 1 ∧ b = d + 3) := by
  have back (x y : ZMod 5) (h : x + (d - 1) = y) : x = y - d + 1 := by rw [← h]; ring
  have back' (x y : ZMod 5) (h : x + (d - 1) + 1 = y) : x + 1 = y - d + 1 := by rw [← h]; ring
  have one : (1 : ZMod 5) = d - d + 1 := by ring
  rcases Erdos530MobiusHits.five_cases (a - d + 1) (b - d + 1) (by
      clear hC back back' one
      revert a d
      decide) (fun c => by
      refine (hC (c + (d - 1))).imp (Or.imp (back _ _) (Or.imp (fun h => ?_) (back _ _)))
        (Or.imp (back' _ _) (Or.imp (fun h => ?_) (back' _ _)))
      · exact (back _ _ h).trans one.symm
      · exact (back' _ _ h).trans one.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    clear hC back back' one ha
    revert a b d
    decide

/-- MOBTERM_TAU9 §§1–2 for `k = 5`: one of the constructions applies to `T`, or `T` has exactly
three sites, in one of two column patterns. -/
theorem cases_five (T : Finset (Fin 5 × Fin 5)) (hT : T.card ≤ 3) :
    HasOddK4 (mob 5) T ∨ DoublePair T ∨ FarPairs T ∨
      ∃ p q s : Fin 5 × Fin 5, T = {p, q, s} ∧ OnPair 0 p ∧ OnPair 1 q ∧ s.1 = 2 ∧
        ((p.2 = q.2 - 1 ∧ s.2 = q.2 + 2) ∨ (p.2 = q.2 + 1 ∧ s.2 = q.2 + 3)) := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h0, h1, h3, h4⟩ := hcon
  have hk : Odd 5 := by decide
  obtain ⟨p, hp, hp0⟩ := pair_hit hk (by omega) hT h0 0 (by omega)
  obtain ⟨q, hq, hq1⟩ := pair_hit hk (by omega) hT h0 1 (by omega)
  have hC := column_hit hk (by omega) hT h0
  have cast (x : Fin 5) : (x.val : ZMod 5) = x := ZMod.natCast_zmod_val (n := 5) x
  simp only [cast] at hC
  -- the outer hit is at most one column away from the hit of pair 1
  have hpq : p.2 = q.2 ∨ p.2 = q.2 + 1 ∨ p.2 = q.2 - 1 := by
    by_contra hne
    simp only [not_or] at hne
    refine h3 ⟨0, by omega, p, hp, q, hq, hp0, hq1, ?_⟩
    simp only [cast]
    exact hne
  -- a hit off the middle row is `p` or `q`
  have off (t) (ht : t ∈ T) (htm : t.1 ≠ 2) : t = p ∨ t = q := by
    have hlt := t.1.isLt
    have htm : t.1.val ≠ 2 := fun h => htm (Fin.ext h)
    by_contra hne
    simp only [not_or] at hne
    rcases (show OnPair 0 t ∨ OnPair 1 t by unfold OnPair; omega) with h | h
    · exact h1 ⟨0, by omega, t, ht, p, hp, hne.1, h, hp0⟩
    · exact h1 ⟨1, by omega, t, ht, q, hq, hne.2, h, hq1⟩
  -- translate the columns so that pair 1 is hit at column 1
  have main (b : Fin 5) (hb : ∀ t ∈ T, t.2 = p.2 ∨ t.2 = q.2 ∨ t.2 = b) :
      (p.2 = q.2 - 1 ∧ b = q.2 + 2) ∨ (p.2 = q.2 + 1 ∧ b = q.2 + 3) := by
    have hC' (c : Fin 5) : (c = p.2 ∨ c = q.2 ∨ c = b) ∨
        (c + 1 = p.2 ∨ c + 1 = q.2 ∨ c + 1 = b) := by
      obtain ⟨t, ht, e | e⟩ := hC c
      · have e : t.2 = c := e
        exact .inl (e ▸ hb t ht)
      · have e : t.2 = c + 1 := e
        exact .inr (e ▸ hb t ht)
    exact five_shift p.2 q.2 b hpq hC'
  by_cases hs : ∃ s ∈ T, s.1 = 2
  · obtain ⟨s, hsT, hs2⟩ := hs
    have hps : p ≠ s := by
      rintro rfl
      rw [OnPair, hs2] at hp0
      exact absurd hp0 (by decide)
    have hqs : q ≠ s := by
      rintro rfl
      rw [OnPair, hs2] at hq1
      exact absurd hq1 (by decide)
    have hpq' : p ≠ q := by
      rintro rfl
      unfold OnPair at hp0 hq1
      omega
    have hTe : T = {p, q, s} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · simp [Finset.insert_subset_iff, hp, hq, hsT]
      · rwa [Finset.card_eq_three.2 ⟨p, q, s, hpq', hps, hqs, rfl⟩]
    refine h4 ⟨p, q, s, hTe, hp0, hq1, hs2, main s.2 fun t ht => ?_⟩
    rw [hTe] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    exact ht.imp (congrArg _) (Or.imp (congrArg _) (congrArg _))
  · -- without a middle hit, two columns would satisfy (C)
    have := main q.2 fun t ht =>
      (off t ht fun h => hs ⟨t, ht, h⟩).imp (congrArg _) fun h => .inl (congrArg _ h)
    generalize q.2 = d at this
    revert this
    generalize p.2 = a
    revert a d
    decide

end ErdosSwarm.Erdos530MobiusGrid
