import ErdosSwarm.Erdos530Interval

/-!
# Sidon subsets of `k` translates of an `L`-term progression (Erdős Problem 530)

Lean version of the counting argument in the proof of Theorem 1 of
`experiments/erdos530/lower-middle-energy/NOTES.md` §1: if a set of reals is covered by `k`
translates `b i + {0, δ, …, (L - 1) δ}` of one `L`-term arithmetic progression, every Sidon subset
`S` has

* `sidon_card_sq_mul_le_of_progressions`: `|S|² u ≤ k (L + u - 1) (|S| + u - 1)` for every window
  length `u ≥ 1` (the note's display before (1));
* `sidon_card_le_of_progressions`: `|S| ≤ √(k L) + √(k |S|)`, the first inequality of (1), from
  `u = ⌈√(L |S|)⌉`;
* `sidon_card_le_of_binaryRows`: the same for the note's rows `{2 L 2^i + j : i < k, j < L}`.

Both are stated without the note's hypothesis `δ ≠ 0`, which the proof does not use (for `δ = 0`
the covered set has at most `k` points).

The combinatorial core is `card_sq_mul_le_of_rows`, which forgets the reals: points carry a row
`row a : ι` and an offset `off a < L`, and an offset difference between two distinct points of one
row determines the ordered pair, across all rows. Count the points in the `|ι| (L + u - 1)` windows
`(i, t)`, `off a ≤ t < off a + u` in row `i`. Every point lies in exactly `u` windows, and
Cauchy–Schwarz bounds `(u |S|)²` by the number of windows times the sum of the squared window
counts. That sum is `u |S|` plus the number of triples (window, ordered pair of distinct points in
it); a triple is determined by the offsets `(t - off a, t - off a')`, two different numbers below
`u`, so there are at most `u (u - 1)` triples.

Status. These statements are Lean-checked. The second implication of (1) (the quadratic step) is
not in this file: it is the separate lemma `ErdosSwarm.Erdos530Window.window_bound` (task
t-fbb0199375). The asymptotic `s(A_k) = (1 + o(1)) √(k L)` for the binary rows (Ruzsa's
construction with primes `p ~ √(k L)`, i.e. the prime number theorem) and the rest of the note
remain paper proofs. Erdős Problem 530 is open.
-/

namespace ErdosSwarm.Erdos530RowWindows

open Finset

/-- Window count for points arranged in rows. If an offset difference between two distinct points
of one row determines the ordered pair, then `u |S|² ≤ |ι| (L + u - 1) (|S| + u - 1)`. -/
theorem card_sq_mul_le_of_rows {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (S : Finset α) (row : α → ι) (off : α → ℕ) {L u : ℕ} (hu : 0 < u)
    (hL : ∀ a ∈ S, off a < L)
    (hdiff : ∀ a ∈ S, ∀ a' ∈ S, ∀ c ∈ S, ∀ c' ∈ S, row a = row a' → row c = row c' → a ≠ a' →
      off a + off c' = off a' + off c → a = c ∧ a' = c') :
    u * S.card ^ 2 ≤ Fintype.card ι * (L + u - 1) * (S.card + u - 1) := by
  set I : Finset (ι × ℕ) := univ ×ˢ range (L + u - 1) with hI
  -- `W x` is the part of `S` in window `x = (i, t)`.
  set W : ι × ℕ → Finset α := fun x =>
    S.filter fun a => row a = x.1 ∧ off a ≤ x.2 ∧ x.2 < off a + u with hW
  -- Every point lies in exactly `u` windows.
  have hsum : ∑ x ∈ I, (W x).card = u * S.card := by
    simp only [hW, card_filter]
    rw [sum_comm]
    have key : ∀ a ∈ S,
        (∑ x ∈ I, if row a = x.1 ∧ off a ≤ x.2 ∧ x.2 < off a + u then 1 else 0) = u := by
      intro a ha
      have haL := hL a ha
      have hIco : I.filter (fun x => row a = x.1 ∧ off a ≤ x.2 ∧ x.2 < off a + u)
          = ({row a} : Finset ι) ×ˢ Ico (off a) (off a + u) := by
        ext ⟨i, t⟩
        simp only [hI, mem_filter, mem_product, mem_univ, true_and, mem_range, mem_singleton,
          mem_Ico]
        constructor
        · rintro ⟨-, h0, h1, h2⟩
          exact ⟨h0.symm, h1, h2⟩
        · rintro ⟨h0, h1, h2⟩
          exact ⟨by omega, h0.symm, h1, h2⟩
      rw [← card_filter, hIco, card_product, card_singleton, Nat.card_Ico]
      omega
    rw [sum_congr rfl key, sum_const, smul_eq_mul, mul_comm]
  have hIcard : I.card = Fintype.card ι * (L + u - 1) := by
    rw [hI, card_product, card_univ, card_range]
  -- Cauchy–Schwarz over the windows.
  have hcs := sq_sum_le_card_mul_sum_sq (s := I) (f := fun x => (W x).card)
  rw [hsum, Nat.cast_id, hIcard] at hcs
  have hsq : ∀ x, (W x).card ^ 2 = (W x).card + (W x).offDiag.card := by
    intro x
    have hle : (W x).card ≤ (W x).card * (W x).card := Nat.le_mul_self _
    rw [offDiag_card, sq]
    omega
  have hoffW : ∀ x, (W x).offDiag = S.offDiag.filter fun p =>
      (row p.1 = x.1 ∧ off p.1 ≤ x.2 ∧ x.2 < off p.1 + u) ∧
        (row p.2 = x.1 ∧ off p.2 ≤ x.2 ∧ x.2 < off p.2 + u) := by
    intro x
    ext ⟨a, b⟩
    simp only [hW, mem_offDiag, mem_filter]
    tauto
  -- The windows containing both points of a pair inject into the offset pairs `(a, b)`.
  have hwin : ∀ p : α × α,
      (I.filter fun x => (row p.1 = x.1 ∧ off p.1 ≤ x.2 ∧ x.2 < off p.1 + u) ∧
        (row p.2 = x.1 ∧ off p.2 ≤ x.2 ∧ x.2 < off p.2 + u)).card
      ≤ ((range u ×ˢ range u).filter fun ab : ℕ × ℕ =>
        row p.1 = row p.2 ∧ off p.1 + ab.1 = off p.2 + ab.2).card := by
    intro p
    refine card_le_card_of_injOn (fun x => (x.2 - off p.1, x.2 - off p.2)) ?_ ?_
    · intro x hx
      obtain ⟨-, ⟨h10, h11, h12⟩, h20, h21, h22⟩ := mem_filter.mp (mem_coe.mp hx)
      refine mem_coe.mpr (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, h10.trans h20.symm, ?_⟩)
      · dsimp only
        omega
      · dsimp only
        omega
      · dsimp only
        omega
    · intro x hx y hy hxy
      obtain ⟨-, ⟨h10, h11, -⟩, -⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨-, ⟨h10', h11', -⟩, -⟩ := mem_filter.mp (mem_coe.mp hy)
      have hfst := congrArg Prod.fst hxy
      dsimp only at hfst
      exact Prod.ext (h10.symm.trans h10') (by omega)
  -- For given offsets `(a, b)` there is at most one pair, and none when `a = b`.
  have hpair : ∀ a b : ℕ,
      (S.offDiag.filter fun p => row p.1 = row p.2 ∧ off p.1 + a = off p.2 + b).card
        ≤ if a = b then 0 else 1 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      rintro ⟨p, p'⟩ hp ⟨hrow, hoff⟩
      obtain ⟨hp1, hp2, hne⟩ := mem_offDiag.mp hp
      dsimp only at hrow hoff
      exact hne (hdiff p hp1 p' hp2 p' hp2 p hp1 hrow hrow.symm hne (by omega)).1
    · rw [if_neg hab]
      refine card_le_one.mpr ?_
      rintro ⟨p, p'⟩ hp ⟨r, r'⟩ hr
      obtain ⟨hp0, hrow, hoff⟩ := mem_filter.mp hp
      obtain ⟨hr0, hrow', hoff'⟩ := mem_filter.mp hr
      obtain ⟨hp1, hp2, hne⟩ := mem_offDiag.mp hp0
      obtain ⟨hr1, hr2, -⟩ := mem_offDiag.mp hr0
      dsimp only at hrow hoff hrow' hoff'
      obtain ⟨e1, e2⟩ := hdiff p hp1 p' hp2 r hr1 r' hr2 hrow hrow' hne (by omega)
      rw [e1, e2]
  -- So the windows hold at most `u ^ 2 - u` ordered pairs of distinct points in total.
  have hoff : ∑ x ∈ I, (W x).offDiag.card + u ≤ u * u := by
    have hle : ∑ x ∈ I, (W x).offDiag.card
        ≤ ∑ ab ∈ range u ×ˢ range u, (if ab.1 = ab.2 then 0 else 1) := by
      calc ∑ x ∈ I, (W x).offDiag.card
          = ∑ p ∈ S.offDiag, (I.filter fun x =>
              (row p.1 = x.1 ∧ off p.1 ≤ x.2 ∧ x.2 < off p.1 + u) ∧
                (row p.2 = x.1 ∧ off p.2 ≤ x.2 ∧ x.2 < off p.2 + u)).card := by
            simp only [hoffW, card_filter]
            exact sum_comm
        _ ≤ ∑ p ∈ S.offDiag, ((range u ×ˢ range u).filter fun ab : ℕ × ℕ =>
              row p.1 = row p.2 ∧ off p.1 + ab.1 = off p.2 + ab.2).card :=
            sum_le_sum fun p _ => hwin p
        _ = ∑ ab ∈ range u ×ˢ range u,
              (S.offDiag.filter fun p =>
                row p.1 = row p.2 ∧ off p.1 + ab.1 = off p.2 + ab.2).card := by
            simp only [card_filter]
            exact sum_comm
        _ ≤ ∑ ab ∈ range u ×ˢ range u, (if ab.1 = ab.2 then 0 else 1) :=
            sum_le_sum fun ab _ => hpair ab.1 ab.2
    have hdiag : ∑ ab ∈ range u ×ˢ range u, (if ab.1 = ab.2 then 1 else 0) = u := by
      rw [sum_product]
      simp only [sum_ite_eq]
      rw [sum_congr rfl fun a ha => if_pos ha, sum_const, card_range, smul_eq_mul, mul_one]
    calc ∑ x ∈ I, (W x).offDiag.card + u
        ≤ ∑ ab ∈ range u ×ˢ range u, (if ab.1 = ab.2 then 0 else 1) + u :=
          Nat.add_le_add_right hle u
      _ = ∑ ab ∈ range u ×ˢ range u,
            ((if ab.1 = ab.2 then 0 else 1) + (if ab.1 = ab.2 then 1 else 0)) := by
          rw [sum_add_distrib, hdiag]
      _ = ∑ ab ∈ range u ×ˢ range u, 1 := sum_congr rfl fun ab _ => by split_ifs <;> rfl
      _ = u * u := by
          rw [sum_const, card_product, card_range, smul_eq_mul, mul_one]
  -- Assemble, writing `u = m + 1`.
  obtain ⟨m, rfl⟩ : ∃ m, u = m + 1 := Nat.exists_eq_succ_of_ne_zero hu.ne'
  have hS : ∑ x ∈ I, (W x).offDiag.card ≤ (m + 1) * m := by
    have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega
  have hTm : S.card + (m + 1) - 1 = S.card + m := by omega
  rw [hTm]
  refine Nat.le_of_mul_le_mul_left ?_ hu
  calc (m + 1) * ((m + 1) * S.card ^ 2) = ((m + 1) * S.card) ^ 2 := by ring
    _ ≤ Fintype.card ι * (L + (m + 1) - 1) * ∑ x ∈ I, (W x).card ^ 2 := hcs
    _ = Fintype.card ι * (L + (m + 1) - 1) *
          ((m + 1) * S.card + ∑ x ∈ I, (W x).offDiag.card) := by
        rw [sum_congr rfl fun x _ => hsq x, sum_add_distrib, hsum]
    _ ≤ Fintype.card ι * (L + (m + 1) - 1) * ((m + 1) * S.card + (m + 1) * m) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hS _)
    _ = (m + 1) * (Fintype.card ι * (L + (m + 1) - 1) * (S.card + m)) := by ring

/-- Theorem 1 of `lower-middle-energy/NOTES.md`, the window count: a Sidon set of reals covered by
`k` translates of an `L`-term arithmetic progression with step `δ` has
`|S|² u ≤ k (L + u - 1) (|S| + u - 1)` for every `u ≥ 1`. -/
theorem sidon_card_sq_mul_le_of_progressions {k L u : ℕ} (hu : 1 ≤ u) (δ : ℝ) (b : Fin k → ℝ)
    (S : Finset ℝ) (hS : IsSidon (S : Set ℝ))
    (hcover : ∀ a ∈ S, ∃ i : Fin k, ∃ j : ℕ, j < L ∧ a = b i + (j : ℝ) * δ) :
    S.card ^ 2 * u ≤ k * (L + u - 1) * (S.card + u - 1) := by
  have hc : ∀ a : {a // a ∈ S}, ∃ i : Fin k, ∃ j : ℕ, j < L ∧ (a : ℝ) = b i + (j : ℝ) * δ :=
    fun a => hcover a a.2
  choose row off hoffL hrep using hc
  have key := card_sq_mul_le_of_rows S.attach row off hu (fun a _ => hoffL a) ?_
  · rw [card_attach, Fintype.card_fin] at key
    rw [mul_comm]
    exact key
  · intro a _ a' _ c _ c' _ hrow hrow' hne hoff
    have hsum : (a : ℝ) + c' = a' + c := by
      rw [hrep a, hrep a', hrep c, hrep c', hrow, hrow']
      have hcast : ((off a : ℝ) + off c') = off a' + off c := by exact_mod_cast hoff
      linear_combination δ * hcast
    rcases hS a.1 (mem_coe.mpr a.2) a'.1 (mem_coe.mpr a'.2) c'.1 (mem_coe.mpr c'.2)
      c.1 (mem_coe.mpr c.2) hsum with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact absurd (Subtype.ext h1) hne
    · exact ⟨Subtype.ext h1, (Subtype.ext h2).symm⟩

/-- Theorem 1 of `lower-middle-energy/NOTES.md`, first inequality of (1): a Sidon set of reals
covered by `k` translates of an `L`-term arithmetic progression has size
`s ≤ √(k L) + √(k s)`. -/
theorem sidon_card_le_of_progressions {k L : ℕ} (δ : ℝ) (b : Fin k → ℝ)
    (S : Finset ℝ) (hS : IsSidon (S : Set ℝ))
    (hcover : ∀ a ∈ S, ∃ i : Fin k, ∃ j : ℕ, j < L ∧ a = b i + (j : ℝ) * δ) :
    (S.card : ℝ) ≤ Real.sqrt (k * L) + Real.sqrt (k * S.card) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero]
    positivity
  have hs1 : 1 ≤ S.card := hne.card_pos
  obtain ⟨a, ha⟩ := hne
  obtain ⟨-, j, hjL, -⟩ := hcover a ha
  have hL1 : 1 ≤ L := by omega
  set s : ℝ := (S.card : ℝ) with hs
  have hs0 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs1
  have hL0 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL1
  set p : ℝ := Real.sqrt L with hp
  set r : ℝ := Real.sqrt s with hr
  have hp2 : p ^ 2 = L := Real.sq_sqrt (by positivity)
  have hr2 : r ^ 2 = s := Real.sq_sqrt (by positivity)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  set u : ℕ := ⌈p * r⌉₊ with hu
  have hu1 : 1 ≤ u := Nat.ceil_pos.mpr (mul_pos hp0 hr0)
  have hu_ge : p * r ≤ u := Nat.le_ceil _
  have hu_lt : (u : ℝ) < p * r + 1 := Nat.ceil_lt_add_one (mul_pos hp0 hr0).le
  have window := sidon_card_sq_mul_le_of_progressions hu1 δ b S hS hcover
  have hcast₁ : ((L + u - 1 : ℕ) : ℝ) = (L : ℝ) + u - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hcast₂ : ((S.card + u - 1 : ℕ) : ℝ) = s + u - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have window_real := Nat.cast_le (α := ℝ).mpr window
  push_cast [hcast₁, hcast₂] at window_real
  change s ^ 2 * u ≤ (k : ℝ) * ((L : ℝ) + u - 1) * (s + u - 1) at window_real
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hu0 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  -- `s² (p r) ≤ k (p r) (p + r)²`
  have h1 : s ^ 2 * (p * r) ≤ (k : ℝ) * (p * r) * (p + r) ^ 2 := by
    calc s ^ 2 * (p * r) ≤ s ^ 2 * u := by gcongr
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

/-- The note's binary rows `A_k = {2 L 2^i + j : i < k, j < L}` (Theorem 1, "In particular"):
every Sidon subset has size `s ≤ √(k L) + √(k s)`. -/
theorem sidon_card_le_of_binaryRows {k L : ℕ} (S : Finset ℝ) (hS : IsSidon (S : Set ℝ))
    (hsub : ∀ a ∈ S, ∃ i : ℕ, i < k ∧ ∃ j : ℕ, j < L ∧ a = 2 * (L : ℝ) * 2 ^ i + (j : ℝ)) :
    (S.card : ℝ) ≤ Real.sqrt (k * L) + Real.sqrt (k * S.card) := by
  refine sidon_card_le_of_progressions 1 (fun i : Fin k => 2 * (L : ℝ) * 2 ^ (i : ℕ)) S hS ?_
  intro a ha
  obtain ⟨i, hi, j, hj, rfl⟩ := hsub a ha
  exact ⟨⟨i, hi⟩, j, hj, by simp⟩

end ErdosSwarm.Erdos530RowWindows
