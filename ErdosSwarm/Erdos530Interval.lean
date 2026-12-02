import ErdosSwarm.Erdos530Fibre
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Windowed upper bound for Sidon sets over a quotient interval (Erdős Problem 530)

Lean version of "Matching upper bound for a full interval" in
`experiments/erdos530/dense-structured/NOTES.md` §2. Write `π` for the reduction
`ZMod (L * q) → ZMod q` and `ρ z = (π z).val`.

* `sidon_card_sq_le_of_interval`: a Sidon set `T ⊆ ZMod (L * q)` of size `k` whose projection lies
  in `[0, d)` satisfies `h * k ^ 2 ≤ (d + h - 1) * (k + L * h - 1)` for every `h ≥ 1`. This is the
  notes' `k² ≤ (d + h − 1)(L + (k − 1)/h)` cleared of the division.
* `sidon_card_sq_le_of_val_lt`: the same bound without the notes' hypothesis `2 * (d - 1) < q`,
  which the proof doesn't use: each offset pair below is counted against its own residue, whether
  or not two offset pairs share one.
* `sidon_card_le_sqrt_of_val_lt`: taking `h = ⌈d ^ (3/4)⌉` gives
  `k ≤ √(L d) + (√L + 1) d ^ (1/4) + 1`, the notes' `√(L d) + O_L(d ^ (1/4))` made explicit.
* `sidon_card_mul_pred_le_mul_card_image_sub`: the notes' `|T| (|T| − 1) ≤ L |R − R| − 1` for a
  Sidon set `T` with projection `R = π(T)`.

Proof of the windowed bound: count `T` in the `d + h - 1` windows `ρ z ≤ x < ρ z + h`,
`x < d + h - 1`. Every point lies in exactly `h` windows, and Cauchy–Schwarz bounds `(h * k) ^ 2`
by `d + h - 1` times the sum of the squared window counts. That sum is `h * k` plus the number of
triples `(x, z, z')` with `z ≠ z'` both in window `x`. Such a triple is determined by the pair
`(z, z')` and the offsets `(a, b) = (x - ρ z, x - ρ z')` in `[0, h)²`, and for given offsets the
pairs have `π (z - z') = b - a`, so `sidon_card_offDiag_filter_castHom_sub_le` allows at most `L`
of them, and at most `L - 1` when `a = b`. So there are at most `L * h ^ 2 - h` triples.
-/

namespace ErdosSwarm.Erdos530

open Finset

/-- A Sidon set `T ⊆ ZMod (L * q)` whose projection to `ZMod q` lies in `[0, d)` satisfies
`h * |T| ^ 2 ≤ (d + h - 1) * (|T| + L * h - 1)` for every window length `h ≥ 1`. This is
`sidon_card_sq_le_of_interval` without its unused hypothesis `2 * (d - 1) < q`. -/
theorem sidon_card_sq_le_of_val_lt {q L d h : ℕ} [NeZero q] [NeZero L]
    (hh : 0 < h) (T : Finset (ZMod (L * q)))
    (hT : IsSidon (T : Set (ZMod (L * q))))
    (hTd : ∀ z ∈ T, (ZMod.castHom (dvd_mul_left q L) (ZMod q) z).val < d) :
    h * T.card ^ 2 ≤ (d + h - 1) * (T.card + L * h - 1) := by
  set π := ZMod.castHom (dvd_mul_left q L) (ZMod q)
  -- `W x` is the part of `T` in window `x`.
  set W : ℕ → Finset (ZMod (L * q)) := fun x =>
    T.filter fun z => (π z).val ≤ x ∧ x < (π z).val + h with hW
  -- Every point of `T` lies in exactly `h` windows.
  have hsum : ∑ x ∈ range (d + h - 1), (W x).card = h * T.card := by
    simp only [hW, card_filter]
    rw [sum_comm]
    have key : ∀ z ∈ T, (∑ x ∈ range (d + h - 1),
        if (π z).val ≤ x ∧ x < (π z).val + h then 1 else 0) = h := by
      intro z hz
      have hzd := hTd z hz
      have hIco : (range (d + h - 1)).filter (fun x => (π z).val ≤ x ∧ x < (π z).val + h)
          = Ico (π z).val ((π z).val + h) := by
        ext x
        simp only [mem_filter, mem_range, mem_Ico]
        constructor
        · rintro ⟨-, h1, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, h1, h2⟩
      rw [← card_filter, hIco, Nat.card_Ico]
      omega
    rw [sum_congr rfl key, sum_const, smul_eq_mul, mul_comm]
  -- Cauchy–Schwarz over the `d + h - 1` windows.
  have hcs := sq_sum_le_card_mul_sum_sq (s := range (d + h - 1)) (f := fun x => (W x).card)
  rw [hsum, card_range, Nat.cast_id] at hcs
  -- A squared window count is the count plus the number of ordered pairs of distinct points.
  have hsq : ∀ x, (W x).card ^ 2 = (W x).card + (W x).offDiag.card := by
    intro x
    have hle : (W x).card ≤ (W x).card * (W x).card := Nat.le_mul_self _
    rw [offDiag_card, sq]
    omega
  -- The ordered pairs of distinct points of window `x`, as a filter of `T.offDiag`.
  have hoffW : ∀ x, (W x).offDiag = T.offDiag.filter fun p =>
      ((π p.1).val ≤ x ∧ x < (π p.1).val + h) ∧ ((π p.2).val ≤ x ∧ x < (π p.2).val + h) := by
    intro x
    ext ⟨a, b⟩
    simp only [hW, mem_offDiag, mem_filter]
    tauto
  -- The windows containing both points of a pair inject into the offset pairs `(a, b)`.
  have hwin : ∀ p : ZMod (L * q) × ZMod (L * q),
      ((range (d + h - 1)).filter fun x =>
        ((π p.1).val ≤ x ∧ x < (π p.1).val + h) ∧ ((π p.2).val ≤ x ∧ x < (π p.2).val + h)).card
      ≤ ((range h ×ˢ range h).filter fun ab : ℕ × ℕ =>
        (π p.1).val + ab.1 = (π p.2).val + ab.2).card := by
    intro p
    refine card_le_card_of_injOn (fun x => (x - (π p.1).val, x - (π p.2).val)) ?_ ?_
    · intro x hx
      obtain ⟨-, ⟨h11, h12⟩, h21, h22⟩ := mem_filter.mp (mem_coe.mp hx)
      refine mem_coe.mpr (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩)
      · dsimp only
        omega
      · dsimp only
        omega
      · dsimp only
        omega
    · intro x hx y hy hxy
      obtain ⟨-, ⟨h11, -⟩, -⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨-, ⟨h11', -⟩, -⟩ := mem_filter.mp (mem_coe.mp hy)
      have hfst := congrArg Prod.fst hxy
      dsimp only at hfst
      omega
  -- For given offsets `(a, b)` the pairs have `π (z - z') = b - a`: at most `L` of them, and at
  -- most `L - 1` when `a = b`.
  have hpair : ∀ a b : ℕ,
      (T.offDiag.filter fun p => (π p.1).val + a = (π p.2).val + b).card
        ≤ if a = b then L - 1 else L := by
    intro a b
    have hsub : (T.offDiag.filter fun p => (π p.1).val + a = (π p.2).val + b)
        ⊆ T.offDiag.filter fun p => π (p.1 - p.2) = (b : ZMod q) - (a : ZMod q) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨hp1, ?_⟩
      have hcast := congrArg (Nat.cast : ℕ → ZMod q) hp2
      simp only [Nat.cast_add, ZMod.natCast_zmod_val] at hcast
      rw [map_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (hcast.trans (add_comm _ _))
    have hle := (card_le_card hsub).trans (sidon_card_offDiag_filter_castHom_sub_le T hT _)
    by_cases hab : a = b
    · subst hab
      simpa using hle
    · rw [if_neg hab]
      refine hle.trans ?_
      split_ifs
      · exact Nat.sub_le L 1
      · exact le_rfl
  -- So the windows hold at most `L * h ^ 2 - h` ordered pairs of distinct points in total.
  have hoff : ∑ x ∈ range (d + h - 1), (W x).offDiag.card + h ≤ L * h * h := by
    have hL : 1 ≤ L := NeZero.one_le
    have hle : ∑ x ∈ range (d + h - 1), (W x).offDiag.card
        ≤ ∑ ab ∈ range h ×ˢ range h, (if ab.1 = ab.2 then L - 1 else L) := by
      calc ∑ x ∈ range (d + h - 1), (W x).offDiag.card
          = ∑ p ∈ T.offDiag, ((range (d + h - 1)).filter fun x =>
              ((π p.1).val ≤ x ∧ x < (π p.1).val + h) ∧
                ((π p.2).val ≤ x ∧ x < (π p.2).val + h)).card := by
            simp only [hoffW, card_filter]
            exact sum_comm
        _ ≤ ∑ p ∈ T.offDiag, ((range h ×ˢ range h).filter fun ab : ℕ × ℕ =>
              (π p.1).val + ab.1 = (π p.2).val + ab.2).card := sum_le_sum fun p _ => hwin p
        _ = ∑ ab ∈ range h ×ˢ range h,
              (T.offDiag.filter fun p => (π p.1).val + ab.1 = (π p.2).val + ab.2).card := by
            simp only [card_filter]
            exact sum_comm
        _ ≤ ∑ ab ∈ range h ×ˢ range h, (if ab.1 = ab.2 then L - 1 else L) :=
            sum_le_sum fun ab _ => hpair ab.1 ab.2
    have hdiag : ∑ ab ∈ range h ×ˢ range h, (if ab.1 = ab.2 then 1 else 0) = h := by
      rw [sum_product]
      simp only [sum_ite_eq]
      rw [sum_congr rfl fun a ha => if_pos ha, sum_const, card_range, smul_eq_mul, mul_one]
    calc ∑ x ∈ range (d + h - 1), (W x).offDiag.card + h
        ≤ ∑ ab ∈ range h ×ˢ range h, (if ab.1 = ab.2 then L - 1 else L) + h :=
          Nat.add_le_add_right hle h
      _ = ∑ ab ∈ range h ×ˢ range h,
            ((if ab.1 = ab.2 then L - 1 else L) + (if ab.1 = ab.2 then 1 else 0)) := by
          rw [sum_add_distrib, hdiag]
      _ = ∑ ab ∈ range h ×ˢ range h, L := sum_congr rfl fun ab _ => by split_ifs <;> omega
      _ = L * h * h := by
          rw [sum_const, card_product, card_range, smul_eq_mul]
          ring
  -- Assemble, writing `L * h = m + 1`.
  obtain ⟨m, hm⟩ : ∃ m, L * h = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (NeZero.ne L) hh.ne')
  have hS : ∑ x ∈ range (d + h - 1), (W x).offDiag.card ≤ h * m := by
    rw [hm] at hoff
    linarith
  have hTm : T.card + L * h - 1 = T.card + m := by omega
  rw [hTm]
  refine Nat.le_of_mul_le_mul_left ?_ hh
  calc h * (h * T.card ^ 2) = (h * T.card) ^ 2 := by ring
    _ ≤ (d + h - 1) * ∑ x ∈ range (d + h - 1), (W x).card ^ 2 := hcs
    _ = (d + h - 1) * (h * T.card + ∑ x ∈ range (d + h - 1), (W x).offDiag.card) := by
        rw [sum_congr rfl fun x _ => hsq x, sum_add_distrib, hsum]
    _ ≤ (d + h - 1) * (h * T.card + h * m) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hS _)
    _ = h * ((d + h - 1) * (T.card + m)) := by ring

-- `hd` is in the statement because the notes assume it; the proof doesn't need it.
set_option linter.unusedVariables false in
/-- The windowed bound in the form of the notes: a Sidon set `T ⊆ ZMod (L * q)` whose projection
to `ZMod q` lies in `[0, d)`, with `2 * (d - 1) < q`, satisfies
`h * |T| ^ 2 ≤ (d + h - 1) * (|T| + L * h - 1)` for every window length `h ≥ 1`. -/
theorem sidon_card_sq_le_of_interval {q L d h : ℕ} [NeZero q] [NeZero L]
    (hd : 2 * (d - 1) < q) (hh : 0 < h) (T : Finset (ZMod (L * q)))
    (hT : IsSidon (T : Set (ZMod (L * q))))
    (hTd : ∀ z ∈ T, (ZMod.castHom (dvd_mul_left q L) (ZMod q) z).val < d) :
    h * T.card ^ 2 ≤ (d + h - 1) * (T.card + L * h - 1) :=
  sidon_card_sq_le_of_val_lt hh T hT hTd

/-- With `h = ⌈d ^ (3/4)⌉` the windowed bound gives `|T| ≤ √(L d) + (√L + 1) d ^ (1/4) + 1`: the
notes' `F_m(π⁻¹(I)) ≤ √(L d) + O_L(d ^ (1/4))` with an explicit error term. -/
theorem sidon_card_le_sqrt_of_val_lt {q L d : ℕ} [NeZero q] [NeZero L]
    (T : Finset (ZMod (L * q))) (hT : IsSidon (T : Set (ZMod (L * q))))
    (hTd : ∀ z ∈ T, (ZMod.castHom (dvd_mul_left q L) (ZMod q) z).val < d) :
    (T.card : ℝ) ≤ √((L : ℝ) * d) + (√(L : ℝ) + 1) * (d : ℝ) ^ (1 / 4 : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · -- `d = 0` forces `T = ∅`.
    have hTe : T = ∅ := eq_empty_of_forall_notMem fun z hz => Nat.not_lt_zero _ (hTd z hz)
    rw [hTe, card_empty, Nat.cast_zero]
    positivity
  -- `s = d ^ (1/4) ≥ 1` and `a = √L ≥ 1`.
  set s : ℝ := (d : ℝ) ^ (1 / 4 : ℝ) with hs
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  have hs1 : 1 ≤ s := Real.one_le_rpow hd1 (by norm_num)
  have hs4 : s ^ 4 = (d : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
    norm_num
  set a : ℝ := √(L : ℝ) with ha
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
  have ha1 : 1 ≤ a := Real.one_le_sqrt.mpr hL1
  have ha2 : a ^ 2 = (L : ℝ) := Real.sq_sqrt (Nat.cast_nonneg L)
  have hsqrt : √((L : ℝ) * d) = a * s ^ 2 := by
    rw [show (L : ℝ) * d = (a * s ^ 2) ^ 2 by rw [mul_pow, ha2, ← pow_mul, hs4]]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt]
  -- The window length `h = ⌈s ^ 3⌉`.
  have hH1 : s ^ 3 ≤ (⌈s ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have hH2 : (⌈s ^ 3⌉₊ : ℝ) < s ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hh : 0 < ⌈s ^ 3⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hmain := sidon_card_sq_le_of_val_lt hh T hT hTd
  set h : ℕ := ⌈s ^ 3⌉₊
  have hHpos : (0 : ℝ) < h := by exact_mod_cast hh
  -- The windowed bound over the reals, without the truncated subtractions.
  have hR : (h : ℝ) * (T.card : ℝ) ^ 2 ≤ (s ^ 4 + h) * (T.card + a ^ 2 * h) := by
    have h1 : ((d + h - 1 : ℕ) : ℝ) ≤ s ^ 4 + h := by
      rw [hs4]
      exact_mod_cast Nat.sub_le (d + h) 1
    have h2 : ((T.card + L * h - 1 : ℕ) : ℝ) ≤ T.card + a ^ 2 * h := by
      rw [ha2]
      exact_mod_cast Nat.sub_le (T.card + L * h) 1
    calc (h : ℝ) * (T.card : ℝ) ^ 2 = ((h * T.card ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (((d + h - 1) * (T.card + L * h - 1) : ℕ) : ℝ) := by exact_mod_cast hmain
      _ = ((d + h - 1 : ℕ) : ℝ) * ((T.card + L * h - 1 : ℕ) : ℝ) := Nat.cast_mul _ _
      _ ≤ (s ^ 4 + h) * (T.card + a ^ 2 * h) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  -- Divide by `h`, using `s ^ 4 ≤ s * h` and `h ≤ s ^ 3 + 1`.
  have hquad : (T.card : ℝ) ^ 2 ≤ (s + 1) * T.card + a ^ 2 * (s ^ 4 + s ^ 3 + 1) := by
    have hs4h : s ^ 4 ≤ s * h := by
      calc s ^ 4 = s * s ^ 3 := by ring
        _ ≤ s * h := mul_le_mul_of_nonneg_left hH1 (by positivity)
    have hmul : (h : ℝ) * (T.card : ℝ) ^ 2
        ≤ h * ((s + 1) * T.card + a ^ 2 * (s ^ 4 + s ^ 3 + 1)) := by
      calc (h : ℝ) * (T.card : ℝ) ^ 2 ≤ (s ^ 4 + h) * (T.card + a ^ 2 * h) := hR
        _ = (s ^ 4 + h) * T.card + a ^ 2 * h * (s ^ 4 + h) := by ring
        _ ≤ (s * h + h) * T.card + a ^ 2 * h * (s ^ 4 + (s ^ 3 + 1)) := by
            gcongr
        _ = h * ((s + 1) * T.card + a ^ 2 * (s ^ 4 + s ^ 3 + 1)) := by ring
    exact le_of_mul_le_mul_left hmul hHpos
  -- A real `k > a (s² + s) + s + 1` has `k (k - (s + 1)) > a² (s² + s)² ≥ a² (s⁴ + s³ + 1)`.
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < a * (s ^ 2 + s) := by positivity
  have hlt1 : a * (s ^ 2 + s) < (T.card : ℝ) - (s + 1) := by linarith
  have hlt2 : a * (s ^ 2 + s) < (T.card : ℝ) := by linarith
  have hprod : a * (s ^ 2 + s) * (a * (s ^ 2 + s)) < (T.card : ℝ) * ((T.card : ℝ) - (s + 1)) :=
    mul_lt_mul'' hlt2 hlt1 hpos.le hpos.le
  have hpoly : a ^ 2 * (s ^ 4 + s ^ 3 + 1) ≤ a * (s ^ 2 + s) * (a * (s ^ 2 + s)) := by
    have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
    have : 0 ≤ a ^ 2 * (s ^ 3 + s ^ 2 - 1) := by
      have : 0 ≤ s ^ 2 := by positivity
      exact mul_nonneg (by positivity) (by linarith)
    nlinarith
  nlinarith

/-- For a Sidon set `T ⊆ ZMod (L * q)` with projection `R = π(T)`, `|T| (|T| - 1) ≤ L |R - R| - 1`:
the ordered pairs of distinct elements of `T` are split by the projection of their difference,
which lies in `R - R`; each class has at most `L` pairs, and the class of `0` at most `L - 1`. -/
theorem sidon_card_mul_pred_le_mul_card_image_sub {q L : ℕ} [NeZero q] [NeZero L]
    (T : Finset (ZMod (L * q))) (hT : IsSidon (T : Set (ZMod (L * q)))) :
    T.card * (T.card - 1) ≤ L * (((T.image (ZMod.castHom (dvd_mul_left q L) (ZMod q))) ×ˢ
      (T.image (ZMod.castHom (dvd_mul_left q L) (ZMod q)))).image fun p => p.1 - p.2).card - 1 := by
  set π := ZMod.castHom (dvd_mul_left q L) (ZMod q)
  set D := ((T.image π) ×ˢ (T.image π)).image fun p => p.1 - p.2
  rcases T.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have h0 : (0 : ZMod q) ∈ D :=
    mem_image.mpr ⟨(π z, π z),
      mem_product.mpr ⟨mem_image_of_mem π hz, mem_image_of_mem π hz⟩, sub_self _⟩
  have hL : 1 ≤ L := NeZero.one_le
  have hmaps : ∀ p ∈ T.offDiag, π (p.1 - p.2) ∈ D := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := mem_offDiag.mp hp
    exact mem_image.mpr ⟨(π p.1, π p.2),
      mem_product.mpr ⟨mem_image_of_mem π h1, mem_image_of_mem π h2⟩, (map_sub π _ _).symm⟩
  have hle : T.offDiag.card ≤ ∑ r ∈ D, (if r = 0 then L - 1 else L) := by
    rw [card_eq_sum_card_fiberwise hmaps]
    exact sum_le_sum fun r _ => sidon_card_offDiag_filter_castHom_sub_le T hT r
  have hone : ∑ r ∈ D, (if r = 0 then 1 else 0) = 1 := by
    rw [sum_ite_eq' D 0, if_pos h0]
  have hsum : ∑ r ∈ D, (if r = 0 then L - 1 else L) + 1 = L * D.card := by
    calc ∑ r ∈ D, (if r = 0 then L - 1 else L) + 1
        = ∑ r ∈ D, ((if r = 0 then L - 1 else L) + (if r = 0 then 1 else 0)) := by
          rw [sum_add_distrib, hone]
      _ = ∑ r ∈ D, L := sum_congr rfl fun r _ => by split_ifs <;> omega
      _ = L * D.card := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [Nat.mul_sub_one, ← offDiag_card]
  omega

end ErdosSwarm.Erdos530
