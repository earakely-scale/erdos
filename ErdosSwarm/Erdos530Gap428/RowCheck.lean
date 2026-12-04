import ErdosSwarm.Erdos530Gap428.RowConsts
import ErdosSwarm.Erdos530Gap428.RowPacked

/-!
# A kernel-evaluable test for one cell of the 1/135 row of Erdős #530

`rowCheck i c A` takes a level `c` and the charges of cell `i` packed into one
number `A` with 96-bit digits. It tests, on binary representations, that the
charges are below `2²⁴`, that the 3,782 nodal inequalities hold (one guard-bit
test), and the final inequality with the exact grid energy. `row_of_check`
turns a successful test into the statement of `row_certificate` for the cell.
The number `A` may come from any computation: the charges are defined as its
digits.
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset Packed

theorem ev_trunc {B n N : ℕ} {f : ℕ → ℕ} (hf : ∀ k, n ≤ k → f k = 0) (hn : n ≤ N) :
    ev B f N = ev B f n := by
  rw [← ev_low B f hn]
  refine ev_congr fun k _ => ?_
  by_cases h : k < n
  · simp [h]
  · simp [h, hf k (Nat.not_lt.mp h)]

theorem ev_single (B c n : ℕ) : ev B (fun m => if m = 0 then c else 0) (n + 1) = c := by
  rw [ev_succ']
  have h : ev B (fun k => (fun m => if m = 0 then c else 0) (k + 1)) n = 0 :=
    sum_eq_zero fun k _ => by simp
  rw [h]
  simp

theorem digit_shiftRight (x s j : ℕ) : digit 96 (x >>> (96 * s)) j = digit 96 x (j + s) := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3
  ring

/-- The sum of the products of the first `n` digits of `l` and `r`. The
recursor keeps the kernel's evaluation short. -/
def dotL (n r l : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k ih => (l >>> (96 * k) &&& 79228162514264337593543950335) *
      (r >>> (96 * k) &&& 79228162514264337593543950335) + ih) n

theorem dotL_eq (n r l : ℕ) : dotL n r l = ∑ k ∈ range n, digit 96 l k * digit 96 r k := by
  have hm : (79228162514264337593543950335 : ℕ) = 2 ^ 96 - 1 := by norm_num
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    show (l >>> (96 * n) &&& 79228162514264337593543950335) *
      (r >>> (96 * n) &&& 79228162514264337593543950335) + dotL n r l = _
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, add_comm]
    rfl

/-- The ordinate integers of cell `i` as one number; node `j` is digit `j + 1343`. -/
def numPacked (i : ℕ) : ℕ :=
  2 ^ (96 * (i + 1343)) *
      ((5432 - Cn i - (i - 531)) * winP0 -
          ((winP1 - winP1 % 2 ^ (96 * (531 - i))) -
            (531 - i) * (winP0 - winP0 % 2 ^ (96 * (531 - i)))) +
        2 * Cn (i - 1) * winQ0 + center i) +
    2 ^ (96 * i) *
      ((Cn (i - 1) + (i - 534 - min (i - 534) 1344) + (min (i - 534) 1344 - 1343)) * revP0 +
          ((revP1 - revP1 % 2 ^ (96 * (1343 - min (i - 534) 1344))) -
            (1343 - min (i - 534) 1344) *
              (revP0 - revP0 % 2 ^ (96 * (1343 - min (i - 534) 1344)))) +
        2 * (2716 - Cn i) * revQ0)

theorem winP_eq_zero {m : ℕ} (hm : 1344 ≤ m) : winP m = 0 := by
  unfold winP
  rw [scoreP_eq_zero hm]
  simp

theorem winQ_eq_zero {m : ℕ} (hm : 1344 ≤ m) : winQ m = 0 := by
  unfold winQ
  rw [scoreQ_eq_zero hm]
  simp

theorem rightC_eq_zero (i : ℕ) {m : ℕ} (hm : 1344 ≤ m) : rightC i m = 0 := by
  rw [rightC, rightW, winP_eq_zero hm, winQ_eq_zero hm, if_neg (by omega)]
  simp

theorem leftW_eq_zero (i : ℕ) {t : ℕ} (ht : 1344 ≤ t) : leftW i t = 0 := by
  simp [leftW, revP, revQ, Nat.not_lt.mpr ht]

theorem numPacked_eq {i : ℕ} (hi : i < 1891) : numPacked i = ev 96 (numsh i) 5125 := by
  have hR : ev 96 (fun t => if i + 1343 ≤ t then rightC i (t - (i + 1343)) else 0) 5125 =
      2 ^ (96 * (i + 1343)) * (ev 96 (rightW i) 1344 + center i) := by
    have h := ev_shift 96 (rightC i) (i + 1343) (3782 - i)
    rw [show i + 1343 + (3782 - i) = 5125 by omega] at h
    rw [h, ev_trunc (fun k hk => rightC_eq_zero i hk) (by omega : 1344 ≤ 3782 - i)]
    have e : rightC i = fun m => rightW i m + (fun m => if m = 0 then center i else 0) m := rfl
    rw [e, ev_add, ev_single 96 (center i) 1343]
  have hL : ev 96 (fun t => if i ≤ t then leftW i (t - i) else 0) 5125 =
      2 ^ (96 * i) * ev 96 (leftW i) 1344 := by
    have h := ev_shift 96 (leftW i) i (5125 - i)
    rw [show i + (5125 - i) = 5125 by omega] at h
    rw [h, ev_trunc (fun k hk => leftW_eq_zero i hk) (by omega : 1344 ≤ 5125 - i)]
  have e : numsh i = fun t => (fun t => if i + 1343 ≤ t then rightC i (t - (i + 1343)) else 0) t +
      (fun t => if i ≤ t then leftW i (t - i) else 0) t := rfl
  rw [e, ev_add, hR, hL, ev_rightW winP0_eq winP1_eq winQ0_eq hi,
    ev_leftW revP0_eq revP1_eq revQ0_eq i]
  rfl

theorem center_le (i : ℕ) : center i ≤ 2 * (8192 * 2 ^ 40) := by
  unfold center
  refine le_trans (min_le_right _ _) ?_
  unfold numRight
  have h₁ := Nat.mul_le_mul (show 5432 - Cn i - Cn (i + 1) ≤ 8192 by omega)
    (score_lt (gapN i i)).1.le
  have h₂ := Nat.mul_le_mul (show 2 * Cn (i - 1) ≤ 8192 by have := Cn_le (i - 1); omega)
    (score_lt (gapN i i)).2.le
  linarith

theorem rightC_le (i m : ℕ) : rightC i m ≤ 4 * (8192 * 2 ^ 40) := by
  have h₁ := Nat.mul_le_mul
    (show 5432 - Cn i - (i - 531) - (m - (531 - i)) ≤ 8192 by omega) (winP_lt m).le
  have h₂ := Nat.mul_le_mul (show 2 * Cn (i - 1) ≤ 8192 by have := Cn_le (i - 1); omega)
    (winQ_lt m).le
  have h₃ := center_le i
  rw [rightC, rightW]
  split_ifs <;> linarith

theorem leftW_le {i : ℕ} (hi : i < 1891) (t : ℕ) : leftW i t ≤ 3 * (8192 * 2 ^ 40) := by
  rcases Nat.lt_or_ge t 1344 with ht | ht
  · have h₁ := Nat.mul_le_mul
      (show Cn (i - 1) + (i - 534 - min (i - 534) 1344) + (min (i - 534) 1344 - 1343) ≤ 8192 by
        have := Cn_le (i - 1); omega) (revP_lt t).le
    have h₂ := Nat.mul_le_mul
      (show t - (1343 - min (i - 534) 1344) ≤ 8192 by omega) (revP_lt t).le
    have hq : revQ t < 2 ^ 40 := by
      unfold revQ
      split_ifs
      exact winQ_lt _
    have h₃ := Nat.mul_le_mul (show 2 * (2716 - Cn i) ≤ 8192 by omega) hq.le
    rw [leftW]
    linarith
  · rw [leftW_eq_zero i ht]
    positivity

theorem numsh_lt {i : ℕ} (hi : i < 1891) (t : ℕ) : numsh i t < 2 ^ 70 := by
  have h₁ := rightC_le i (t - (i + 1343))
  have h₂ := leftW_le hi (t - i)
  have h₃ : (7 : ℕ) * (8192 * 2 ^ 40) < 2 ^ 70 := by norm_num
  unfold numsh
  split_ifs <;> linarith

/-- The repunit with `n` digits. -/
def ones (n : ℕ) : ℕ := (2 ^ (96 * n) - 1) / (2 ^ 96 - 1)

/-- The test for cell `i` with level `c / 2²⁰` and packed charges `A`. -/
def rowCheck (i c A : ℕ) : Bool :=
  force A fun A => force (A * kernelK % 2 ^ (96 * 5125)) fun X =>
    force (X >>> (96 * 1343)) fun Y =>
      Nat.blt 0 c && (Nat.blt c (2 ^ 60) && (Nat.blt A (2 ^ (96 * 3782)) &&
        (Nat.beq (A &&& (2 ^ 96 - 2 ^ 24) * ones 3782) 0 &&
        (Nat.beq ((5432 * X + 134400 * numPacked i + 2 ^ 95 * ones 5125 -
              2 ^ (96 * 1343) * (134400 * (5432 * c + 5431) * ones 3782)) &&&
            (2 ^ 95 * ones 5125)) (2 ^ 95 * ones 5125) &&
        Nat.ble (dotL 3782 Y A + 21710650484793801084291) (37768868659200 * c)))))

theorem area_eq : area = 106811 / 100 := by
  norm_num [area, windows]

theorem centerWeight_eq : centerWeight = 849691 / 100 := by
  norm_num [centerWeight, W, weight, windows]

/-- A successful test gives the certificate of the cell. -/
theorem row_of_check {i c A : ℕ} (hi : i < 1891) (h : rowCheck i c A = true) :
    ∃ (a : Node → ℤ) (c : ℚ), 0 < c ∧ (∀ j, c ≤ ordinate ⟨i, hi⟩ j + gridPotential a j) ∧
      2 * s * (s + peak / 10000) <
        2 * 134 * c - gridEnergy a - 135 * area - centerWeight / 10 ^ 14 := by
  rw [rowCheck, force_eq, force_eq, force_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hc, hc60, hA, hmask, hguard, hE⟩ := h
  have hc' : 0 < c := Nat.ble_eq.mp hc
  have hc60' : c < 2 ^ 60 := Nat.ble_eq.mp hc60
  have hA' : A < 2 ^ (96 * 3782) := Nat.ble_eq.mp hA
  have hmask' : A &&& (2 ^ 96 - 2 ^ 24) * ones 3782 = 0 := Nat.eq_of_beq_eq_true hmask
  have hguard' := Nat.eq_of_beq_eq_true hguard
  have hE' : dotL 3782 ((A * kernelK % 2 ^ (96 * 5125)) >>> (96 * 1343)) A +
      21710650484793801084291 ≤ 37768868659200 * c := Nat.ble_eq.mp hE
  simp only [ones] at hmask' hguard'
  have ha0 : ∀ k, 3782 ≤ k → digit 96 A k = 0 := fun k hk => digit_eq_zero hA' hk
  have hmaskev : ev 96 (fun _ => 2 ^ 96 - 2 ^ 24) 3782 =
      (2 ^ 96 - 2 ^ 24) * ((2 ^ (96 * 3782) - 1) / (2 ^ 96 - 1)) := by
    rw [← ev_one 96 3782 (by norm_num), ← ev_const_mul]
    exact ev_congr fun k _ => (mul_one _).symm
  have ha : ∀ k, digit 96 A k < 2 ^ 24 := fun k => by
    rcases Nat.lt_or_ge k 3782 with hk | hk
    · exact digit_lt_of_and_eq_zero (by norm_num) (by rw [hmaskev]; exact hmask') hk
    · rw [ha0 k hk]
      norm_num
  have hAev : A = ev 96 (digit 96 A) 3782 := (ev_digit hA').symm
  have hX := prod_eq ha0 ha hAev kernelK_eq
  have hthr : 134400 * (5432 * c + 5431) < 2 ^ 95 := by
    norm_num at hc60' ⊢
    omega
  have hnode : ∀ j < 3782, 134400 * (5432 * c + 5431) ≤
      134400 * num scoreP scoreQ i j + 5432 * pot (digit 96 A) j := fun j hj => by
    have := nodal_of_guard (numsh := numsh i) ha0 ha hAev kernelK_eq (fun t => numsh_lt hi t)
      (numPacked_eq hi) hthr hguard' hj
    rwa [numsh_node hi] at this
  have hEsum : dotL 3782 ((A * kernelK % 2 ^ (96 * 5125)) >>> (96 * 1343)) A =
      ∑ j ∈ range 3782, digit 96 A j * pot (digit 96 A) j := by
    rw [dotL_eq]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [digit_shiftRight, hX, digit_ev (fun t ht =>
      lt_of_le_of_lt (conv_wsh_le ha (by omega)) (by norm_num)) (by omega),
      ← pot_eq_conv ha0]
  refine row_of_facts ⟨i, hi⟩ (digit 96 A) c _ (fun j => num scoreP scoreQ i j) hc'
    (fun j => num_le scoreP scoreQ scoreP_le scoreQ_le ⟨i, hi⟩ j) hnode hEsum.ge ?_
  have hq : ((dotL 3782 ((A * kernelK % 2 ^ (96 * 5125)) >>> (96 * 1343)) A : ℕ) : ℚ) +
      21710650484793801084291 ≤ 37768868659200 * (c : ℚ) := by
    exact_mod_cast hE'
  have h₂ : ((dotL 3782 ((A * kernelK % 2 ^ (96 * 5125)) >>> (96 * 1343)) A : ℕ) : ℚ) /
      (134400 * 2 ^ 40) ≤
      (37768868659200 * (c : ℚ) - 21710650484793801084291) / (134400 * 2 ^ 40) :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have h₃ : (37768868659200 * (c : ℚ) - 21710650484793801084291) / (134400 * 2 ^ 40) =
      2 * 134 * ((c : ℚ) / 2 ^ 20) - 21710650484793801084291 / (134400 * 2 ^ 40) := by
    ring
  have h₄ : 2 * s * (s + peak / 10000) + 135 * area + centerWeight / 10 ^ 14 <
      21710650484793801084291 / (134400 * 2 ^ 40) := by
    rw [area_eq, centerWeight_eq, s, peak]
    norm_num
  linarith

end ErdosSwarm.Erdos530Gap428
