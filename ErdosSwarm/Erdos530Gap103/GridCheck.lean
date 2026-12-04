import ErdosSwarm.Erdos530Gap428.RowCheck
import ErdosSwarm.Erdos530Gap103.GridQuadratic

/-!
# A kernel-evaluable test for one centre of the `R = 32` grid certificate of Erdős #530

`gridCheck i L OV A` takes a centre `i`, a level `L`, an overlap bound `OV` and the charges
packed into one number `A` with 96-bit digits (unit `1/512000`). It tests, on binary
representations, the two nodal inequalities at the 769 nodes (one guard-bit test each), the
bound `OV` on the correlation of the weighted charges with every translate of the envelope in
both orientations (two guard-bit tests), and the final inequality with the exact grid energy.
`facts_of_check` reads these facts off a successful test. The number `A` may come from any
computation: the charges are defined as its digits.

Integer units: `kap` is `29400` times the kernel on the grid, `vInt` is `588000` times the grid
ordinate, `node` and `envN` are `12000` times the profile and the envelope.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset ErdosSwarm.Erdos530Gap428.Packed
open ErdosSwarm.Erdos530Gap428 (ones dotL dotL_eq digit_shiftRight ev_trunc)

/-- `29400·W(d/24)` at index `t = d + 167`: the tent `17·max(0, 168 − |d|)` and the diagonal. -/
def kap (t : ℕ) : ℕ := 17 * (168 - (max t 167 - min t 167)) + if t = 167 then 225792 else 0

/-- The kernel sequence as one number: the tent is the square of a repunit. -/
def kernelK : ℕ := 17 * ones 168 ^ 2 + 225792 * 2 ^ (96 * 167)

theorem kernelK_eq : kernelK = ev 96 kap 335 := by
  have h : evAcc 96 kap 335 0 = kernelK := by decide +kernel
  rw [← h, evAcc_zero]

/-- The kernel sequence moved to the centre `i`. -/
def kapSh (i k : ℕ) : ℕ := if i ≤ k then kap (k - i) else 0

/-- The profile heights in thousandths. -/
def heights (q : ℕ) : ℕ :=
  match q with
  | 0 => 1000 | 1 => 825 | 2 => 665 | 3 => 515 | 4 => 390
  | 5 => 275 | 6 => 175 | 7 => 85 | 8 => 5 | _ => 0

/-- `12000·profile(m/24)`. -/
def node (m : ℕ) : ℕ := heights (m / 12) * (12 - m % 12) + heights (m / 12 + 1) * (m % 12)

/-- `12000·envelope(n)`. -/
def envN (n : ℕ) : ℕ := node (n - 2)

/-- The envelope read from its last nonzero offset down. -/
def envR (t : ℕ) : ℕ := if t < 110 then envN (109 - t) else 0

/-- `588000·vGrid(d)`. -/
def vInt (d : ℕ) : ℕ := min 7644 (170 * (169 - max d 1))

/-- The charges of `A` weighted by the grid ordinate around the centre `i`. -/
def wOf (A i k : ℕ) : ℕ := digit 96 A k * vInt (max k i - min k i)

/-- Fields of 16 bits moved to digits of 96 bits. -/
def expand (C : ℕ) : ℕ :=
  force C fun C => evAcc 96 (fun k => (C >>> (16 * k)) &&& 65535) 769 0

/-- The test for centre `i` with level `L / 15052800000`, overlap bound `OV` and packed
charges `A`. -/
def gridCheck (i L OV A : ℕ) : Bool :=
  force A fun A => force (A * kernelK) fun X => force (kernelK <<< (96 * i)) fun Ki =>
  force (evAcc 96 (fun k => ((A >>> (96 * k)) &&& 79228162514264337593543950335) *
      vInt (max k i - min k i)) 769 0) fun W =>
  force (evAcc 96 envN 110 0) fun EL => force (evAcc 96 envR 110 0) fun ER =>
  force (2 ^ 95 * ones 1104) fun G => force (2 ^ (96 * 167) * (L * ones 769)) fun T =>
  force (2 ^ 95 * ones 879) fun H =>
    Nat.blt A (2 ^ (96 * 769)) && (Nat.beq (A &&& (2 ^ 96 - 2 ^ 16) * ones 769) 0 &&
    (Nat.blt L (2 ^ 95) && (Nat.blt OV (2 ^ 95) &&
    (Nat.beq ((X + 4991488 * Ki + G - T) &&& G) G &&
    (Nat.beq ((X + 2495744 * Ki + 1907746713 * ones 1104 + G - T) &&& G) G &&
    (Nat.beq ((OV * ones 879 + H - W * EL) &&& H) H &&
    (Nat.beq ((OV * ones 879 + H - W * ER) &&& H) H &&
    Nat.blt (37438679161447224622276 + 140625 * dotL 769 (X >>> (96 * 167)) A + 5849400 * OV)
      (4463998560000 * L + 223183472530636800 * node i))))))))

theorem kap_eq_zero {t : ℕ} (ht : 335 ≤ t) : kap t = 0 := by
  unfold kap
  rw [if_neg (by omega)]
  omega

theorem kap_le (t : ℕ) : kap t ≤ 228648 := by
  unfold kap
  split_ifs <;> omega

theorem kapSh_le (i k : ℕ) : kapSh i k ≤ 228648 := by
  unfold kapSh
  split_ifs
  · exact kap_le _
  · omega

theorem vInt_le (d : ℕ) : vInt d ≤ 7644 := Nat.min_le_left _ _

theorem heights_le (q : ℕ) : heights q ≤ 1000 := by
  unfold heights
  split <;> norm_num

theorem heights_eq_zero {q : ℕ} (hq : 9 ≤ q) : heights q = 0 := by
  unfold heights
  split <;> omega

theorem node_le (m : ℕ) : node m ≤ 12000 := by
  unfold node
  calc heights (m / 12) * (12 - m % 12) + heights (m / 12 + 1) * (m % 12)
      ≤ 1000 * (12 - m % 12) + 1000 * (m % 12) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (heights_le _))
          (Nat.mul_le_mul_right _ (heights_le _))
    _ = 12000 := by omega

theorem node_eq_zero {m : ℕ} (hm : 108 ≤ m) : node m = 0 := by
  unfold node
  rw [heights_eq_zero (by omega), heights_eq_zero (by omega)]
  simp

theorem envN_eq_zero {n : ℕ} (hn : 110 ≤ n) : envN n = 0 := node_eq_zero (by omega)

theorem envN_le (n : ℕ) : envN n ≤ 12000 := node_le _

theorem envR_eq_zero {t : ℕ} (ht : 110 ≤ t) : envR t = 0 := by
  unfold envR
  rw [if_neg (by omega)]

theorem envR_le (t : ℕ) : envR t ≤ 12000 := by
  unfold envR
  split_ifs
  · exact envN_le _
  · omega

private theorem ev_const (c n : ℕ) :
    ev 96 (fun _ => c) n = c * ((2 ^ (96 * n) - 1) / (2 ^ 96 - 1)) := by
  rw [← ev_one 96 n (by norm_num), ← ev_const_mul]
  exact ev_congr fun k _ => (mul_one c).symm

private theorem ev_guard (n : ℕ) :
    ev 96 (fun _ => 2 ^ (96 - 1)) n = 2 ^ 95 * ((2 ^ (96 * n) - 1) / (2 ^ 96 - 1)) :=
  ev_const _ n

/-- The facts a successful test establishes about the digits of `A`. -/
theorem facts_of_check {i L OV A : ℕ} (hi : i ≤ 384) (h : gridCheck i L OV A = true) :
    (∀ k, digit 96 A k < 2 ^ 16) ∧ (∀ k, 769 ≤ k → digit 96 A k = 0) ∧
    (∀ j < 769, L ≤ conv (digit 96 A) kap (j + 167) + 4991488 * kapSh i (j + 167)) ∧
    (∀ j < 769, L ≤ conv (digit 96 A) kap (j + 167) + 2495744 * kapSh i (j + 167) +
      1907746713) ∧
    (∀ t < 879, conv (wOf A i) envN t ≤ OV) ∧ (∀ t < 879, conv (wOf A i) envR t ≤ OV) ∧
    37438679161447224622276 +
        140625 * ∑ k ∈ range 769, digit 96 A k * conv (digit 96 A) kap (k + 167) +
        5849400 * OV <
      4463998560000 * L + 223183472530636800 * node i := by
  rw [gridCheck] at h
  simp only [force_eq, Bool.and_eq_true] at h
  obtain ⟨hA, hmask, hL, hOV, hg1, hg2, hoL, hoR, hfin⟩ := h
  have hA' : A < 2 ^ (96 * 769) := Nat.ble_eq.mp hA
  have hmask' : A &&& (2 ^ 96 - 2 ^ 16) * ones 769 = 0 := Nat.eq_of_beq_eq_true hmask
  have hL' : L < 2 ^ 95 := Nat.ble_eq.mp hL
  have hOV' : OV < 2 ^ 95 := Nat.ble_eq.mp hOV
  have hg1' := Nat.eq_of_beq_eq_true hg1
  have hg2' := Nat.eq_of_beq_eq_true hg2
  have hoL' := Nat.eq_of_beq_eq_true hoL
  have hoR' := Nat.eq_of_beq_eq_true hoR
  have hfin' := Nat.ble_eq.mp hfin
  simp only [ones] at hmask' hg1' hg2' hoL' hoR'
  have ha0 : ∀ k, 769 ≤ k → digit 96 A k = 0 := fun k hk => digit_eq_zero hA' hk
  have ha : ∀ k, digit 96 A k < 2 ^ 16 := fun k => by
    rcases Nat.lt_or_ge k 769 with hk | hk
    · exact digit_lt_of_and_eq_zero (by norm_num) (by rw [ev_const]; exact hmask') hk
    · rw [ha0 k hk]
      norm_num
  have hAev : A = ev 96 (digit 96 A) 769 := (ev_digit hA').symm
  have hconv : ∀ t, t < 1104 → conv (digit 96 A) kap t ≤ 1104 * (2 ^ 16 * 228648) :=
    fun t ht => le_trans (conv_le (fun k => (ha k).le) kap_le t)
      (Nat.mul_le_mul_right _ (by omega))
  have hX : A * kernelK = ev 96 (conv (digit 96 A) kap) 1104 := by
    rw [← ev_mul_ev 96 ha0 (fun k hk => kap_eq_zero hk) (show 769 + 335 ≤ 1104 by norm_num),
      ← hAev, ← kernelK_eq]
  have hKi : kernelK <<< (96 * i) = ev 96 (kapSh i) 1104 := by
    rw [Nat.shiftLeft_eq, kernelK_eq, mul_comm, ← ev_shift 96 kap i 335]
    exact (ev_trunc (f := kapSh i) (fun k hk => by
      unfold kapSh
      rw [if_pos (by omega)]
      exact kap_eq_zero (by omega)) (by omega)).symm
  have hT : ev 96 (fun t => if 167 ≤ t ∧ t < 936 then L else 0) 1104 =
      2 ^ (96 * 167) * (L * ((2 ^ (96 * 769) - 1) / (2 ^ 96 - 1))) := by
    have e2 : ev 96 (fun t => if 167 ≤ t ∧ t < 936 then L else 0) 936 =
        ev 96 (fun k => if 167 ≤ k then L else 0) (167 + 769) :=
      ev_congr fun k hk => by simp only [hk, and_true]
    have e3 : ev 96 (fun k => if 167 ≤ k then L else 0) (167 + 769) =
        2 ^ (96 * 167) * ev 96 (fun _ => L) 769 := ev_shift 96 (fun _ => L) 167 769
    have e1 : ev 96 (fun t => if 167 ≤ t ∧ t < 936 then L else 0) 1104 =
        ev 96 (fun t => if 167 ≤ t ∧ t < 936 then L else 0) 936 :=
      ev_trunc (fun k hk => by
        show (if 167 ≤ k ∧ k < 936 then L else 0) = 0
        rw [if_neg (by omega)]) (by norm_num)
    rw [e1, e2, e3, ev_const]
  have hthr : ∀ k < 1104, (fun t => if 167 ≤ t ∧ t < 936 then L else 0) k < 2 ^ (96 - 1) :=
    fun k _ => by
      show (if 167 ≤ k ∧ k < 936 then L else 0) < 2 ^ (96 - 1)
      split_ifs
      · exact hL'
      · norm_num
  have key1 := fun (j : ℕ) (hj : j < 1104) => le_of_guard (B := 96) (n := 1104) (by norm_num)
    (f := fun t => if 167 ≤ t ∧ t < 936 then L else 0)
    (g := fun t => conv (digit 96 A) kap t + 4991488 * kapSh i t) hthr
    (fun k hk => by
      have h₁ := hconv k hk
      have h₂ := kapSh_le i k
      show conv (digit 96 A) kap k + 4991488 * kapSh i k < 2 ^ (96 - 1)
      norm_num at h₁ ⊢
      omega)
    (by rw [ev_add, ev_const_mul, ← hX, ← hKi, ev_guard, hT]; exact hg1') (j := j) hj
  have key2 := fun (j : ℕ) (hj : j < 1104) => le_of_guard (B := 96) (n := 1104) (by norm_num)
    (f := fun t => if 167 ≤ t ∧ t < 936 then L else 0)
    (g := fun t => conv (digit 96 A) kap t + 2495744 * kapSh i t + 1907746713) hthr
    (fun k hk => by
      have h₁ := hconv k hk
      have h₂ := kapSh_le i k
      show conv (digit 96 A) kap k + 2495744 * kapSh i k + 1907746713 < 2 ^ (96 - 1)
      norm_num at h₁ ⊢
      omega)
    (by rw [ev_add, ev_add, ev_const_mul, ev_const, ← hX, ← hKi, ev_guard, hT]; exact hg2') (j := j) hj
  have hw0 : ∀ k, 769 ≤ k → wOf A i k = 0 := fun k hk => by
    unfold wOf
    rw [ha0 k hk, zero_mul]
  have hwle : ∀ k, wOf A i k ≤ 2 ^ 16 * 7644 := fun k =>
    Nat.mul_le_mul (ha k).le (vInt_le _)
  have hW : evAcc 96 (fun k => ((A >>> (96 * k)) &&& 79228162514264337593543950335) *
      vInt (max k i - min k i)) 769 0 = ev 96 (wOf A i) 769 := by
    rw [evAcc_zero]
    refine ev_congr fun k _ => ?_
    have hm : (79228162514264337593543950335 : ℕ) = 2 ^ 96 - 1 := by norm_num
    unfold wOf
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    rfl
  have hWL : ev 96 (wOf A i) 769 * ev 96 envN 110 = ev 96 (conv (wOf A i) envN) 879 :=
    ev_mul_ev 96 hw0 (fun k hk => envN_eq_zero hk) (by norm_num)
  have hWR : ev 96 (wOf A i) 769 * ev 96 envR 110 = ev 96 (conv (wOf A i) envR) 879 :=
    ev_mul_ev 96 hw0 (fun k hk => envR_eq_zero hk) (by norm_num)
  have keyL := fun (j : ℕ) (hj : j < 879) => le_of_guard (B := 96) (n := 879) (by norm_num)
    (f := conv (wOf A i) envN) (g := fun _ => OV)
    (fun k hk => by
      have h₁ := conv_le hwle envN_le k
      norm_num at h₁ ⊢
      omega)
    (fun k _ => hOV')
    (by rw [ev_const, ev_guard, ← hWL, ← hW, ← evAcc_zero 96 envN 110]; exact hoL') (j := j) hj
  have keyR := fun (j : ℕ) (hj : j < 879) => le_of_guard (B := 96) (n := 879) (by norm_num)
    (f := conv (wOf A i) envR) (g := fun _ => OV)
    (fun k hk => by
      have h₁ := conv_le hwle envR_le k
      norm_num at h₁ ⊢
      omega)
    (fun k _ => hOV')
    (by rw [ev_const, ev_guard, ← hWR, ← hW, ← evAcc_zero 96 envR 110]; exact hoR') (j := j) hj
  have hE : dotL 769 ((A * kernelK) >>> (96 * 167)) A =
      ∑ k ∈ range 769, digit 96 A k * conv (digit 96 A) kap (k + 167) := by
    rw [dotL_eq]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [digit_shiftRight, hX, digit_ev (fun t ht =>
      lt_of_le_of_lt (hconv t ht) (by norm_num)) (by omega)]
  rw [hE] at hfin'
  refine ⟨ha, ha0, fun j hj => ?_, fun j hj => ?_, fun t ht => keyL t ht, fun t ht => keyR t ht,
    hfin'⟩
  · have := key1 (j + 167) (by omega)
    simp only [show 167 ≤ j + 167 ∧ j + 167 < 936 from ⟨by omega, by omega⟩] at this
    exact this
  · have := key2 (j + 167) (by omega)
    simp only [show 167 ≤ j + 167 ∧ j + 167 < 936 from ⟨by omega, by omega⟩] at this
    exact this

end ErdosSwarm.Erdos530Gap103
