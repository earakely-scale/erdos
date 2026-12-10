import ErdosSwarm.Erdos530Gap94.GridCheck
import ErdosSwarm.Erdos530Gap94.Data
import Mathlib.Data.Nat.Bitwise

/-!
# Soundness of the packed 0.94 grid checker (brief G1b, Erdős #530)

`GridCheck.check` evaluates a block of centres `[lo, hi]` of the 0.94 integer grid on numbers
whose base-`2^96` digits ("lanes") hold one node or one shift each. This file decodes that
evaluation: if the checker passes, the charge vector it computes satisfies `IntegerRow` at scale
`D = unit = 65536` for every centre of the block, and `Shoulder` at every requested cut.

* Lane algebra: the lanes of `&&&`, `|||`, `^^^`, `place`, `dropLanes`, `low`, `ones`, and of
  sums and products without carries (`Erdos530Gap428.Packed`).
* The charges: whatever the decoder proposes, its lanes are below `2^23` and vanish past node
  `n`, so the guarded comparisons read lane by lane.
* The nodal potential and energy decoder, and the joint shift-price decoder.
-/

namespace ErdosSwarm.Erdos530Gap94.GridSound

open Finset ErdosSwarm.Erdos530Gap428.Packed ErdosSwarm.Erdos530Gap94.GridCheck

/-! ## Lane algebra -/

/-- Lane `j` of `x`: its base-`2^96` digit. -/
abbrev lane (x j : ℕ) : ℕ := digit 96 x j

theorem testBit_lane (x j t : ℕ) :
    (lane x j).testBit t = (decide (t < 96) && x.testBit (96 * j + t)) := by
  by_cases ht : t < 96
  · simp [lane, testBit_digit _ _ ht, ht]
  · simp only [ht, decide_false, Bool.false_and]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (digit_lt 96 x j)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem lane_and (x y j : ℕ) : lane (x &&& y) j = lane x j &&& lane y j := by
  apply Nat.eq_of_testBit_eq; intro t
  simp only [testBit_lane, Nat.testBit_and]
  cases decide (t < 96) <;> simp

theorem lane_or (x y j : ℕ) : lane (x ||| y) j = lane x j ||| lane y j := by
  apply Nat.eq_of_testBit_eq; intro t
  simp only [testBit_lane, Nat.testBit_or]
  cases decide (t < 96) <;> simp

theorem lane_xor (x y j : ℕ) : lane (x ^^^ y) j = lane x j ^^^ lane y j := by
  apply Nat.eq_of_testBit_eq; intro t
  simp only [testBit_lane, Nat.testBit_xor]
  cases decide (t < 96) <;> simp

theorem lane_place (x i j : ℕ) : lane (place x i) j = if i ≤ j then lane x (j - i) else 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  simp only [place, testBit_lane, Nat.testBit_shiftLeft]
  split_ifs with h
  · rw [testBit_lane]
    by_cases ht : t < 96
    · have e : 96 * j + t - 96 * i = 96 * (j - i) + t := by
        rw [Nat.mul_sub]; have := Nat.mul_le_mul_left 96 h; omega
      have h2 : 96 * i ≤ 96 * j + t := by have := Nat.mul_le_mul_left 96 h; omega
      simp [ht, e, h2]
    · simp [ht]
  · by_cases ht : t < 96
    · have h2 : ¬ 96 * i ≤ 96 * j + t := by omega
      simp [ht, h2]
    · simp [ht]

theorem lane_drop (x i j : ℕ) : lane (dropLanes x i) j = lane x (j + i) := by
  apply Nat.eq_of_testBit_eq; intro t
  simp only [dropLanes, testBit_lane, Nat.testBit_shiftRight]
  have e : 96 * i + (96 * j + t) = 96 * (j + i) + t := by ring
  rw [e]

theorem low_eq (size : ℕ) : low size = 2 ^ (96 * size) - 1 := by
  simp [low, Nat.one_shiftLeft]

theorem lane_low (size j : ℕ) : lane (low size) j = if j < size then 2 ^ 96 - 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [low_eq, testBit_lane, Nat.testBit_two_pow_sub_one]
  split_ifs with h
  · rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < 96
    · simp [ht]; omega
    · simp [ht]
  · simp; omega

theorem ones_eq (size : ℕ) : ones size = ev 96 (fun _ => 1) size := by
  rw [ones, low_eq, radix, ← ev_one_mul]
  exact Nat.mul_div_cancel _ (by norm_num)

theorem ones_lt (size : ℕ) : ones size < 2 ^ (96 * size) := by
  rw [ones_eq]; exact ev_lt fun _ _ => by norm_num

theorem lane_ones (size j : ℕ) : lane (ones size) j = if j < size then 1 else 0 := by
  split_ifs with h
  · rw [ones_eq]; exact digit_ev (fun _ _ => by norm_num) h
  · exact digit_eq_zero (ones_lt size) (by omega)

/-! ## Packed numbers with `N` lanes -/

theorem lane_eq_zero {N x j : ℕ} (hx : x < 2 ^ (96 * N)) (hj : N ≤ j) : lane x j = 0 :=
  digit_eq_zero hx hj

theorem lt_of_lanes {N x : ℕ} (h : ∀ j, N ≤ j → lane x j = 0) : x < 2 ^ (96 * N) := by
  refine Nat.lt_pow_two_of_testBit _ fun m hm => ?_
  have hj : N ≤ m / 96 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith
  have hb := testBit_lane x (m / 96) (m % 96)
  rw [h _ hj, Nat.zero_testBit] at hb
  have e : 96 * (m / 96) + m % 96 = m := Nat.div_add_mod m 96
  rw [e] at hb
  simpa [Nat.mod_lt m (by norm_num : 96 > 0)] using hb.symm

theorem ev_lane {N x : ℕ} (hx : x < 2 ^ (96 * N)) : ev 96 (lane x) N = x := ev_digit hx

/-- Lanes of a sum without carries. -/
theorem lane_add {N x y : ℕ} (hx : x < 2 ^ (96 * N)) (hy : y < 2 ^ (96 * N))
    (h : ∀ j < N, lane x j + lane y j < 2 ^ 96) :
    x + y < 2 ^ (96 * N) ∧ ∀ j, lane (x + y) j = lane x j + lane y j := by
  have e : x + y = ev 96 (fun k => lane x k + lane y k) N := by
    rw [ev_add, ev_lane hx, ev_lane hy]
  have hlt : x + y < 2 ^ (96 * N) := e ▸ ev_lt h
  refine ⟨hlt, fun j => ?_⟩
  rcases Nat.lt_or_ge j N with hj | hj
  · rw [e]; exact digit_ev h hj
  · rw [lane_eq_zero hlt hj, lane_eq_zero hx hj, lane_eq_zero hy hj]

/-- Lanes of a multiple without carries. -/
theorem lane_mul_const {N x : ℕ} (a : ℕ) (hx : x < 2 ^ (96 * N))
    (h : ∀ j < N, a * lane x j < 2 ^ 96) :
    a * x < 2 ^ (96 * N) ∧ ∀ j, lane (a * x) j = a * lane x j := by
  have e : a * x = ev 96 (fun k => a * lane x k) N := by
    rw [ev_const_mul, ev_lane hx]
  have hlt : a * x < 2 ^ (96 * N) := e ▸ ev_lt h
  refine ⟨hlt, fun j => ?_⟩
  rcases Nat.lt_or_ge j N with hj | hj
  · rw [e]; exact digit_ev h hj
  · rw [lane_eq_zero hlt hj, lane_eq_zero hx hj, mul_zero]

/-- Lanes of a product without carries: the convolution of the lanes. -/
theorem lane_mul {N M x y : ℕ} (hx : x < 2 ^ (96 * N)) (hy : y < 2 ^ (96 * M))
    (h : ∀ t < N + M, conv (lane x) (lane y) t < 2 ^ 96) :
    x * y < 2 ^ (96 * (N + M)) ∧ ∀ t, lane (x * y) t = conv (lane x) (lane y) t := by
  have e : x * y = ev 96 (conv (lane x) (lane y)) (N + M) := by
    rw [← ev_mul_ev 96 (fun k hk => lane_eq_zero hx hk) (fun k hk => lane_eq_zero hy hk) le_rfl,
      ev_lane hx, ev_lane hy]
  have hlt : x * y < 2 ^ (96 * (N + M)) := e ▸ ev_lt h
  refine ⟨hlt, fun t => ?_⟩
  rcases Nat.lt_or_ge t (N + M) with ht | ht
  · rw [e]; exact digit_ev h ht
  · rw [lane_eq_zero hlt ht]
    exact (conv_eq_zero (fun k hk => lane_eq_zero hx hk) (fun k hk => lane_eq_zero hy hk) ht).symm

theorem lane_lt (x j : ℕ) : lane x j < 2 ^ 96 := digit_lt 96 x j

/-! ## Guarded comparison -/

theorem guard_eq (N : ℕ) : ones N <<< 95 = ev 96 (fun _ => 2 ^ 95) N := by
  rw [Nat.shiftLeft_eq, ones_eq, mul_comm, ← ev_const_mul]
  simp

/-- `allGE` compares two packed vectors with lanes below `2^95`, lane by lane. -/
theorem le_of_allGE {N x y : ℕ} (hx : x < 2 ^ (96 * N)) (hy : y < 2 ^ (96 * N))
    (hxl : ∀ j < N, lane x j < 2 ^ 95) (hyl : ∀ j < N, lane y j < 2 ^ 95)
    (h : allGE (ones N) x y = true) {j : ℕ} (hj : j < N) : lane y j ≤ lane x j := by
  simp only [allGE, ErdosSwarm.Erdos530Gap78.forceN_eq, beq_iff_eq, guard_eq] at h
  refine le_of_guard (B := 96) (by norm_num) (f := lane y) (g := lane x) hyl hxl ?_ hj
  rw [ev_lane hx, ev_lane hy, add_comm]
  exact h

/-! ## The charges proposed by the decoder

Soundness does not depend on how the charges were found: only their lane bounds matter. -/

/-- A packed vector of `n + 1` lanes, each below `2^b`. -/
def Small (n b x : ℕ) : Prop := x < 2 ^ (96 * (n + 1)) ∧ ∀ j, lane x j < 2 ^ b

theorem Small.and {n b m : ℕ} (x : ℕ) (hm : Small n b m) : Small n b (x &&& m) :=
  ⟨lt_of_le_of_lt Nat.and_le_right hm.1, fun j => by
    rw [lane_and]; exact lt_of_le_of_lt Nat.and_le_right (hm.2 j)⟩

theorem small_ones_mul {n b : ℕ} (hb : b ≤ 96) : Small n b (ones (n + 1) * (2 ^ b - 1)) := by
  have h2 : 2 ^ b ≤ 2 ^ 96 := Nat.pow_le_pow_right (by norm_num) hb
  have hpos := Nat.two_pow_pos b
  obtain ⟨hlt, hl⟩ := lane_mul_const (2 ^ b - 1) (ones_lt (n + 1)) fun j _ => by
    rw [lane_ones]; split_ifs; all_goals omega
  rw [mul_comm]
  exact ⟨hlt, fun j => by rw [hl, lane_ones]; split_ifs <;> omega⟩

theorem small_mask_mul {n b : ℕ} (hb : b ≤ 96) (w : ℕ) :
    Small n b ((w &&& ones (n + 1)) * (2 ^ b - 1)) := by
  have h2 : 2 ^ b ≤ 2 ^ 96 := Nat.pow_le_pow_right (by norm_num) hb
  have hpos := Nat.two_pow_pos b
  have hw : w &&& ones (n + 1) < 2 ^ (96 * (n + 1)) :=
    lt_of_le_of_lt Nat.and_le_right (ones_lt _)
  have hwl : ∀ j, lane (w &&& ones (n + 1)) j ≤ 1 := fun j => by
    rw [lane_and]
    refine le_trans Nat.and_le_right ?_
    rw [lane_ones]; split_ifs <;> omega
  obtain ⟨hlt, hl⟩ := lane_mul_const (2 ^ b - 1) hw fun j _ => by
    have := hwl j
    calc (2 ^ b - 1) * lane (w &&& ones (n + 1)) j ≤ (2 ^ b - 1) * 1 := Nat.mul_le_mul_left _ this
      _ < 2 ^ 96 := by omega
  rw [mul_comm]
  refine ⟨hlt, fun j => ?_⟩
  rw [hl]
  have := Nat.mul_le_mul_left (2 ^ b - 1) (hwl j)
  omega

theorem positiveDiff_shape (one x y dm : ℕ) :
    ∃ t, positiveDiff one x y dm = t &&& (((t >>> 95) &&& one) * dm) := by
  simp only [positiveDiff, ErdosSwarm.Erdos530Gap78.forceN_eq]
  exact ⟨_, rfl⟩

theorem initial_shape (p : Profiles) (n mid mask one : ℕ) :
    ∃ x y, initial p n mid mask one = positiveDiff one x y (2 ^ 22 - 1) := by
  unfold initial
  split_ifs
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem refine_shape (kernel mask one localTerm start steps : ℕ) :
    refine kernel mask one localTerm start steps = start ∨
      ∃ z, refine kernel mask one localTerm start steps = z &&& (one * (2 ^ 22 - 1)) := by
  unfold refine
  rw [ErdosSwarm.Erdos530Gap78.forceN_eq, ErdosSwarm.Erdos530Gap78.forceN_eq]
  cases steps with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr ⟨_, rfl⟩

theorem repair_shape (sh : Shapes) (mask one localTerm c cut1 cut2 : ℕ) :
    ∃ z, repair sh mask one localTerm c cut1 cut2 =
      resetCut cut2 (resetCut cut1 c) + (z &&& (one * (2 ^ 22 - 1))) := by
  unfold repair
  rw [ErdosSwarm.Erdos530Gap78.forceN_eq, ErdosSwarm.Erdos530Gap78.forceN_eq]
  exact ⟨_, rfl⟩

theorem small_positiveDiff {n b : ℕ} (hb : b ≤ 96) (x y : ℕ) :
    Small n b (positiveDiff (ones (n + 1)) x y (2 ^ b - 1)) := by
  obtain ⟨t, ht⟩ := positiveDiff_shape (ones (n + 1)) x y (2 ^ b - 1)
  rw [ht]
  exact (small_mask_mul hb _).and _

theorem small_refine {n start : ℕ} (p : Profiles) (kernel mask mid localTerm steps : ℕ)
    (hs : start = initial p n mid mask (ones (n + 1))) :
    Small n 22 (refine kernel mask (ones (n + 1)) localTerm start steps) := by
  rcases refine_shape kernel mask (ones (n + 1)) localTerm start steps with h | ⟨z, h⟩
  · rw [h, hs]
    obtain ⟨x, y, e⟩ := initial_shape p n mid mask (ones (n + 1))
    rw [e]
    exact small_positiveDiff (by norm_num) _ _
  · rw [h]
    exact (small_ones_mul (by norm_num)).and _

theorem small_resetCut {n b cut c : ℕ} (hb : 17 ≤ b)
    (hcut : cut = 0 ∨ (372 ≤ cut ∧ cut + 372 ≤ n)) (hc : Small n b c) :
    Small n b (resetCut cut c) := by
  have h2 : 2 ^ 17 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  unfold resetCut
  split_ifs with h0
  · exact hc
  · have hcut' : 372 ≤ cut ∧ cut + 372 ≤ n := by
      rcases hcut with h | h
      · simp [h] at h0
      · exact h
    obtain ⟨hu, hul⟩ := lane_mul_const unit (ones_lt 745) fun j _ => by
      rw [lane_ones]; split_ifs; all_goals norm_num [unit]
    have hplace : place (unit * ones 745) (cut - 372) < 2 ^ (96 * (n + 1)) := by
      rw [place, Nat.shiftLeft_eq]
      calc unit * ones 745 * 2 ^ (96 * (cut - 372))
          < 2 ^ (96 * 745) * 2 ^ (96 * (cut - 372)) :=
            Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos _)
        _ = 2 ^ (96 * (745 + (cut - 372))) := by rw [← pow_add, mul_add]
        _ ≤ 2 ^ (96 * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨Nat.or_lt_two_pow (Nat.xor_lt_two_pow hc.1
      (lt_of_le_of_lt Nat.and_le_left hc.1)) hplace, fun j => ?_⟩
    rw [lane_or, lane_xor, lane_and]
    refine Nat.or_lt_two_pow (Nat.xor_lt_two_pow (hc.2 j)
      (lt_of_le_of_lt Nat.and_le_left (hc.2 j))) ?_
    rw [lane_place]
    split_ifs
    · rw [hul, lane_ones]
      split_ifs
      · have : unit * 1 = 2 ^ 16 := by norm_num [unit]
        rw [this]; exact lt_of_lt_of_le (by norm_num) h2
      · simp
    · exact Nat.two_pow_pos b

theorem small_repair {n c : ℕ} (sh : Shapes) (mask localTerm cut1 cut2 : ℕ)
    (h1 : cut1 = 0 ∨ (372 ≤ cut1 ∧ cut1 + 372 ≤ n))
    (h2 : cut2 = 0 ∨ (372 ≤ cut2 ∧ cut2 + 372 ≤ n)) (hc : Small n 22 c) :
    Small n 23 (repair sh mask (ones (n + 1)) localTerm c cut1 cut2) := by
  obtain ⟨z, e⟩ := repair_shape sh mask (ones (n + 1)) localTerm c cut1 cut2
  rw [e]
  have hbase := small_resetCut (by norm_num) h2 (small_resetCut (by norm_num) h1 hc)
  have hq := (small_ones_mul (n := n) (b := 22) (by norm_num)).and z
  obtain ⟨hlt, hl⟩ := lane_add hbase.1 hq.1 fun j _ => by
    have := hbase.2 j; have := hq.2 j; omega
  refine ⟨hlt, fun j => ?_⟩
  rw [hl]; have := hbase.2 j; have := hq.2 j; omega

/-! ## The shape tables -/

/-- Kernel-friendly packing of `f 0, …, f (len - 1)` into 96-bit lanes. -/
def pack96 (f : ℕ → ℕ) (len : ℕ) : ℕ :=
  ErdosSwarm.Erdos530Gap78.sumR (fun k => f k <<< (96 * k)) len

theorem pack96_eq (f : ℕ → ℕ) (len : ℕ) : pack96 f len = ev 96 f len := by
  rw [pack96, ErdosSwarm.Erdos530Gap78.sumR_eq, ev]
  exact sum_congr rfl fun k _ => by rw [Nat.shiftLeft_eq]

theorem lane_pack {f : ℕ → ℕ} {len : ℕ} (hf : ∀ k < len, f k < 2 ^ 96) :
    pack96 f len < 2 ^ (96 * len) ∧ ∀ j, lane (pack96 f len) j = if j < len then f j else 0 := by
  rw [pack96_eq]
  refine ⟨ev_lt hf, fun j => ?_⟩
  split_ifs with h
  · exact digit_ev hf h
  · exact lane_eq_zero (ev_lt hf) (by omega)

/-- `kn` at the offset `t - 185`. -/
def kTab (t : ℕ) : ℕ := kn (Nat.dist t 185)
/-- `bn / 11` at the offset `t - 185`. -/
def bTab (t : ℕ) : ℕ := min 79 (186 - Nat.dist t 185)
/-- `pulse (t - 2)`. -/
def pTab (t : ℕ) : ℕ := min 82 (84 - t) ^ 2
/-- `pulse (81 - t)`. -/
def prTab (t : ℕ) : ℕ := pTab (83 - t)

/-- The seven tables of `GridCheck.Shapes`, as emitted by `benchmark.py`. -/
structure ShapesOK (sh : Shapes) : Prop where
  kernel : sh.kernel = pack96 kTab 371
  transferShape : sh.transferShape = pack96 bTab 371
  transferSq : sh.transferSq = pack96 (fun t => bTab t ^ 2) 371
  pulse : sh.pulse = pack96 pTab 84
  pulseRev : sh.pulseRev = pack96 prTab 84
  pulseSq : sh.pulseSq = pack96 (fun t => pTab t ^ 2) 84
  pulseRevSq : sh.pulseRevSq = pack96 (fun t => prTab t ^ 2) 84

theorem kn_eq_zero {r : ℕ} (hr : 186 ≤ r) : kn r = 0 := by
  simp only [kn]; rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le hr]; rfl

theorem kn_le (r : ℕ) : kn r ≤ 175026 := by
  simp only [kn]; rcases Nat.eq_zero_or_pos r with rfl | h
  · norm_num
  · rw [Nat.sub_eq_zero_of_le h]; omega

theorem kn_anti {r r' : ℕ} (h : r ≤ r') : kn r' ≤ kn r := by
  simp only [kn]
  have h1 : 1 - r' ≤ 1 - r := by omega
  have h2 : 186 - r' ≤ 186 - r := by omega
  have := Nat.mul_le_mul_left (5 * 186 ^ 2) h1
  have := Nat.mul_le_mul_left 11 h2
  omega

theorem kTab_eq_zero {t : ℕ} (ht : 371 ≤ t) : kTab t = 0 :=
  kn_eq_zero (by simp only [Nat.dist]; omega)

theorem kTab_sum : ∑ t ∈ range 371, kTab t = 553536 := by decide +kernel

theorem lane_kernel (t : ℕ) : lane (pack96 kTab 371) t = kTab t := by
  rw [(lane_pack (f := kTab) (len := 371) fun k _ =>
    lt_of_le_of_lt (kn_le _) (by norm_num)).2 t]
  split_ifs with h
  · rfl
  · exact (kTab_eq_zero (by omega)).symm

theorem sum_range_of_zero {f : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b) (h : ∀ k, a ≤ k → f k = 0) :
    ∑ k ∈ range b, f k = ∑ k ∈ range a, f k :=
  (sum_subset (range_subset_range.2 hab) fun k hk hk' => h k (by simp at hk'; omega)).symm

theorem kTab_sum_le (m : ℕ) : ∑ t ∈ range m, kTab t ≤ 553536 := by
  calc ∑ t ∈ range m, kTab t ≤ ∑ t ∈ range (m + 371), kTab t :=
        sum_le_sum_of_subset (range_subset_range.2 (by omega))
    _ = ∑ t ∈ range 371, kTab t := sum_range_of_zero (by omega) fun k hk => kTab_eq_zero hk
    _ = 553536 := kTab_sum

/-- The convolution read from the other end. -/
theorem conv_eq_sum_rev (f g : ℕ → ℕ) (t : ℕ) :
    conv f g t = ∑ k ∈ range (t + 1), f (t - k) * g k := by
  rw [conv_eq_sum_range, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [show t + 1 - 1 - k = t - k by omega, show t - (t - k) = k by omega]

theorem dist_shift {j k : ℕ} (hk : k ≤ j + 185) : Nat.dist (j + 185 - k) 185 = Nat.dist j k := by
  simp only [Nat.dist]; omega

/-- The nodal potential decoder: lane `j` of `potential` is `(Kc)_j`. -/
theorem lane_potential {n c kernel : ℕ} (hk : kernel = pack96 kTab 371)
    (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ j, lane c j ≤ 2 ^ 18) (hn : n ≤ 3720) :
    potential kernel (low (n + 1)) c < 2 ^ (96 * (n + 1)) ∧
      ∀ j, j ≤ n → lane (potential kernel (low (n + 1)) c) j =
        ∑ k ∈ range (n + 1), kn (Nat.dist j k) * lane c k ∧
        ∑ k ∈ range (n + 1), kn (Nat.dist j k) * lane c k ≤ 553536 * 2 ^ 18 := by
  subst hk
  have hK : pack96 kTab 371 < 2 ^ (96 * 371) :=
    (lane_pack (f := kTab) (len := 371) fun k _ => lt_of_le_of_lt (kn_le _) (by norm_num)).1
  obtain ⟨_, hprod⟩ := lane_mul hK hc fun t ht => by
    refine lt_of_le_of_lt (conv_le (F := 175026) (G := 2 ^ 18)
      (fun k => by rw [lane_kernel]; exact kn_le _) hcl t) ?_
    have : t + 1 ≤ 4092 := by omega
    calc (t + 1) * (175026 * 2 ^ 18) ≤ 4092 * (175026 * 2 ^ 18) := Nat.mul_le_mul_right _ this
      _ < 2 ^ 96 := by norm_num
  have hconv : ∀ j, conv (lane (pack96 kTab 371)) (lane c) (j + 185) =
      ∑ k ∈ range (n + 1), kn (Nat.dist j k) * lane c k := fun j => by
    rw [conv_eq_sum_rev]
    calc ∑ k ∈ range (j + 185 + 1), lane (pack96 kTab 371) (j + 185 - k) * lane c k
        = ∑ k ∈ range (j + 186), kn (Nat.dist j k) * lane c k :=
          sum_congr rfl fun k hk => by
            rw [lane_kernel, kTab, dist_shift (by simp at hk; omega)]
      _ = ∑ k ∈ range (j + 186 + (n + 1)), kn (Nat.dist j k) * lane c k :=
          (sum_range_of_zero (by omega) fun k hk => by
            rw [kn_eq_zero (by simp only [Nat.dist]; omega), zero_mul]).symm
      _ = ∑ k ∈ range (n + 1), kn (Nat.dist j k) * lane c k :=
          sum_range_of_zero (by omega) fun k hk => by rw [lane_eq_zero hc hk, mul_zero]
  have hlane : ∀ j, lane (potential (pack96 kTab 371) (low (n + 1)) c) j =
      if j < n + 1 then ∑ k ∈ range (n + 1), kn (Nat.dist j k) * lane c k else 0 := fun j => by
    rw [potential, lane_and, lane_drop, hprod, hconv, lane_low]
    split_ifs
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
      rw [← hconv, ← hprod]; exact lane_lt _ _
    · simp
  refine ⟨lt_of_lanes fun j hj => by rw [hlane, if_neg (by omega)], fun j hj => ⟨?_, ?_⟩⟩
  · rw [hlane, if_pos (by omega)]
  · have hrefl : ∑ k ∈ range (j + 186), kn (Nat.dist j k) = ∑ k ∈ range (j + 186), kTab k := by
      rw [← sum_range_reflect (fun k => kTab k)]
      refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.mp hk
      rw [kTab, show j + 186 - 1 - k = j + 185 - k by omega, dist_shift (by omega)]
    calc ∑ k ∈ range (n + 1), kn (Nat.dist j k) * lane c k
        = ∑ k ∈ range (j + 186), kn (Nat.dist j k) * lane c k := by
          rw [← hconv, conv_eq_sum_rev]
          exact sum_congr rfl fun k hk => by
            rw [lane_kernel, kTab, dist_shift (by simp at hk; omega)]
      _ ≤ ∑ k ∈ range (j + 186), kn (Nat.dist j k) * 2 ^ 18 :=
          sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hcl k)
      _ = (∑ k ∈ range (j + 186), kTab k) * 2 ^ 18 := by
          rw [← sum_mul, hrefl]
      _ ≤ 553536 * 2 ^ 18 := Nat.mul_le_mul_right _ (kTab_sum_le _)

/-! ## Charges, the local term and the potential row -/

theorem charges_le {n c : ℕ} (hc : Small n 23 c)
    (h : allGE (ones (n + 1)) (4 * unit * ones (n + 1)) c = true) (j : ℕ) : lane c j ≤ 2 ^ 18 := by
  rcases Nat.lt_or_ge j (n + 1) with hj | hj
  · obtain ⟨hlt, hl⟩ := lane_mul_const (4 * unit) (ones_lt (n + 1)) fun k _ => by
      rw [lane_ones]; split_ifs <;> norm_num [unit]
    have := le_of_allGE hlt hc.1 (fun k _ => by rw [hl, lane_ones]; split_ifs <;> norm_num [unit])
      (fun k _ => lt_of_lt_of_le (hc.2 k) (by norm_num)) h hj
    rw [hl, lane_ones, if_pos hj] at this
    have e : 4 * unit * 1 = 2 ^ 18 := by norm_num [unit]
    rw [e] at this
    exact this
  · rw [lane_eq_zero hc.1 hj]; positivity

theorem low_sub {a b : ℕ} (h : b ≤ a) : low a - low b = place (low (a - b)) b := by
  rw [low_eq, low_eq, low_eq, place, Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← pow_add]
  have e : 96 * (a - b) + 96 * b = 96 * a := by rw [← mul_add, Nat.sub_add_cancel h]
  rw [e]
  have h1 : 1 ≤ 2 ^ (96 * b) := Nat.one_le_two_pow
  have h2 : 2 ^ (96 * b) ≤ 2 ^ (96 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem lane_low_sub {a b : ℕ} (h : b ≤ a) (j : ℕ) :
    lane (low a - low b) j = if b ≤ j ∧ j < a then 2 ^ 96 - 1 else 0 := by
  rw [low_sub h, lane_place]
  by_cases h1 : b ≤ j
  · rw [if_pos h1, lane_low]
    by_cases h2 : j < a
    · rw [if_pos (by omega), if_pos ⟨h1, h2⟩]
    · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h1, if_neg (by omega)]

theorem lane_centered (table i m j : ℕ) : lane (centered table i m) j =
    (if i ≤ j + 185 then lane table (j + 185 - i) else 0) &&& lane m j := by
  rw [centered, lane_and, lane_drop, lane_place]

theorem ite_and_full (p : Prop) [Decidable p] (x j : ℕ) :
    (if p then lane x j else 0) &&& (2 ^ 96 - 1) = if p then lane x j else 0 := by
  split_ifs
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt x j)]
  · simp

theorem bTab_eq_zero {t : ℕ} (ht : 371 ≤ t) : bTab t = 0 := by
  simp only [bTab, Nat.dist]; omega

theorem bTab_le (t : ℕ) : bTab t ≤ 79 := by simp only [bTab]; omega

theorem lane_transfer (t : ℕ) : lane (pack96 bTab 371) t = bTab t := by
  rw [(lane_pack (f := bTab) (len := 371) fun k _ =>
    lt_of_le_of_lt (bTab_le _) (by norm_num)).2 t]
  split_ifs with h
  · rfl
  · exact (bTab_eq_zero (by omega)).symm

/-- The far/local scalar `⌊160·unit·(81 - hi)² / 82²⌋`. -/
def scalarOf (hi : ℕ) : ℕ := 160 * unit * (81 - hi) ^ 2 / 82 ^ 2

theorem scalarOf_le (hi : ℕ) : scalarOf hi ≤ 160 * unit := by
  have h81 : (81 - hi) ^ 2 ≤ 82 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  refine Nat.div_le_of_le_mul ?_
  rw [mul_comm (82 ^ 2)]
  exact Nat.mul_le_mul_left _ h81

/-- Lane `t` of the far/local stencil at offset `t - 185`. -/
def stencilLane (hi t : ℕ) : ℕ := 160 * unit * kTab t + 11 * scalarOf hi * bTab t

theorem lane_stencil {sh : Shapes} (hsh : ShapesOK sh) (hi t : ℕ) :
    lane (160 * unit * sh.kernel + (11 * scalarOf hi) * sh.transferShape) t =
      stencilLane hi t := by
  rw [hsh.kernel, hsh.transferShape]
  have hK : pack96 kTab 371 < 2 ^ (96 * 371) :=
    (lane_pack (f := kTab) (len := 371) fun k _ => lt_of_le_of_lt (kn_le _) (by norm_num)).1
  have hB : pack96 bTab 371 < 2 ^ (96 * 371) :=
    (lane_pack (f := bTab) (len := 371) fun k _ => lt_of_le_of_lt (bTab_le _) (by norm_num)).1
  have hS := scalarOf_le hi
  obtain ⟨hK', hKl⟩ := lane_mul_const (160 * unit) hK fun k _ => by
    rw [lane_kernel]
    calc 160 * unit * kTab k ≤ 160 * unit * 175026 := Nat.mul_le_mul_left _ (kn_le _)
      _ < 2 ^ 96 := by norm_num [unit]
  have hBb (k : ℕ) : 11 * scalarOf hi * lane (pack96 bTab 371) k ≤ 11 * (160 * unit) * 79 := by
    rw [lane_transfer]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (bTab_le _)
  obtain ⟨hB', hBl⟩ := lane_mul_const (11 * scalarOf hi) hB fun k _ =>
    lt_of_le_of_lt (hBb k) (by norm_num [unit])
  obtain ⟨_, hl⟩ := lane_add hK' hB' fun k _ => by
    rw [hKl, hBl]
    have := hBb k
    rw [lane_kernel]
    have := Nat.mul_le_mul_left (160 * unit) (kn_le (Nat.dist k 185))
    rw [kTab]
    norm_num [unit] at *
    omega
  rw [hl, hKl, hBl, lane_kernel, lane_transfer, stencilLane]

theorem stencilLane_dist {hi k j : ℕ} (hk : k ≤ j + 185) :
    stencilLane hi (j + 185 - k) = 160 * unit * kn (Nat.dist j k) + scalarOf hi * bn (Nat.dist j k) := by
  rw [stencilLane, kTab, bTab, dist_shift hk, bn]
  ring

theorem lane_farLocal {sh : Shapes} (hsh : ShapesOK sh) {n lo hi mid : ℕ} (hmid : mid ≤ n)
    {j : ℕ} (hj : j ≤ n) :
    lane (farLocal sh lo hi mid (low (n + 1))) j =
      if j ≤ mid then (if hi ≤ j + 185 then stencilLane hi (j + 185 - hi) else 0)
      else (if lo ≤ j + 185 then stencilLane hi (j + 185 - lo) else 0) := by
  simp only [farLocal, ErdosSwarm.Erdos530Gap78.forceN_eq]
  rw [lane_or, lane_centered, lane_centered, lane_low, lane_low_sub (by omega)]
  have e := lane_stencil hsh hi
  simp only [scalarOf] at e
  by_cases h : j ≤ mid
  · have m1 : (if j < mid + 1 then 2 ^ 96 - 1 else 0) = 2 ^ 96 - 1 := if_pos (by omega)
    have m2 : (if mid + 1 ≤ j ∧ j < n + 1 then 2 ^ 96 - 1 else 0) = 0 := if_neg (by omega)
    rw [m1, m2, Nat.and_zero, Nat.or_zero, ite_and_full, if_pos h, e]
  · have m1 : (if j < mid + 1 then 2 ^ 96 - 1 else 0) = 0 := if_neg (by omega)
    have m2 : (if mid + 1 ≤ j ∧ j < n + 1 then 2 ^ 96 - 1 else 0) = 2 ^ 96 - 1 := if_pos (by omega)
    rw [m1, m2, Nat.and_zero, Nat.zero_or, ite_and_full, if_neg h, e]

theorem bn_anti {r r' : ℕ} (h : r ≤ r') : bn r' ≤ bn r := by simp only [bn]; omega

theorem stencil_bound {hi i r r' : ℕ} (hih : i ≤ hi) (hr : r' ≤ r) :
    82 ^ 2 * (160 * unit * kn r + scalarOf hi * bn r) ≤
      82 ^ 2 * (160 * unit * kn r') + 160 * unit * (81 - i) ^ 2 * bn r' := by
  have h1 := kn_anti hr
  have h2 := bn_anti hr
  have h3 : 82 ^ 2 * scalarOf hi ≤ 160 * unit * (81 - i) ^ 2 := by
    rw [mul_comm]
    refine (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_left (by omega) 2
  calc 82 ^ 2 * (160 * unit * kn r + scalarOf hi * bn r)
      = 82 ^ 2 * (160 * unit) * kn r + (82 ^ 2 * scalarOf hi) * bn r := by ring
    _ ≤ 82 ^ 2 * (160 * unit) * kn r' + (160 * unit * (81 - i) ^ 2) * bn r' :=
        add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul h3 h2)
    _ = _ := by ring

/-- The local term at node `j` is at most the true local term of every centre of the block. -/
theorem farLocal_le {sh : Shapes} (hsh : ShapesOK sh) {n lo hi i j : ℕ} (hhi : 2 * hi ≤ n)
    (hlo : lo ≤ i) (hih : i ≤ hi) (hj : j ≤ n) :
    82 ^ 2 * lane (farLocal sh lo hi ((lo + hi) / 2) (low (n + 1))) j ≤
      82 ^ 2 * (160 * unit * kn (Nat.dist j i)) + 160 * unit * (81 - i) ^ 2 * bn (Nat.dist j i) := by
  rw [lane_farLocal hsh (by omega) hj]
  split_ifs with h1 h2 h2
  · rw [stencilLane_dist h2]
    exact stencil_bound hih (by simp only [Nat.dist]; omega)
  · simp
  · rw [stencilLane_dist h2]
    exact stencil_bound hih (by simp only [Nat.dist]; omega)
  · simp

theorem stencilLane_le (hi t : ℕ) : stencilLane hi t ≤ 2 ^ 45 := by
  unfold stencilLane
  have := Nat.add_le_add (Nat.mul_le_mul_left (160 * unit) (kn_le (Nat.dist t 185)))
    (Nat.mul_le_mul (Nat.mul_le_mul_left 11 (scalarOf_le hi)) (bTab_le t))
  rw [kTab]
  refine this.trans ?_
  norm_num [unit]

theorem low_lt (N : ℕ) : low N < 2 ^ (96 * N) := by
  rw [low_eq]; exact Nat.sub_lt (Nat.two_pow_pos _) one_pos

theorem farLocal_lt (sh : Shapes) {n lo hi mid : ℕ} (hmid : mid ≤ n) :
    farLocal sh lo hi mid (low (n + 1)) < 2 ^ (96 * (n + 1)) := by
  simp only [farLocal, ErdosSwarm.Erdos530Gap78.forceN_eq]
  have hl : low (mid + 1) < 2 ^ (96 * (n + 1)) := lt_of_lt_of_le (low_lt _)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right hl)
    (lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt (Nat.sub_le _ _) (low_lt _)))

theorem lane_farLocal_le {sh : Shapes} (hsh : ShapesOK sh) {n lo hi mid : ℕ} (hmid : mid ≤ n)
    (j : ℕ) : lane (farLocal sh lo hi mid (low (n + 1))) j ≤ 2 ^ 45 := by
  rcases Nat.lt_or_ge n j with hj | hj
  · rw [lane_eq_zero (farLocal_lt sh hmid) hj]; positivity
  · rw [lane_farLocal hsh hmid hj]
    split_ifs
    all_goals first | exact stencilLane_le _ _ | positivity

theorem den_eq : den = kernelDen := rfl

/-- The first test of `IntegerRow`: the potential plus the local term reaches `den`. -/
theorem pot_row {sh : Shapes} (hsh : ShapesOK sh) {n lo hi i c : ℕ} (hn : n ≤ 3720)
    (hhi : 2 * hi ≤ n) (hlo : lo ≤ i) (hih : i ≤ hi)
    (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ j, lane c j ≤ 2 ^ 18)
    (h : allGE (ones (n + 1)) (potential sh.kernel (low (n + 1)) c +
      farLocal sh lo hi ((lo + hi) / 2) (low (n + 1))) (den * unit * ones (n + 1)) = true)
    (j : Nodes n) :
    2 * 82 ^ 2 * kernelDen * unit ≤
      2 * 82 ^ 2 * (∑ k : Nodes n, kn (Nat.dist j.val k.val) * lane c k.val) +
      320 * unit * (82 ^ 2 * kn (Nat.dist j.val i) + (81 - i) ^ 2 * bn (Nat.dist j.val i)) := by
  obtain ⟨hP, hPl⟩ := lane_potential hsh.kernel hc hcl hn
  have hmid : (lo + hi) / 2 ≤ n := by omega
  have hL := farLocal_lt sh (lo := lo) (hi := hi) hmid
  have hLl := lane_farLocal_le hsh (lo := lo) (hi := hi) hmid
  have hPb (k : ℕ) : lane (potential sh.kernel (low (n + 1)) c) k ≤ 553536 * 2 ^ 18 := by
    rcases Nat.lt_or_ge n k with hk | hk
    · rw [lane_eq_zero hP hk]; positivity
    · rw [(hPl k hk).1]; exact (hPl k hk).2
  obtain ⟨hPL, hPLl⟩ := lane_add hP hL fun k _ => by
    have := hPb k; have := hLl k; omega
  obtain ⟨hD, hDl⟩ := lane_mul_const (den * unit) (ones_lt (n + 1)) fun k _ => by
    rw [lane_ones]; split_ifs <;> norm_num [den, unit]
  have key := le_of_allGE hPL hD (fun k _ => by rw [hPLl]; have := hPb k; have := hLl k; omega)
    (fun k _ => by rw [hDl, lane_ones]; split_ifs <;> norm_num [den, unit]) h j.isLt
  rw [hDl, lane_ones, if_pos j.isLt, mul_one, hPLl, (hPl j.val (by omega)).1] at key
  have hloc := farLocal_le hsh (n := n) (lo := lo) (hi := hi) hhi hlo hih (j := j.val) (by omega)
  have hsum : (∑ k : Nodes n, kn (Nat.dist j.val k.val) * lane c k.val) =
      ∑ k ∈ range (n + 1), kn (Nat.dist j.val k) * lane c k :=
    Fin.sum_univ_eq_sum_range (fun k => kn (Nat.dist j.val k) * lane c k) (n + 1)
  rw [hsum, ← den_eq]
  set P := ∑ k ∈ range (n + 1), kn (Nat.dist j.val k) * lane c k
  set L := lane (farLocal sh lo hi ((lo + hi) / 2) (low (n + 1))) j.val
  calc 2 * 82 ^ 2 * den * unit = 2 * 82 ^ 2 * (den * unit) := by ring
    _ ≤ 2 * 82 ^ 2 * (P + L) := Nat.mul_le_mul_left _ key
    _ = 2 * 82 ^ 2 * P + 2 * (82 ^ 2 * L) := by ring
    _ ≤ 2 * 82 ^ 2 * P + 2 * (82 ^ 2 * (160 * unit * kn (Nat.dist j.val i)) +
          160 * unit * (81 - i) ^ 2 * bn (Nat.dist j.val i)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hloc) _
    _ = _ := by ring


/-! ## The energy decoder -/

theorem products_succ (one x y m k : ℕ) : products one x y m (k + 1) =
    products one x y m k + (y &&& ((x >>> k &&& one) * m)) <<< k := rfl

theorem products_eq (one x y m bits : ℕ) : products one x y m bits =
    ∑ i ∈ range bits, (y &&& ((x >>> i &&& one) * m)) * 2 ^ i := by
  induction bits with
  | zero => rfl
  | succ k ih => rw [products_succ, ih, sum_range_succ, Nat.shiftLeft_eq]

theorem lane_bit (x i j : ℕ) (hi : i < 96) : lane (x >>> i) j % 2 = lane x j / 2 ^ i % 2 := by
  simp only [lane, digit, Nat.shiftRight_eq_div_pow]
  have h96 : (2 : ℕ) ^ 96 = 2 ^ i * 2 ^ (96 - i) := by rw [← pow_add]; congr 1; omega
  have hd : 2 ∣ 2 ^ (96 - i) := dvd_pow_self 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by norm_num)), h96, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ hd, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]

theorem sum_bits (a bits : ℕ) : ∑ i ∈ range bits, a / 2 ^ i % 2 * 2 ^ i = a % 2 ^ bits := by
  induction bits with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [sum_range_succ, ih, Nat.mod_pow_succ]; ring

/-- `products` multiplies lane by lane when the lanes of `x` have at most `bits` bits and the
lanes of `y` fit in `2^b - 1`. -/
theorem products_ev {N x y b bits : ℕ} (hbits : bits ≤ 96) (hb : b ≤ 96)
    (hy : y < 2 ^ (96 * N))
    (hxl : ∀ j, lane x j < 2 ^ bits) (hyl : ∀ j, lane y j < 2 ^ b) :
    products (ones N) x y (2 ^ b - 1) bits = ev 96 (fun j => lane x j * lane y j) N := by
  have h2b : 2 ^ b ≤ 2 ^ 96 := Nat.pow_le_pow_right (by norm_num) hb
  have hterm (i : ℕ) (hi : i < bits) : (y &&& ((x >>> i &&& ones N) * (2 ^ b - 1))) =
      ev 96 (fun j => lane x j / 2 ^ i % 2 * lane y j) N := by
    have hbit (j : ℕ) : lane (x >>> i &&& ones N) j = if j < N then lane x j / 2 ^ i % 2 else 0 := by
      rw [lane_and, lane_ones]
      split_ifs
      · rw [Nat.and_one_is_mod, lane_bit x i j (by omega)]
      · simp
    have hm : x >>> i &&& ones N < 2 ^ (96 * N) := lt_of_le_of_lt Nat.and_le_right (ones_lt N)
    obtain ⟨hlt, hl⟩ := lane_mul_const (2 ^ b - 1) hm fun j _ => by
      rw [hbit]; split_ifs
      · have := Nat.mod_lt (lane x j / 2 ^ i) (show 2 > 0 by norm_num)
        calc (2 ^ b - 1) * (lane x j / 2 ^ i % 2) ≤ (2 ^ b - 1) * 1 :=
              Nat.mul_le_mul_left _ (by omega)
          _ < 2 ^ 96 := by omega
    have hlhs : y &&& (2 ^ b - 1) * (x >>> i &&& ones N) < 2 ^ (96 * N) :=
      lt_of_le_of_lt Nat.and_le_left hy
    rw [mul_comm, ← ev_lane hlhs]
    refine ev_congr fun j hj => ?_
    rw [lane_and, hl, hbit, if_pos hj]
    have := Nat.mod_two_eq_zero_or_one (lane x j / 2 ^ i)
    rcases this with h0 | h1
    · simp [h0]
    · rw [h1, mul_one, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hyl j)]
  rw [products_eq, sum_congr rfl fun i hi => by rw [hterm i (mem_range.mp hi)]]
  simp only [ev, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc ∑ i ∈ range bits, lane x j / 2 ^ i % 2 * lane y j * 2 ^ (96 * j) * 2 ^ i
      = (∑ i ∈ range bits, lane x j / 2 ^ i % 2 * 2 ^ i) * lane y j * 2 ^ (96 * j) := by
        rw [sum_mul, sum_mul]; exact sum_congr rfl fun i _ => by ring
    _ = lane x j * lane y j * 2 ^ (96 * j) := by
        rw [sum_bits, Nat.mod_eq_of_lt (hxl j)]

theorem ev_mod_radix (f : ℕ → ℕ) (N : ℕ) :
    ev 96 f N % (radix - 1) = (∑ k ∈ range N, f k) % (radix - 1) := by
  rw [ev, Finset.sum_nat_mod, Finset.sum_nat_mod (range N) (radix - 1) f]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.mul_mod, pow_mul, Nat.pow_mod]
  have h : 2 ^ 96 % (radix - 1) = 1 := by norm_num [radix]
  rw [h, one_pow, Nat.one_mod_eq_one.mpr (by norm_num [radix]), mul_one, Nat.mod_mod]

/-- The energy decoder: the folded digit sum of the lane products is `∑ c_j (Kc)_j`. -/
theorem energy_eq {n c pot : ℕ} (hn : n ≤ 3720) (hcl : ∀ j, lane c j ≤ 2 ^ 18)
    (hP : pot < 2 ^ (96 * (n + 1))) (hPl : ∀ j, lane pot j ≤ 553536 * 2 ^ 18) :
    products (ones (n + 1)) c pot (2 ^ 39 - 1) 19 % (radix - 1) =
      ∑ j ∈ range (n + 1), lane c j * lane pot j := by
  rw [products_ev (by norm_num) (by norm_num) hP
    (fun j => lt_of_le_of_lt (hcl j) (by norm_num))
    (fun j => lt_of_le_of_lt (hPl j) (by norm_num)), ev_mod_radix]
  refine Nat.mod_eq_of_lt ?_
  calc ∑ j ∈ range (n + 1), lane c j * lane pot j ≤ ∑ j ∈ range (n + 1), 2 ^ 18 * (553536 * 2 ^ 18) :=
        sum_le_sum fun j _ => Nat.mul_le_mul (hcl j) (hPl j)
    _ = (n + 1) * (2 ^ 18 * (553536 * 2 ^ 18)) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 3721 * (2 ^ 18 * (553536 * 2 ^ 18)) := Nat.mul_le_mul_right _ (by omega)
    _ < radix - 1 := by norm_num [radix]

/-! ## The near shape -/

theorem ones_sub {a b : ℕ} (h : b ≤ a) : ones a - ones b = place (ones (a - b)) b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ones_eq, ones_eq, ones_eq, ev_split, place, Nat.shiftLeft_eq, Nat.add_sub_cancel_left,
    Nat.add_sub_cancel_left, mul_comm]

theorem lane_place_ones (m b j : ℕ) :
    lane (place (ones m) b) j = if b ≤ j ∧ j < b + m then 1 else 0 := by
  rw [lane_place]
  by_cases h1 : b ≤ j
  · rw [if_pos h1, lane_ones]
    by_cases h2 : j - b < m
    · rw [if_pos h2, if_pos ⟨h1, by omega⟩]
    · rw [if_neg h2, if_neg (by omega)]
  · rw [if_neg h1, if_neg (by omega)]

theorem place_ones_lt (m b : ℕ) : place (ones m) b < 2 ^ (96 * (b + m)) := by
  rw [place, Nat.shiftLeft_eq, mul_add, pow_add, mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (ones_lt m) (Nat.two_pow_pos _)

theorem lane_band {top lo hi : ℕ} (htop : top < 2 ^ 96) (hlohi : lo ≤ hi) (j : ℕ) :
    lane (top * (ones (hi + 1) - ones lo)) j = if lo ≤ j ∧ j ≤ hi then top else 0 := by
  rw [ones_sub (show lo ≤ hi + 1 by omega)]
  obtain ⟨_, hl⟩ := lane_mul_const top (place_ones_lt (hi + 1 - lo) lo) fun k _ => by
    rw [lane_place_ones]; split_ifs <;> omega
  rw [hl, lane_place_ones]
  split_ifs <;> omega

theorem lane_nearShape {table top lo hi n : ℕ} {g : ℕ → ℕ} (hT : ∀ t, lane table t = g t)
    (hlohi : lo ≤ hi) (hhi : hi ≤ n) (htop : top < 2 ^ 96) {j : ℕ} (hj : j ≤ n) :
    lane (nearShape table top lo hi (low (n + 1))) j =
      if j < lo then (if lo ≤ j + 185 then g (j + 185 - lo) else 0)
      else if j ≤ hi then top else g (j + 185 - hi) := by
  unfold nearShape
  rw [lane_or, lane_or, lane_centered, lane_centered, lane_low, lane_low_sub (by omega),
    lane_band htop hlohi]
  by_cases h1 : j < lo
  · have a1 : (if j < lo then 2 ^ 96 - 1 else 0) = 2 ^ 96 - 1 := if_pos h1
    have a2 : (if hi + 1 ≤ j ∧ j < n + 1 then 2 ^ 96 - 1 else 0) = 0 := if_neg (by omega)
    have a3 : (if lo ≤ j ∧ j ≤ hi then top else 0) = 0 := if_neg (by omega)
    rw [a1, a2, a3, Nat.and_zero, Nat.or_zero, Nat.or_zero, ite_and_full, if_pos h1, hT]
  · by_cases h2 : j ≤ hi
    · have a1 : (if j < lo then 2 ^ 96 - 1 else 0) = 0 := if_neg h1
      have a2 : (if hi + 1 ≤ j ∧ j < n + 1 then 2 ^ 96 - 1 else 0) = 0 := if_neg (by omega)
      have a3 : (if lo ≤ j ∧ j ≤ hi then top else 0) = top := if_pos ⟨by omega, h2⟩
      rw [a1, a2, a3, Nat.and_zero, Nat.and_zero, Nat.zero_or, Nat.or_zero, if_neg h1, if_pos h2]
    · have a1 : (if j < lo then 2 ^ 96 - 1 else 0) = 0 := if_neg h1
      have a2 : (if hi + 1 ≤ j ∧ j < n + 1 then 2 ^ 96 - 1 else 0) = 2 ^ 96 - 1 :=
        if_pos (by omega)
      have a3 : (if lo ≤ j ∧ j ≤ hi then top else 0) = 0 := if_neg (by omega)
      rw [a1, a2, a3, Nat.and_zero, Nat.zero_or, Nat.zero_or, ite_and_full, if_neg h1, if_neg h2, hT]
      exact if_pos (by omega)

/-- The near-centre transfer table: the largest `bn / 11` over the block's centres. -/
def nearLane (lo hi j : ℕ) : ℕ :=
  if j < lo then min 79 (186 - Nat.dist j lo) else if j ≤ hi then 79 else min 79 (186 - Nat.dist j hi)

theorem nearLane_le (lo hi j : ℕ) : nearLane lo hi j ≤ 79 := by
  unfold nearLane; split_ifs <;> omega

theorem bn_le_nearLane {lo hi i j : ℕ} (hlo : lo ≤ i) (hih : i ≤ hi) :
    bn (Nat.dist j i) ≤ 11 * nearLane lo hi j := by
  unfold nearLane bn Nat.dist; split_ifs <;> omega

theorem bTab_shift {j k : ℕ} : (if k ≤ j + 185 then bTab (j + 185 - k) else 0) =
    min 79 (186 - Nat.dist j k) := by
  split_ifs with h
  · rw [bTab, dist_shift h]
  · simp only [Nat.dist]; omega

theorem lane_near {sh : Shapes} (hsh : ShapesOK sh) {n lo hi j : ℕ} (hlohi : lo ≤ hi) (hhi : hi ≤ n)
    (hj : j ≤ n) : lane (nearShape sh.transferShape 79 lo hi (low (n + 1))) j = nearLane lo hi j := by
  rw [hsh.transferShape, lane_nearShape lane_transfer hlohi hhi (by norm_num) hj, bTab_shift, nearLane]
  split_ifs with h1 h2
  · rfl
  · rfl
  · rw [bTab, dist_shift (by omega)]

theorem lane_transferSq (t : ℕ) : lane (pack96 (fun t => bTab t ^ 2) 371) t = bTab t ^ 2 := by
  rw [(lane_pack (f := fun t => bTab t ^ 2) (len := 371) fun k _ =>
    lt_of_le_of_lt (Nat.pow_le_pow_left (bTab_le _) 2) (by norm_num)).2 t]
  split_ifs with h
  · rfl
  · rw [bTab_eq_zero (by omega)]; rfl

theorem lane_nearSq {sh : Shapes} (hsh : ShapesOK sh) {n lo hi j : ℕ} (hlohi : lo ≤ hi)
    (hhi : hi ≤ n) (hj : j ≤ n) :
    lane (nearShape sh.transferSq (79 ^ 2) lo hi (low (n + 1))) j = nearLane lo hi j ^ 2 := by
  rw [hsh.transferSq, lane_nearShape lane_transferSq hlohi hhi (by norm_num) hj, nearLane]
  split_ifs with h1 h2 h2
  · rw [bTab, dist_shift h2]
  · simp only [Nat.dist]; rw [show 186 - (j - lo + (lo - j)) = 0 by omega]; rfl
  · rfl
  · rw [bTab, dist_shift (by omega)]

/-! ## The envelope tables -/

theorem pTab_le (t : ℕ) : pTab t ≤ 82 ^ 2 := by
  unfold pTab; exact Nat.pow_le_pow_left (by omega) 2

theorem pulse_left (t : ℕ) : pulse ((t : ℤ) - 2) = if t < 84 then pTab t else 0 := by
  unfold pulse pTab
  by_cases h : t < 84
  · rw [if_pos (by omega), if_pos h, show (82 - ((t : ℤ) - 2)).toNat = 84 - t by omega]
  · rw [if_neg (by omega), if_neg h]

theorem pulse_right {n : ℕ} (hn : 81 ≤ n) (t : ℕ) : pulse ((n : ℤ) - t) =
    if n - 81 ≤ t ∧ t - (n - 81) < 84 then prTab (t - (n - 81)) else 0 := by
  unfold pulse prTab pTab
  by_cases h : n - 81 ≤ t ∧ t - (n - 81) < 84
  · rw [if_pos (by omega), if_pos h, show (82 - ((n : ℤ) - t)).toNat = 84 - (83 - (t - (n - 81)))
      by omega]
  · rw [if_neg (by omega), if_neg h]

theorem lane_pulse {f : ℕ → ℕ} (hf : ∀ t, f t ≤ 82 ^ 2 * 82 ^ 2) (t : ℕ) :
    lane (pack96 f 84) t = if t < 84 then f t else 0 :=
  (lane_pack fun k _ => lt_of_le_of_lt (hf k) (by norm_num)).2 t

theorem pack84_lt {f : ℕ → ℕ} (hf : ∀ t, f t ≤ 82 ^ 2 * 82 ^ 2) : pack96 f 84 < 2 ^ (96 * 84) :=
  (lane_pack fun k _ => lt_of_le_of_lt (hf k) (by norm_num)).1

/-- Two pulse tables, the second placed at `n - 81`: their lanes add without carries. -/
theorem lane_pulses {f g : ℕ → ℕ} {n : ℕ} (hn : 320 ≤ n) (hf : ∀ t, f t ≤ 82 ^ 2 * 82 ^ 2)
    (hg : ∀ t, g t ≤ 82 ^ 2 * 82 ^ 2) :
    pack96 f 84 + place (pack96 g 84) (n - 81) < 2 ^ (96 * (n + 3)) ∧ ∀ t,
      lane (pack96 f 84 + place (pack96 g 84) (n - 81)) t =
        (if t < 84 then f t else 0) +
        (if n - 81 ≤ t ∧ t - (n - 81) < 84 then g (t - (n - 81)) else 0) := by
  have h1 : pack96 f 84 < 2 ^ (96 * (n + 3)) :=
    lt_of_lt_of_le (pack84_lt hf) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : place (pack96 g 84) (n - 81) < 2 ^ (96 * (n + 3)) := by
    rw [place, Nat.shiftLeft_eq, show 96 * (n + 3) = 96 * 84 + 96 * (n - 81) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (pack84_lt hg) (Nat.two_pow_pos _)
  have hl (t : ℕ) : lane (place (pack96 g 84) (n - 81)) t =
      if n - 81 ≤ t ∧ t - (n - 81) < 84 then g (t - (n - 81)) else 0 := by
    rw [lane_place, lane_pulse hg]
    split_ifs <;> first | rfl | omega
  obtain ⟨hlt, hadd⟩ := lane_add h1 h2 fun t _ => by
    rw [lane_pulse hf, hl]
    have := hf t; have := hg (t - (n - 81))
    split_ifs <;> omega
  exact ⟨hlt, fun t => by rw [hadd, lane_pulse hf, hl]⟩

theorem envelope_eq {n : ℕ} (hn : 320 ≤ n) (t : ℕ) : envelope n ((t : ℤ) - 2) =
    (if t < 84 then pTab t else 0) +
      (if n - 81 ≤ t ∧ t - (n - 81) < 84 then prTab (t - (n - 81)) else 0) := by
  rw [envelope, pulse_left, show (n : ℤ) - ((t : ℤ) - 2) - 2 = (n : ℤ) - t by ring,
    pulse_right (by omega)]

theorem envelope_sq {n : ℕ} (hn : 320 ≤ n) (t : ℕ) : envelope n ((t : ℤ) - 2) ^ 2 =
    (if t < 84 then pTab t ^ 2 else 0) +
      (if n - 81 ≤ t ∧ t - (n - 81) < 84 then prTab (t - (n - 81)) ^ 2 else 0) := by
  rw [envelope_eq hn]
  split_ifs <;> first | omega | ring

theorem lane_env {sh : Shapes} (hsh : ShapesOK sh) {n : ℕ} (hn : 320 ≤ n) :
    sh.pulse + place sh.pulseRev (n - 81) < 2 ^ (96 * (n + 3)) ∧
      ∀ t, lane (sh.pulse + place sh.pulseRev (n - 81)) t = envelope n ((t : ℤ) - 2) := by
  have hp (t : ℕ) : pTab t ≤ 82 ^ 2 * 82 ^ 2 := (pTab_le t).trans (by norm_num)
  have hq (t : ℕ) : prTab t ≤ 82 ^ 2 * 82 ^ 2 := (pTab_le _).trans (by norm_num)
  rw [hsh.pulse, hsh.pulseRev]
  obtain ⟨hlt, hl⟩ := lane_pulses hn hp hq
  exact ⟨hlt, fun t => by rw [hl, envelope_eq hn]⟩

theorem lane_envSq {sh : Shapes} (hsh : ShapesOK sh) {n : ℕ} (hn : 320 ≤ n) :
    sh.pulseSq + place sh.pulseRevSq (n - 81) < 2 ^ (96 * (n + 3)) ∧
      ∀ t, lane (sh.pulseSq + place sh.pulseRevSq (n - 81)) t = envelope n ((t : ℤ) - 2) ^ 2 := by
  have hp (t : ℕ) : pTab t ^ 2 ≤ 82 ^ 2 * 82 ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (pTab_le t) (pTab_le t)
  have hq (t : ℕ) : prTab t ^ 2 ≤ 82 ^ 2 * 82 ^ 2 := hp _
  rw [hsh.pulseSq, hsh.pulseRevSq]
  obtain ⟨hlt, hl⟩ := lane_pulses hn hp hq
  exact ⟨hlt, fun t => by rw [hl, envelope_sq hn]⟩

/-! ## The joint shift-price decoder -/

theorem envelope_le (n : ℕ) (u : ℤ) : envelope n u ≤ 2 * 82 ^ 2 := by
  have h (v : ℤ) : pulse v ≤ 82 ^ 2 := by
    unfold pulse
    split_ifs
    · exact Nat.pow_le_pow_left (min_le_left _ _) 2
    · positivity
  unfold envelope
  have := h u; have := h ((n : ℤ) - u - 2); omega

theorem envelope_symm (n : ℕ) (u : ℤ) : envelope n ((n : ℤ) - u - 2) = envelope n u := by
  unfold envelope; rw [show (n : ℤ) - ((n : ℤ) - u - 2) - 2 = u by ring, add_comm]

theorem envelope_zero {n : ℕ} (hn : 81 ≤ n) {u : ℤ} (hu : (n : ℤ) < u) : envelope n u = 0 := by
  unfold envelope pulse; rw [if_neg (by omega), if_neg (by omega)]

/-- The true price of one centre at one shift is at most lane `2n + 2 - s` of the checker's
price convolution. -/
theorem price_le_conv {n i lo hi s P Q : ℕ} (hn : 81 ≤ n) (hlo : lo ≤ i) (hih : i ≤ hi)
    (hs : s ≤ 2 * n + 2) (cl nl : ℕ → ℕ) (hnl : ∀ j ≤ n, nl j = nearLane lo hi j) :
    ∑ j : Nodes n, (P * (bn (Nat.dist j.val i) * envelope n ((j.val : ℤ) + s - n - 2)) * cl j.val +
        Q * (bn (Nat.dist j.val i) * envelope n ((j.val : ℤ) + s - n - 2)) ^ 2) ≤
      conv (fun j => P * (11 * (nl j * cl j))) (fun t => envelope n ((t : ℤ) - 2)) (2 * n + 2 - s) +
      conv (fun j => Q * (121 * nl j ^ 2)) (fun t => envelope n ((t : ℤ) - 2) ^ 2)
        (2 * n + 2 - s) := by
  set t := 2 * n + 2 - s with ht
  rw [conv_eq_sum_range, conv_eq_sum_range, ← sum_add_distrib]
  set h := fun k => P * (11 * (nl k * cl k)) * envelope n (((t - k : ℕ) : ℤ) - 2) +
    Q * (121 * nl k ^ 2) * envelope n (((t - k : ℕ) : ℤ) - 2) ^ 2 with hh
  rw [Fin.sum_univ_eq_sum_range (fun j => P * (bn (Nat.dist j i) *
    envelope n ((j : ℤ) + s - n - 2)) * cl j + Q * (bn (Nat.dist j i) *
    envelope n ((j : ℤ) + s - n - 2)) ^ 2) (n + 1)]
  calc _ ≤ ∑ j ∈ range (n + 1), (if j ≤ t then h j else 0) := by
        refine sum_le_sum fun j hj => ?_
        have hj := mem_range.mp hj
        split_ifs with hjt
        · have hE : envelope n ((j : ℤ) + s - n - 2) = envelope n (((t - j : ℕ) : ℤ) - 2) := by
            rw [← envelope_symm n ((j : ℤ) + s - n - 2)]
            congr 1
            push_cast [hjt]
            omega
          have hb : bn (Nat.dist j i) ≤ 11 * nl j := by
            rw [hnl j (by omega)]; exact bn_le_nearLane hlo hih
          rw [hE, hh]
          calc P * (bn (Nat.dist j i) * envelope n (((t - j : ℕ) : ℤ) - 2)) * cl j +
                Q * (bn (Nat.dist j i) * envelope n (((t - j : ℕ) : ℤ) - 2)) ^ 2
              ≤ P * (11 * nl j * envelope n (((t - j : ℕ) : ℤ) - 2)) * cl j +
                Q * (11 * nl j * envelope n (((t - j : ℕ) : ℤ) - 2)) ^ 2 := by gcongr
            _ = _ := by ring
        · rw [envelope_zero hn (by omega)]
          simp
    _ = ∑ j ∈ (range (n + 1)).filter (· ≤ t), h j := (sum_filter _ _).symm
    _ ≤ ∑ j ∈ range (t + 1), h j :=
        sum_le_sum_of_subset fun j hj => by
          simp only [mem_filter, mem_range] at hj ⊢; omega

theorem lane_nearShape_zero {table top lo hi n j : ℕ} (hlohi : lo ≤ hi) (hhi : hi ≤ n)
    (htop : top < 2 ^ 96) (hj : n < j) : lane (nearShape table top lo hi (low (n + 1))) j = 0 := by
  unfold nearShape
  rw [lane_or, lane_or, lane_centered, lane_centered, lane_low, lane_low_sub (by omega),
    lane_band htop hlohi]
  have a1 : (if j < lo then 2 ^ 96 - 1 else 0) = 0 := if_neg (by omega)
  have a2 : (if hi + 1 ≤ j ∧ j < n + 1 then 2 ^ 96 - 1 else 0) = 0 := if_neg (by omega)
  have a3 : (if lo ≤ j ∧ j ≤ hi then top else 0) = 0 := if_neg (by omega)
  rw [a1, a2, a3, Nat.and_zero, Nat.and_zero, Nat.zero_or, Nat.or_zero]

/-- A convolution against a table that vanishes past lane `n + 2` vanishes past lane `2n + 2`. -/
theorem conv_zero_far {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ k, n < k → f k = 0)
    (hg : ∀ t, n + 2 < t → g t = 0) {t : ℕ} (ht : 2 * n + 3 ≤ t) : conv f g t = 0 := by
  rw [conv_eq_sum_range]
  refine sum_eq_zero fun k _ => ?_
  rcases Nat.lt_or_ge n k with h | h
  · rw [hf k h, zero_mul]
  · rw [hg (t - k) (by omega), mul_zero]

theorem lane_ev' {N : ℕ} {g : ℕ → ℕ} (h : ∀ j < N, g j < 2 ^ 96) (hz : ∀ j, N ≤ j → g j = 0) :
    ev 96 g N < 2 ^ (96 * N) ∧ ∀ j, lane (ev 96 g N) j = g j := by
  refine ⟨ev_lt h, fun j => ?_⟩
  rcases Nat.lt_or_ge j N with hj | hj
  · exact digit_ev h hj
  · rw [lane_eq_zero (ev_lt h) hj, hz j hj]

theorem lane_near_all {sh : Shapes} (hsh : ShapesOK sh) {n lo hi : ℕ} (hlohi : lo ≤ hi)
    (hhi : hi ≤ n) (j : ℕ) : lane (nearShape sh.transferShape 79 lo hi (low (n + 1))) j =
      if j ≤ n then nearLane lo hi j else 0 := by
  split_ifs with hj
  · exact lane_near hsh hlohi hhi hj
  · exact lane_nearShape_zero hlohi hhi (by norm_num) (by omega)

theorem pDen_val : GridCheck.pDen = 3721976064 := rfl
theorem unit_val : unit = 65536 := rfl
theorem den_val : den = 553536 := rfl

theorem budget_arith {fixed full sDen eD price b : ℕ} (hfix : fixed < full) (hpos : 0 < sDen)
    (hb : b = ((full - fixed) * sDen - 1) / eD) (hp : price ≤ b) :
    fixed * sDen + eD * price ≤ full * sDen := by
  subst hb
  have h2 : eD * price ≤ (full - fixed) * sDen - 1 :=
    (Nat.mul_le_mul_left eD hp).trans (by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
  have h3 : fixed * sDen + (full - fixed) * sDen = full * sDen := by
    rw [← add_mul, Nat.add_sub_cancel' hfix.le]
  have h4 : 1 ≤ (full - fixed) * sDen := Nat.mul_pos (by omega) hpos
  omega

/-- The lanes of the checker's price vector: two convolutions against the envelope tables. -/
theorem lane_prices {sh : Shapes} (hsh : ShapesOK sh) {n lo hi c : ℕ} (hn : 320 ≤ n)
    (hn' : n ≤ 3720) (hlohi : lo ≤ hi) (hhi : hi ≤ n) (hc : c < 2 ^ (96 * (n + 1)))
    (hcl : ∀ j, lane c j ≤ 2 ^ 18) (prices : ℕ)
    (hp : prices = GridCheck.pDen * (11 * products (ones (n + 1))
        (nearShape sh.transferShape 79 lo hi (low (n + 1))) c (2 ^ 19 - 1) 7) *
        (sh.pulse + place sh.pulseRev (n - 81)) +
      256 * unit * (121 * nearShape sh.transferSq (79 ^ 2) lo hi (low (n + 1))) *
        (sh.pulseSq + place sh.pulseRevSq (n - 81))) :
    prices < 2 ^ (96 * (2 * n + 3)) ∧ ∀ t, lane prices t < 2 ^ 95 ∧
      lane prices t = conv (fun j => GridCheck.pDen * (11 *
          (lane (nearShape sh.transferShape 79 lo hi (low (n + 1))) j * lane c j)))
          (fun t => envelope n ((t : ℤ) - 2)) t +
        conv (fun j => 256 * unit * (121 *
          lane (nearShape sh.transferShape 79 lo hi (low (n + 1))) j ^ 2))
          (fun t => envelope n ((t : ℤ) - 2) ^ 2) t := by
  set near := nearShape sh.transferShape 79 lo hi (low (n + 1)) with hnear
  have hnl := lane_near_all hsh hlohi hhi
  have hnl79 (j : ℕ) : lane near j ≤ 79 := by
    rw [hnl]; split_ifs
    · exact nearLane_le _ _ _
    · omega
  have hnl0 (j : ℕ) (hj : n < j) : lane near j = 0 := by rw [hnl, if_neg (by omega)]
  have hcl0 (j : ℕ) (hj : n < j) : lane c j = 0 := lane_eq_zero hc hj
  have hsq (j : ℕ) : lane (nearShape sh.transferSq (79 ^ 2) lo hi (low (n + 1))) j =
      lane near j ^ 2 := by
    rw [hnl]; split_ifs with hj
    · exact lane_nearSq hsh hlohi hhi hj
    · exact lane_nearShape_zero hlohi hhi (by norm_num) (by omega)
  have hsq_lt : nearShape sh.transferSq (79 ^ 2) lo hi (low (n + 1)) < 2 ^ (96 * (n + 1)) :=
    lt_of_lanes fun j hj => by rw [hsq, hnl0 j (by omega)]; rfl
  rw [products_ev (by norm_num) (by norm_num) hc
    (fun j => lt_of_le_of_lt (hnl79 j) (by norm_num))
    (fun j => lt_of_le_of_lt (hcl j) (by norm_num))] at hp
  have hg := lane_ev' (N := n + 1) (g := fun j => lane near j * lane c j)
    (fun j _ => lt_of_le_of_lt (Nat.mul_le_mul (hnl79 j) (hcl j)) (by norm_num))
    (fun j hj => by show lane near j * lane c j = 0; rw [hcl0 j (by omega), mul_zero])
  have hgb (j : ℕ) : lane near j * lane c j ≤ 79 * 2 ^ 18 := Nat.mul_le_mul (hnl79 j) (hcl j)
  obtain ⟨h11, h11l⟩ := lane_mul_const 11 hg.1 fun j _ => by
    rw [hg.2]; show 11 * (lane near j * lane c j) < 2 ^ 96; have := hgb j; omega
  obtain ⟨hA, hAl⟩ := lane_mul_const GridCheck.pDen h11 fun j _ => by
    rw [h11l, hg.2]
    calc GridCheck.pDen * (11 * (lane near j * lane c j)) ≤ GridCheck.pDen * (11 * (79 * 2 ^ 18)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hgb j))
      _ < 2 ^ 96 := by rw [pDen_val]; norm_num
  have hAl' (j : ℕ) : lane (GridCheck.pDen * (11 * ev 96 (fun j => lane near j * lane c j) (n + 1))) j
      = GridCheck.pDen * (11 * (lane near j * lane c j)) := by rw [hAl, h11l, hg.2]
  have hAb (j : ℕ) : lane (GridCheck.pDen * (11 * ev 96 (fun j => lane near j * lane c j) (n + 1))) j
      ≤ GridCheck.pDen * (11 * (79 * 2 ^ 18)) := by
    rw [hAl']; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hgb j))
  obtain ⟨hS1, hS1l⟩ := lane_mul_const 121 hsq_lt fun j _ => by
    rw [hsq]; have := Nat.pow_le_pow_left (hnl79 j) 2; omega
  obtain ⟨hB, hBl⟩ := lane_mul_const (256 * unit) hS1 fun j _ => by
    rw [hS1l, hsq]
    calc 256 * unit * (121 * lane near j ^ 2) ≤ 256 * unit * (121 * 79 ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hnl79 j) 2))
      _ < 2 ^ 96 := by norm_num [unit]
  have hBl' (j : ℕ) : lane (256 * unit * (121 * nearShape sh.transferSq (79 ^ 2) lo hi (low (n + 1)))) j
      = 256 * unit * (121 * lane near j ^ 2) := by rw [hBl, hS1l, hsq]
  have hBb (j : ℕ) : lane (256 * unit * (121 * nearShape sh.transferSq (79 ^ 2) lo hi (low (n + 1)))) j
      ≤ 256 * unit * (121 * 79 ^ 2) := by
    rw [hBl']; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hnl79 j) 2))
  obtain ⟨hE, hEl⟩ := lane_env hsh hn
  obtain ⟨hE2, hE2l⟩ := lane_envSq hsh hn
  have hEb (t : ℕ) : lane (sh.pulse + place sh.pulseRev (n - 81)) t ≤ 2 * 82 ^ 2 := by
    rw [hEl]; exact envelope_le _ _
  have hE2b (t : ℕ) : lane (sh.pulseSq + place sh.pulseRevSq (n - 81)) t ≤ (2 * 82 ^ 2) ^ 2 := by
    rw [hE2l]; exact Nat.pow_le_pow_left (envelope_le _ _) 2
  have hC1 (t : ℕ) (ht : t < n + 1 + (n + 3)) :
      conv (lane (GridCheck.pDen * (11 * ev 96 (fun j => lane near j * lane c j) (n + 1))))
        (lane (sh.pulse + place sh.pulseRev (n - 81))) t < 2 ^ 94 := by
    refine lt_of_le_of_lt (conv_le hAb hEb t) ?_
    calc (t + 1) * (GridCheck.pDen * (11 * (79 * 2 ^ 18)) * (2 * 82 ^ 2))
        ≤ 7445 * (GridCheck.pDen * (11 * (79 * 2 ^ 18)) * (2 * 82 ^ 2)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 94 := by rw [pDen_val]; norm_num
  have hC2 (t : ℕ) (ht : t < n + 1 + (n + 3)) :
      conv (lane (256 * unit * (121 * nearShape sh.transferSq (79 ^ 2) lo hi (low (n + 1)))))
        (lane (sh.pulseSq + place sh.pulseRevSq (n - 81))) t < 2 ^ 94 := by
    refine lt_of_le_of_lt (conv_le hBb hE2b t) ?_
    calc (t + 1) * (256 * unit * (121 * 79 ^ 2) * (2 * 82 ^ 2) ^ 2)
        ≤ 7445 * (256 * unit * (121 * 79 ^ 2) * (2 * 82 ^ 2) ^ 2) :=
          Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 94 := by norm_num [unit]
  obtain ⟨hM1, hM1l⟩ := lane_mul hA hE fun t ht => lt_of_lt_of_le (hC1 t ht) (by norm_num)
  obtain ⟨hM2, hM2l⟩ := lane_mul hB hE2 fun t ht => lt_of_lt_of_le (hC2 t ht) (by norm_num)
  obtain ⟨hS, hSl⟩ := lane_add hM1 hM2 fun t ht => by
    rw [hM1l, hM2l]; have := hC1 t ht; have := hC2 t ht; omega
  have hfA : lane (GridCheck.pDen * (11 * ev 96 (fun j => lane near j * lane c j) (n + 1))) =
      fun j => GridCheck.pDen * (11 * (lane near j * lane c j)) := funext hAl'
  have hfB : lane (256 * unit * (121 * nearShape sh.transferSq (79 ^ 2) lo hi (low (n + 1)))) =
      fun j => 256 * unit * (121 * lane near j ^ 2) := funext hBl'
  have hfE : lane (sh.pulse + place sh.pulseRev (n - 81)) = fun t : ℕ => envelope n ((t : ℤ) - 2) :=
    funext hEl
  have hfE2 : lane (sh.pulseSq + place sh.pulseRevSq (n - 81)) =
      fun t : ℕ => envelope n ((t : ℤ) - 2) ^ 2 := funext hE2l
  have hlanes (t : ℕ) : lane prices t = conv (fun j => GridCheck.pDen * (11 *
          (lane near j * lane c j))) (fun t => envelope n ((t : ℤ) - 2)) t +
        conv (fun j => 256 * unit * (121 * lane near j ^ 2))
          (fun t => envelope n ((t : ℤ) - 2) ^ 2) t := by
    rw [hp, hSl, hM1l, hM2l, hfA, hfB, hfE, hfE2]
  have hz : 81 ≤ n := by omega
  refine ⟨lt_of_lanes fun t ht => ?_, fun t => ⟨?_, hlanes t⟩⟩
  · rw [hlanes, conv_zero_far (n := n) (fun k hk => by simp [hcl0 k hk])
      (fun t ht => envelope_zero hz (by omega)) ht,
      conv_zero_far (n := n) (fun k hk => by simp [hnl0 k hk])
        (fun t ht => by show envelope n ((t : ℤ) - 2) ^ 2 = 0; rw [envelope_zero hz (by omega)]; rfl) ht]
  · rcases Nat.lt_or_ge t (n + 1 + (n + 3)) with ht | ht
    · rw [hp, hSl, hM1l, hM2l]; have := hC1 t ht; have := hC2 t ht; omega
    · rw [hp, lane_eq_zero hS ht]; positivity

theorem budget_lt {n : ℕ} (hn : n ≤ 3720) (fixed : ℕ) :
    ((1000 * n * den * unit ^ 2 - fixed) * (unit * GridCheck.pDen ^ 2) - 1) /
      (1000 * (320 * den * unit ^ 2)) < 2 ^ 95 := by
  have h1 : 1000 * n * den * unit ^ 2 ≤ 1000 * 3720 * den * unit ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))
  calc _ ≤ (1000 * 3720 * den * unit ^ 2 * (unit * GridCheck.pDen ^ 2)) /
        (1000 * (320 * den * unit ^ 2)) := by
        apply Nat.div_le_div_right
        calc _ ≤ (1000 * n * den * unit ^ 2 - fixed) * (unit * GridCheck.pDen ^ 2) := Nat.sub_le _ _
          _ ≤ 1000 * n * den * unit ^ 2 * (unit * GridCheck.pDen ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ ≤ _ := Nat.mul_le_mul_right _ h1
    _ < 2 ^ 95 := by rw [pDen_val, unit_val, den_val]; norm_num

theorem priceOK_true {sh : Shapes} {n lo hi mask one c energy : ℕ}
    (h : priceOK sh n lo hi mask one c energy = true) :
    1000 * energy + 243 * (320 * den * unit ^ 2) < 1000 * n * den * unit ^ 2 ∧
    allGE (ones (2 * n + 3)) ((((1000 * n * den * unit ^ 2 - (1000 * energy + 243 * (320 * den * unit ^ 2))) *
        (unit * GridCheck.pDen ^ 2) - 1) / (1000 * (320 * den * unit ^ 2))) * ones (2 * n + 3))
      (GridCheck.pDen * (11 * products one (nearShape sh.transferShape 79 lo hi mask) c (2 ^ 19 - 1) 7) *
          (sh.pulse + place sh.pulseRev (n - 81)) +
        256 * unit * (121 * nearShape sh.transferSq (79 ^ 2) lo hi mask) *
          (sh.pulseSq + place sh.pulseRevSq (n - 81))) = true := by
  dsimp only [priceOK] at h
  rw [ErdosSwarm.Erdos530Gap78.forceN_eq, ErdosSwarm.Erdos530Gap78.forceN_eq, ErdosSwarm.Erdos530Gap78.forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem pDen_eq : GridCheck.pDen = Erdos530Gap94.pDen := rfl

/-- The joint shift-price decoder: the second test of `IntegerRow` at every shift. -/
theorem price_row {sh : Shapes} (hsh : ShapesOK sh) {n lo hi i c energy : ℕ} (hn : 320 ≤ n)
    (hn' : n ≤ 3720) (hlo : lo ≤ i) (hih : i ≤ hi) (hhi : 2 * hi ≤ n)
    (hc : c < 2 ^ (96 * (n + 1))) (hcl : ∀ j, lane c j ≤ 2 ^ 18)
    (h : priceOK sh n lo hi (low (n + 1)) (ones (n + 1)) c energy = true) (s : ℕ)
    (hs : s ≤ 2 * n + 2) :
    (1000 * energy + 243 * (320 * kernelDen * unit ^ 2)) * (unit * Erdos530Gap94.pDen ^ 2) +
      1000 * (320 * kernelDen * unit ^ 2) *
        ∑ j : Nodes n, (Erdos530Gap94.pDen * (bn (Nat.dist j.val i) *
            envelope n ((j.val : ℤ) + s - n - 2)) * lane c j.val +
          256 * unit * (bn (Nat.dist j.val i) * envelope n ((j.val : ℤ) + s - n - 2)) ^ 2) ≤
      1000 * n * kernelDen * unit ^ 2 * (unit * Erdos530Gap94.pDen ^ 2) := by
  obtain ⟨hfix, hge⟩ := priceOK_true h
  have hlohi : lo ≤ hi := hlo.trans hih
  have hhin : hi ≤ n := by omega
  obtain ⟨hP, hPl⟩ := lane_prices hsh hn hn' hlohi hhin hc hcl _ rfl
  have hbud := budget_lt hn' (1000 * energy + 243 * (320 * den * unit ^ 2))
  obtain ⟨hT, hTl⟩ := lane_mul_const (((1000 * n * den * unit ^ 2 -
      (1000 * energy + 243 * (320 * den * unit ^ 2))) * (unit * GridCheck.pDen ^ 2) - 1) /
      (1000 * (320 * den * unit ^ 2))) (ones_lt (2 * n + 3)) fun j _ => by
    rw [lane_ones]; split_ifs; omega
  have ht : 2 * n + 2 - s < 2 * n + 3 := by omega
  have key := le_of_allGE hT hP (fun j _ => by rw [hTl, lane_ones]; split_ifs; omega)
    (fun j _ => (hPl j).1) hge ht
  rw [hTl, lane_ones, if_pos ht, mul_one, (hPl _).2] at key
  have hpr := price_le_conv (by omega) hlo hih hs (lane c)
    (lane (nearShape sh.transferShape 79 lo hi (low (n + 1))))
    (fun j hj => lane_near hsh hlohi hhin hj) (P := GridCheck.pDen) (Q := 256 * unit)
  exact budget_arith hfix (by rw [unit_val, show Erdos530Gap94.pDen = 3721976064 from rfl]; norm_num)
    rfl (hpr.trans key)


/-! ## Shoulders -/

/-- A passing `goodCut` test pins the charges of the 373 nodes around `cut` at `unit`, away
from the (single) centre of the block. -/
theorem shoulder_of_goodCut {n lo hi i cut c : ℕ} (hlo : lo ≤ i) (hih : i ≤ hi) (hcut : cut ≠ 0)
    (h : goodCut n lo hi cut c = true) :
    Shoulder (n := n) i cut (fun j => (lane c j.val : ℝ) / unit) := by
  unfold goodCut at h
  rw [if_neg (by simpa using hcut), Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hlh, h372, hn, hside⟩, heq⟩ := h
  intro j hj
  have hd : j.val + 186 - cut < 373 ∧ cut ≤ j.val + 186 := by
    simp only [Nat.dist] at hj; omega
  have hl : lane (dropLanes c (cut - 186) &&& low 373) (j.val + 186 - cut) =
      lane (unit * ones 373) (j.val + 186 - cut) := by rw [heq]
  rw [lane_and, lane_drop, lane_low, if_pos hd.1,
    show j.val + 186 - cut + (cut - 186) = j.val by omega,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lane_lt _ _)] at hl
  obtain ⟨_, hm⟩ := lane_mul_const unit (ones_lt 373) fun k _ => by
    rw [lane_ones]; split_ifs; norm_num [unit]
  rw [hm, lane_ones, if_pos hd.1, mul_one] at hl
  refine ⟨?_, ?_⟩
  · show (lane c j.val : ℝ) / unit = 1
    rw [hl]; exact div_self (by norm_num [unit])
  · simp only [Nat.dist] at hj ⊢; omega

theorem gc_cut {n lo hi cut c : ℕ} (h : goodCut n lo hi cut c = true) :
    cut = 0 ∨ (372 ≤ cut ∧ cut + 372 ≤ n) := by
  rcases eq_or_ne cut 0 with h0 | h0
  · exact Or.inl h0
  · unfold goodCut at h
    rw [if_neg (by simpa using h0), Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr ⟨h.1.2.1, h.1.2.2.1⟩

/-- The size guard of a passing block (for instance `320 ≤ n`, needed by `row_of_integer`). -/
theorem bounds_of_check {sh : Shapes} {p : Profiles} {n lo hi steps cut1 cut2 : ℕ}
    (h : check sh p n lo hi steps cut1 cut2 = true) :
    320 ≤ n ∧ n ≤ 3720 ∧ lo ≤ hi ∧ 2 * hi ≤ n ∧ n - lo ≤ 1860 := by
  unfold check at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- **G1b.** A block passing the packed checker, with the seven shape tables of `ShapesOK`,
certifies `IntegerRow` at scale `unit` for every centre `lo ≤ i ≤ hi` with one charge vector,
and `Shoulder` about each nonzero cut. -/
theorem rows_of_check {sh : Shapes} (hsh : ShapesOK sh) {p : Profiles}
    {n lo hi steps cut1 cut2 : ℕ} (h : check sh p n lo hi steps cut1 cut2 = true) :
    ∃ c : Nodes n → ℕ, ∀ i, lo ≤ i → i ≤ hi → IntegerRow n i unit c ∧
      (cut1 ≠ 0 → Shoulder i cut1 (fun j => (c j : ℝ) / unit)) ∧
      (cut2 ≠ 0 → Shoulder i cut2 (fun j => (c j : ℝ) / unit)) := by
  unfold check at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h320, hn, hlohi, hhi, -⟩, h⟩ := h
  repeat rw [ErdosSwarm.Erdos530Gap78.forceN_eq] at h
  repeat rw [Bool.and_eq_true] at h
  set C := repair sh (low (n + 1)) (ones (n + 1)) (farLocal sh lo hi ((lo + hi) / 2) (low (n + 1)))
    (refine sh.kernel (low (n + 1)) (ones (n + 1)) (farLocal sh lo hi ((lo + hi) / 2) (low (n + 1)))
      (initial p n ((lo + hi) / 2) (low (n + 1)) (ones (n + 1))) steps) cut1 cut2 with hC
  obtain ⟨⟨⟨h4, hg1⟩, hg2⟩, hpot, hpr⟩ := h
  have hsmall : Small n 23 C := small_repair sh _ _ _ _ (gc_cut hg1) (gc_cut hg2)
    (small_refine p _ _ _ _ _ rfl)
  have hcl := charges_le hsmall h4
  have hc := hsmall.1
  obtain ⟨hP, hPl⟩ := lane_potential hsh.kernel hc hcl hn
  have hPb (k : ℕ) : lane (potential sh.kernel (low (n + 1)) C) k ≤ 553536 * 2 ^ 18 := by
    rcases Nat.lt_or_ge n k with hk | hk
    · rw [lane_eq_zero hP hk]; positivity
    · rw [(hPl k hk).1]; exact (hPl k hk).2
  have hE := energy_eq hn hcl hP hPb
  have hEn : ∑ j ∈ range (n + 1), lane C j * lane (potential sh.kernel (low (n + 1)) C) j =
      ∑ j : Nodes n, lane C j.val * ∑ k : Nodes n, kn (Nat.dist j.val k.val) * lane C k.val := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => lane C j * lane (potential sh.kernel (low (n + 1)) C) j)
      (n + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hPl j.val (Nat.lt_succ_iff.mp j.isLt)).1,
      Fin.sum_univ_eq_sum_range (fun k => kn (Nat.dist j.val k) * lane C k) (n + 1)]
  refine ⟨fun j => lane C j.val, fun i hlo hih => ⟨?_, fun h0 => shoulder_of_goodCut hlo hih h0 hg1,
    fun h0 => shoulder_of_goodCut hlo hih h0 hg2⟩⟩
  unfold IntegerRow
  refine ⟨fun j => pot_row hsh hn hhi hlo hih hc hcl hpot j, fun s hs => ?_⟩
  have key := price_row hsh h320 hn hlo hih hhi hc hcl hpr s hs
  rw [hE, hEn] at key
  exact key


/-! ## Records -/

theorem replay_succ (sh : Shapes) (p : Profiles) (k rest : ℕ) : replay sh p (k + 1) rest =
    ErdosSwarm.Erdos530Gap78.forceN (rest &&& (2 ^ 36 - 1)) fun code =>
      let n := code &&& 4095
      let lo := (code >>> 12) &&& 2047
      let hi := lo + ((code >>> 23) &&& 31)
      let steps := (code >>> 28) &&& 63
      let mode := code >>> 34
      let right := if mode == 0 then 0 else lo + (n - lo) / 2
      let left := if mode == 2 then lo / 2 else 0
      decide (mode ≤ 2) && check sh p n lo hi steps right left &&
        ErdosSwarm.Erdos530Gap78.forceN (rest >>> 36) (replay sh p k) := rfl

/-- A passing `replay` passes `check` on each of its 36-bit records, so `rows_of_check` applies
record by record (shard by shard). -/
theorem check_of_replay {sh : Shapes} {p : Profiles} {count codes : ℕ}
    (h : replay sh p count codes = true) {k : ℕ} (hk : k < count) :
    let code := (codes >>> (36 * k)) &&& (2 ^ 36 - 1)
    let n := code &&& 4095
    let lo := (code >>> 12) &&& 2047
    let mode := code >>> 34
    check sh p n lo (lo + ((code >>> 23) &&& 31)) ((code >>> 28) &&& 63)
      (if mode == 0 then 0 else lo + (n - lo) / 2) (if mode == 2 then lo / 2 else 0) = true := by
  induction count generalizing codes k with
  | zero => omega
  | succ m ih =>
    rw [replay_succ, ErdosSwarm.Erdos530Gap78.forceN_eq, ErdosSwarm.Erdos530Gap78.forceN_eq] at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rcases k with _ | k
    · rw [Nat.mul_zero, Nat.shiftRight_zero]
      exact h.1.2
    · have := ih h.2 (k := k) (by omega)
      rwa [← Nat.shiftRight_add, show 36 + 36 * k = 36 * (k + 1) by ring] at this


end ErdosSwarm.Erdos530Gap94.GridSound
