import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lemma S of the 24/25 two-tent certificate: stretching and reflection

Brief W5e of `ErdosSwarm/Erdos530Gap96/PLAN.md`, task "preserve the integer box slack and flat
cuts under stretching and reflection". Source: `experiments/erdos530/grid-certificate-96/NOTES.md`
§1 (integer form) and §3 (Lemma S).

For integer window heights `H : ℤ → ℤ` (windows `v = -71, …, n`), nodes `j = 0, …, n` and a
centre `i`, put (NOTES §1, `C = 2^12`)

* `boxS H j = ∑_{v=j-71}^{j} H v`,
* `boxKern t = (72 - |t|)₊ + 1728·[t = 0]`,
* `boxR H i j = 2304·C - 4·boxS H j - 25·C·boxKern (j - i)`,
* `boxLHS H n i = 600·(27648·∑_v H_v² + ∑_j (boxR H i j)₊²)`,
* `boxRHS n = (50n - 1212)·15925248·C²`.

`boxLHS_le_boxRHS_iff` writes `boxLHS H n i ≤ boxRHS n` out with local `let`s (`Iff.rfl`).

These are `verify.py`'s `kern` and `lhs_rhs`. A left cut at `p` (`leftCut`, `verify.py`'s
`left_cut`) means `H = 6C` on the windows `p-71, …, p-1` and `i ≥ p + 71`.

Main results:
* `boxLHS_stretchLeft`: inserting `s` windows of height `6C` (and `s` nodes) at a left cut
  `p ≥ 0` (with `i ≤ n`) raises `boxLHS` by exactly `s·600·1327104·C²`, and `boxRHS_add`:
  `boxRHS` rises by the same `s·50·15925248·C²`. So `boxSlack_stretchLeft`: the slack
  `boxRHS - boxLHS` is unchanged; `leftCut_stretchLeft`: the cut stays valid.
* `boxLHS_reflect`: the reflection `v ↦ n - 71 - v` (`reflectH`), `i ↦ n - i` preserves
  `boxLHS`; `rightCut_reflect_iff`, `leftCut_reflect_iff`: it exchanges left and right cuts.
* `stretchRight` (the mirror of `stretchLeft`), `boxSlack_stretchRight`, and the two-cut
  persistence lemmas `rightCut_stretchLeft`, `leftCut_stretchRight`.
* `boxSlack_stretch_both`, `boxLHS_le_boxRHS_stretch_both`, `boxLHS_le_boxRHS_stretchRight`:
  a base with both cuts (resp. a right cut) lengthens both arms (resp. the right arm)
  independently and arbitrarily, with the same slack.

Compared with NOTES §3: the constants are `600·(27648·36 + 576²) = 600·1327104 =
50·15925248` (`insert_increment`), the new node has `S = 432C` and `R = 576C`, and the
condition `i ≥ p + 71` is kept after each insertion (`i + 1 ≥ p + 71`).
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset

/-- The height unit `C = 2^12` of `grid-certificate-96` (`row.json`'s `"C"`). -/
def boxC : ℤ := 2 ^ 12

/-- `k_t = (72 - |t|)₊ + 1728·[t = 0]` (NOTES §1; `verify.py`'s `kern`). -/
def boxKern (t : ℤ) : ℤ := max 0 (72 - |t|) + if t = 0 then 1728 else 0

/-- The window sum `S_j = ∑_{v=j-71}^{j} H_v` at node `j`. -/
def boxS (H : ℤ → ℤ) (j : ℤ) : ℤ := ∑ v ∈ Icc (j - 71) j, H v

/-- `R_j = 2304·C - 4·S_j - 25·C·k_{j-i}` (so `r_j = R_j / (2304 C)`). -/
def boxR (H : ℤ → ℤ) (i j : ℤ) : ℤ := 2304 * boxC - 4 * boxS H j - 25 * boxC * boxKern (j - i)

/-- `LHS = 600·(27648·∑_{v=-71}^{n} H_v² + ∑_{j=0}^{n} (R_j)₊²)` (NOTES §1, `verify.lhs_rhs`). -/
def boxLHS (H : ℤ → ℤ) (n i : ℤ) : ℤ :=
  600 * (27648 * ∑ v ∈ Icc (-71) n, H v ^ 2 + ∑ j ∈ Icc 0 n, max 0 (boxR H i j) ^ 2)

/-- `RHS = (50n - 1212)·15925248·C²` (NOTES §1, `verify.lhs_rhs`). -/
def boxRHS (n : ℤ) : ℤ := (50 * n - 1212) * 15925248 * boxC ^ 2

/-- `boxLHS H n i ≤ boxRHS n`, written out with local definitions of `C`, `k_t` and `R_j`
(the form of the integer box cost used for the bridge to W5a's `hgrid`). Holds by `Iff.rfl`. -/
theorem boxLHS_le_boxRHS_iff (n : ℕ) (i : ℤ) (H : ℤ → ℤ) :
    boxLHS H n i ≤ boxRHS n ↔
      (let C : ℤ := 2 ^ 12
       let k (t : ℤ) := max 0 (72 - |t|) + if t = 0 then 1728 else 0
       let R (j : ℤ) := 2304 * C - 4 * (∑ v ∈ Icc (j - 71) j, H v) - 25 * C * k (j - i)
       600 * (27648 * (∑ v ∈ Icc (-71 : ℤ) n, H v ^ 2) +
         ∑ j ∈ Icc (0 : ℤ) n, (max 0 (R j)) ^ 2) ≤ (50 * (n : ℤ) - 1212) * 15925248 * C ^ 2) :=
  Iff.rfl

/-- A left cut at `p`: `H_v = 6C` for `v ∈ [p-71, p-1]` and `i ≥ p + 71` (`verify.left_cut`). -/
def leftCut (H : ℤ → ℤ) (i p : ℤ) : Prop :=
  (∀ v ∈ Icc (p - 71) (p - 1), H v = 6 * boxC) ∧ p + 71 ≤ i

/-- The mirror of `leftCut` for the case `(n, i)`: a left cut at `p` of the reflected heights
`reflectH H n` with centre `n - i`, written out (`verify.right_cut`): `H_u = 6C` for
`u ∈ [n-70-p, n-p]` and `n - i ≥ p + 71`. -/
def rightCut (H : ℤ → ℤ) (n i p : ℤ) : Prop :=
  (∀ u ∈ Icc (n - 70 - p) (n - p), H u = 6 * boxC) ∧ p + 71 ≤ n - i

/-- The reflection `v ↦ n - 71 - v` of the windows (nodes `j ↦ n - j`). -/
def reflectH (H : ℤ → ℤ) (n : ℤ) : ℤ → ℤ := fun v => H (n - 71 - v)

/-- Insert one window of height `6C` at `p`; windows `v ≥ p` move up by one. -/
def insertLeft (H : ℤ → ℤ) (p : ℤ) : ℤ → ℤ := fun v =>
  if v < p then H v else if v = p then 6 * boxC else H (v - 1)

/-- Insert `s` windows of height `6C` at `p`; windows `v ≥ p` move up by `s`. -/
def stretchLeft (H : ℤ → ℤ) (p : ℤ) (s : ℕ) : ℤ → ℤ := fun v =>
  if v < p then H v else if v < p + s then 6 * boxC else H (v - s)

/-- The mirror of `stretchLeft` for the case of length `n`: reflect, stretch at `p`, reflect
back with the new length `n + t`. The left arm and the centre do not move. -/
def stretchRight (H : ℤ → ℤ) (n p : ℤ) (t : ℕ) : ℤ → ℤ :=
  reflectH (stretchLeft (reflectH H n) p t) (n + t)

/-! ### Interval sums -/

private theorem sum_Icc_split {M : Type*} [AddCommMonoid M] (f : ℤ → M) {x y z : ℤ}
    (h1 : x ≤ z) (h2 : z ≤ y + 1) :
    ∑ v ∈ Icc x y, f v = ∑ v ∈ Icc x (z - 1), f v + ∑ v ∈ Icc z y, f v := by
  rw [← Finset.sum_union]
  · congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_Icc] at hv hv'
    omega

/-- Inserting one term at `p` into an interval sum. -/
theorem sum_Icc_insert {M : Type*} [AddCommMonoid M] (F G : ℤ → M) {a b p : ℤ}
    (hap : a ≤ p) (hpb : p ≤ b + 1)
    (hlt : ∀ v, a ≤ v → v < p → F v = G v)
    (hgt : ∀ v, p < v → v ≤ b + 1 → F v = G (v - 1)) :
    ∑ v ∈ Icc a (b + 1), F v = ∑ v ∈ Icc a b, G v + F p := by
  rw [sum_Icc_split F hap (by omega), sum_Icc_split G hap hpb,
    sum_Icc_split F (x := p) (z := p + 1) (by omega) (by omega)]
  have e1 : ∑ v ∈ Icc a (p - 1), F v = ∑ v ∈ Icc a (p - 1), G v :=
    Finset.sum_congr rfl fun v hv => by
      simp only [Finset.mem_Icc] at hv
      exact hlt v hv.1 (by omega)
  have e2 : ∑ v ∈ Icc (p + 1) (b + 1), F v = ∑ v ∈ Icc p b, G v := by
    apply Finset.sum_nbij' (fun v => v - 1) (fun v => v + 1)
    · intro v hv
      simp only [Finset.mem_Icc] at hv ⊢
      omega
    · intro v hv
      simp only [Finset.mem_Icc] at hv ⊢
      omega
    · intro v _
      simp
    · intro v _
      simp
    · intro v hv
      simp only [Finset.mem_Icc] at hv
      exact hgt v (by omega) hv.2
  rw [e1, e2, show p + 1 - 1 = p by ring, Finset.Icc_self, Finset.sum_singleton,
    add_comm (F p), add_assoc]

/-- Reflecting an interval sum. -/
theorem sum_Icc_reflect {M : Type*} [AddCommMonoid M] (f : ℤ → M) (a b c : ℤ) :
    ∑ v ∈ Icc a b, f (c - v) = ∑ u ∈ Icc (c - b) (c - a), f u := by
  apply Finset.sum_nbij' (fun v => c - v) (fun u => c - u)
  · intro v hv
    simp only [Finset.mem_Icc] at hv ⊢
    omega
  · intro v hv
    simp only [Finset.mem_Icc] at hv ⊢
    omega
  · intro v _
    simp
  · intro v _
    simp
  · intro v _
    rfl

/-! ### The kernel -/

theorem boxKern_neg (t : ℤ) : boxKern (-t) = boxKern t := by
  simp [boxKern, abs_neg]

theorem boxKern_eq_zero {t : ℤ} (ht : t ≤ -72) : boxKern t = 0 := by
  unfold boxKern
  rw [abs_of_neg (by omega), max_eq_left (by omega), if_neg (by omega)]
  rfl

/-! ### One insertion -/

/-- The increment of `boxLHS` per inserted window/node: `600·(27648·36 + 576²)·C²`. -/
theorem insert_increment : (600 * 1327104 : ℤ) = 600 * (27648 * 36 + 576 ^ 2) ∧
    (600 * 1327104 : ℤ) = 50 * 15925248 := by
  norm_num

theorem boxS_insertLeft_lt (H : ℤ → ℤ) {p j : ℤ} (hj : j < p) :
    boxS (insertLeft H p) j = boxS H j :=
  Finset.sum_congr rfl fun v hv => by
    simp only [Finset.mem_Icc] at hv
    simp only [insertLeft, if_pos (show v < p by omega)]

theorem boxS_insertLeft_self {H : ℤ → ℤ} {i p : ℤ} (hcut : leftCut H i p) :
    boxS (insertLeft H p) p = 432 * boxC := by
  have hc : ∀ v ∈ Icc (p - 71) p, insertLeft H p v = 6 * boxC := by
    intro v hv
    simp only [Finset.mem_Icc] at hv
    unfold insertLeft
    by_cases hvp : v < p
    · rw [if_pos hvp]
      exact hcut.1 v (by simp only [Finset.mem_Icc]; omega)
    · rw [if_neg hvp, if_pos (by omega)]
  unfold boxS
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Int.card_Icc,
    show (p + 1 - (p - 71)).toNat = 72 by omega, nsmul_eq_mul]
  push_cast
  ring

theorem boxS_insertLeft_gt {H : ℤ → ℤ} {i p j : ℤ} (hcut : leftCut H i p) (hj : p < j) :
    boxS (insertLeft H p) j = boxS H (j - 1) := by
  unfold boxS
  rw [show j - 1 - 71 = j - 72 by ring]
  apply Finset.sum_nbij' (fun v => v - 1) (fun v => v + 1)
  · intro v hv
    simp only [Finset.mem_Icc] at hv ⊢
    omega
  · intro v hv
    simp only [Finset.mem_Icc] at hv ⊢
    omega
  · intro v _
    simp
  · intro v _
    simp
  · intro v hv
    simp only [Finset.mem_Icc] at hv
    unfold insertLeft
    by_cases h1 : v < p
    · rw [if_pos h1, hcut.1 v (by simp only [Finset.mem_Icc]; omega),
        hcut.1 (v - 1) (by simp only [Finset.mem_Icc]; omega)]
    · by_cases h2 : v = p
      · rw [if_neg h1, if_pos h2, hcut.1 (v - 1) (by simp only [Finset.mem_Icc]; omega)]
      · rw [if_neg h1, if_neg h2]

/-- One insertion at a left cut raises `boxLHS` by exactly `600·1327104·C²`. -/
theorem boxLHS_insertLeft {H : ℤ → ℤ} {n i p : ℤ} (hcut : leftCut H i p) (hp : 0 ≤ p)
    (hpn : p ≤ n + 1) :
    boxLHS (insertLeft H p) (n + 1) (i + 1) = boxLHS H n i + 600 * 1327104 * boxC ^ 2 := by
  have hw : ∑ v ∈ Icc (-71) (n + 1), insertLeft H p v ^ 2 =
      ∑ v ∈ Icc (-71) n, H v ^ 2 + (6 * boxC) ^ 2 := by
    rw [sum_Icc_insert (fun v => insertLeft H p v ^ 2) (fun v => H v ^ 2) (by omega) hpn]
    · simp [insertLeft]
    · intro v _ hv
      simp only [insertLeft, if_pos hv]
    · intro v hv _
      simp only [insertLeft, if_neg (show ¬v < p by omega), if_neg (show v ≠ p by omega)]
  have hnode : ∑ j ∈ Icc 0 (n + 1), max 0 (boxR (insertLeft H p) (i + 1) j) ^ 2 =
      ∑ j ∈ Icc 0 n, max 0 (boxR H i j) ^ 2 + (576 * boxC) ^ 2 := by
    rw [sum_Icc_insert (fun j => max 0 (boxR (insertLeft H p) (i + 1) j) ^ 2)
      (fun j => max 0 (boxR H i j) ^ 2) hp hpn]
    · have hR : boxR (insertLeft H p) (i + 1) p = 576 * boxC := by
        unfold boxR
        rw [boxS_insertLeft_self hcut, boxKern_eq_zero (by have := hcut.2; omega)]
        ring
      rw [hR, max_eq_right (by unfold boxC; norm_num)]
    · intro j _ hj
      have hk : boxKern (j - (i + 1)) = boxKern (j - i) := by
        rw [boxKern_eq_zero (by have := hcut.2; omega),
          boxKern_eq_zero (by have := hcut.2; omega)]
      simp only [boxR, boxS_insertLeft_lt H hj, hk]
    · intro j hj _
      have hk : j - (i + 1) = j - 1 - i := by ring
      simp only [boxR, boxS_insertLeft_gt hcut hj, hk]
  unfold boxLHS
  rw [hw, hnode]
  ring

/-! ### Iterated insertion -/

theorem stretchLeft_zero (H : ℤ → ℤ) (p : ℤ) : stretchLeft H p 0 = H := by
  funext v
  unfold stretchLeft
  by_cases h : v < p
  · rw [if_pos h]
  · rw [if_neg h, if_neg (by push_cast; omega)]
    simp

theorem stretchLeft_succ (H : ℤ → ℤ) (p : ℤ) (s : ℕ) :
    stretchLeft H p (s + 1) = insertLeft (stretchLeft H p s) p := by
  funext v
  simp only [stretchLeft, insertLeft, Nat.cast_add, Nat.cast_one]
  split_ifs <;> first | rfl | omega | (congr 1; ring)

/-- The left cut at `p` survives stretching at `p` (the centre moves to `i + s`). -/
theorem leftCut_stretchLeft {H : ℤ → ℤ} {i p : ℤ} (hcut : leftCut H i p) (s : ℕ) :
    leftCut (stretchLeft H p s) (i + s) p := by
  refine ⟨fun v hv => ?_, by have := hcut.2; omega⟩
  have hv' := hv
  simp only [Finset.mem_Icc] at hv'
  simp only [stretchLeft, if_pos (show v < p by omega)]
  exact hcut.1 v hv

/-- **Lemma S** (left side): `s` insertions at a left cut raise `boxLHS` by `s·600·1327104·C²`. -/
theorem boxLHS_stretchLeft {H : ℤ → ℤ} {n i p : ℤ} (hcut : leftCut H i p) (hp : 0 ≤ p)
    (hin : i ≤ n) (s : ℕ) :
    boxLHS (stretchLeft H p s) (n + s) (i + s) =
      boxLHS H n i + s * (600 * 1327104 * boxC ^ 2) := by
  induction s with
  | zero => simp [stretchLeft_zero]
  | succ s ih =>
    have hc := leftCut_stretchLeft hcut s
    rw [stretchLeft_succ, show n + ((s + 1 : ℕ) : ℤ) = n + s + 1 by push_cast; ring,
      show i + ((s + 1 : ℕ) : ℤ) = i + s + 1 by push_cast; ring,
      boxLHS_insertLeft hc hp (by have := hcut.2; omega), ih]
    push_cast
    ring

theorem boxRHS_add (n : ℤ) (s : ℕ) :
    boxRHS (n + s) = boxRHS n + s * (600 * 1327104 * boxC ^ 2) := by
  unfold boxRHS
  ring

/-- **Lemma S** (left side): the slack `boxRHS - boxLHS` is unchanged by stretching. -/
theorem boxSlack_stretchLeft {H : ℤ → ℤ} {n i p : ℤ} (hcut : leftCut H i p) (hp : 0 ≤ p)
    (hin : i ≤ n) (s : ℕ) :
    boxRHS (n + s) - boxLHS (stretchLeft H p s) (n + s) (i + s) = boxRHS n - boxLHS H n i := by
  rw [boxLHS_stretchLeft hcut hp hin, boxRHS_add]
  ring

/-! ### Reflection -/

theorem reflectH_reflectH (H : ℤ → ℤ) (n : ℤ) : reflectH (reflectH H n) n = H := by
  funext v
  simp only [reflectH]
  congr 1
  ring

theorem boxS_reflectH (H : ℤ → ℤ) (n j : ℤ) : boxS (reflectH H n) j = boxS H (n - j) := by
  unfold boxS reflectH
  rw [sum_Icc_reflect H (j - 71) j (n - 71), show n - 71 - j = n - j - 71 by ring,
    show n - 71 - (j - 71) = n - j by ring]

theorem boxR_reflectH (H : ℤ → ℤ) (n i j : ℤ) :
    boxR (reflectH H n) (n - i) j = boxR H i (n - j) := by
  unfold boxR
  rw [boxS_reflectH, show j - (n - i) = -(n - j - i) by ring, boxKern_neg]

/-- The reflection `v ↦ n - 71 - v`, `j ↦ n - j`, `i ↦ n - i` preserves `boxLHS` (NOTES §2). -/
theorem boxLHS_reflect (H : ℤ → ℤ) (n i : ℤ) :
    boxLHS (reflectH H n) n (n - i) = boxLHS H n i := by
  unfold boxLHS
  have hw : ∑ v ∈ Icc (-71) n, reflectH H n v ^ 2 = ∑ v ∈ Icc (-71) n, H v ^ 2 := by
    unfold reflectH
    rw [sum_Icc_reflect (fun u => H u ^ 2) (-71) n (n - 71)]
    congr 1
    congr 1 <;> ring
  have hnode : ∑ j ∈ Icc 0 n, max 0 (boxR (reflectH H n) (n - i) j) ^ 2 =
      ∑ j ∈ Icc 0 n, max 0 (boxR H i j) ^ 2 := by
    simp only [boxR_reflectH]
    rw [sum_Icc_reflect (fun u => max 0 (boxR H i u) ^ 2) 0 n n]
    congr 1
    congr 1 <;> ring
  rw [hw, hnode]

/-- The same, with the centre of the reflected case as the free variable. -/
theorem boxLHS_reflect' (G : ℤ → ℤ) (m i : ℤ) :
    boxLHS (reflectH G m) m i = boxLHS G m (m - i) := by
  have := boxLHS_reflect G m (m - i)
  rwa [show m - (m - i) = i by ring] at this

/-- A right cut is a left cut of the reflected case (by definition, written out). -/
theorem rightCut_iff_leftCut_reflectH (H : ℤ → ℤ) (n i p : ℤ) :
    rightCut H n i p ↔ leftCut (reflectH H n) (n - i) p := by
  unfold rightCut leftCut reflectH
  constructor
  · rintro ⟨h, hi⟩
    refine ⟨fun v hv => h _ ?_, hi⟩
    simp only [Finset.mem_Icc] at hv ⊢
    omega
  · rintro ⟨h, hi⟩
    refine ⟨fun u hu => ?_, hi⟩
    have := h (n - 71 - u) (by simp only [Finset.mem_Icc] at hu ⊢; omega)
    rwa [show n - 71 - (n - 71 - u) = u by ring] at this

/-- Reflection maps a left cut at `p` to a right cut at `p` of the reflected case. -/
theorem rightCut_reflect_iff (H : ℤ → ℤ) (n i p : ℤ) :
    rightCut (reflectH H n) n (n - i) p ↔ leftCut H i p := by
  rw [rightCut_iff_leftCut_reflectH, reflectH_reflectH, show n - (n - i) = i by ring]

/-- Reflection maps a right cut at `p` to a left cut at `p` of the reflected case. -/
theorem leftCut_reflect_iff (H : ℤ → ℤ) (n i p : ℤ) :
    leftCut (reflectH H n) (n - i) p ↔ rightCut H n i p :=
  (rightCut_iff_leftCut_reflectH H n i p).symm

/-! ### The right side -/

/-- **Lemma S** (right side): `t` insertions at a right cut raise `boxLHS` by
`t·600·1327104·C²`; the centre stays at `i`. -/
theorem boxLHS_stretchRight {H : ℤ → ℤ} {n i p : ℤ} (hcut : rightCut H n i p) (hp : 0 ≤ p)
    (hi : 0 ≤ i) (t : ℕ) :
    boxLHS (stretchRight H n p t) (n + t) i = boxLHS H n i + t * (600 * 1327104 * boxC ^ 2) := by
  unfold stretchRight
  rw [boxLHS_reflect', show n + (t : ℤ) - i = n - i + t by ring,
    boxLHS_stretchLeft ((rightCut_iff_leftCut_reflectH H n i p).1 hcut) hp (by omega),
    boxLHS_reflect]

theorem boxSlack_stretchRight {H : ℤ → ℤ} {n i p : ℤ} (hcut : rightCut H n i p) (hp : 0 ≤ p)
    (hi : 0 ≤ i) (t : ℕ) :
    boxRHS (n + t) - boxLHS (stretchRight H n p t) (n + t) i = boxRHS n - boxLHS H n i := by
  rw [boxLHS_stretchRight hcut hp hi, boxRHS_add]
  ring

/-- The right cut at `q` survives stretching at `q` on the right. -/
theorem rightCut_stretchRight {H : ℤ → ℤ} {n i q : ℤ} (hcut : rightCut H n i q) (t : ℕ) :
    rightCut (stretchRight H n q t) (n + t) i q := by
  rw [rightCut_iff_leftCut_reflectH] at hcut ⊢
  unfold stretchRight
  rw [reflectH_reflectH, show n + (t : ℤ) - i = n - i + t by ring]
  exact leftCut_stretchLeft hcut t

/-! ### Two cuts -/

/-- Stretching at a left cut keeps a right cut (same index `q`, relative to the new length). -/
theorem rightCut_stretchLeft {H : ℤ → ℤ} {n i p q : ℤ} (hl : leftCut H i p)
    (hr : rightCut H n i q) (s : ℕ) :
    rightCut (stretchLeft H p s) (n + s) (i + s) q := by
  obtain ⟨hrH, hri⟩ := hr
  have hli := hl.2
  refine ⟨fun u hu => ?_, by omega⟩
  simp only [Finset.mem_Icc] at hu
  simp only [stretchLeft, if_neg (show ¬u < p by omega),
    if_neg (show ¬u < p + s by omega)]
  exact hrH (u - s) (by simp only [Finset.mem_Icc]; omega)

/-- Stretching at a right cut keeps a left cut (same index `p`, same centre). -/
theorem leftCut_stretchRight {H : ℤ → ℤ} {n i p q : ℤ} (hl : leftCut H i p)
    (hr : rightCut H n i q) (t : ℕ) :
    leftCut (stretchRight H n q t) i p := by
  have hl' : rightCut (reflectH H n) n (n - i) p := (rightCut_reflect_iff H n i p).2 hl
  have hr' : leftCut (reflectH H n) (n - i) q := (leftCut_reflect_iff H n i q).2 hr
  have h := rightCut_stretchLeft hr' hl' t
  rw [show n - i + (t : ℤ) = n + t - i by ring] at h
  have h2 := (leftCut_reflect_iff (stretchLeft (reflectH H n) q t) (n + t) (n + t - i) p).2 h
  rw [show n + (t : ℤ) - (n + t - i) = i by ring] at h2
  exact h2

/-- **Lemma S, two cuts**: a base `(n, i)` with a left cut at `p ≥ 0` and a right cut at
`q ≥ 0` lengthens the left arm by `s` and the right arm by `t`, with the same slack. -/
theorem boxSlack_stretch_both {H : ℤ → ℤ} {n i p q : ℤ} (hl : leftCut H i p)
    (hr : rightCut H n i q) (hp : 0 ≤ p) (hq : 0 ≤ q) (s t : ℕ) :
    boxRHS (n + s + t) - boxLHS (stretchRight (stretchLeft H p s) (n + s) q t) (n + s + t) (i + s)
      = boxRHS n - boxLHS H n i := by
  have hi := hl.2
  have hin := hr.2
  rw [boxSlack_stretchRight (rightCut_stretchLeft hl hr s) hq (by omega),
    boxSlack_stretchLeft hl hp (by omega)]

theorem boxLHS_le_boxRHS_stretch_both {H : ℤ → ℤ} {n i p q : ℤ} (hl : leftCut H i p)
    (hr : rightCut H n i q) (hp : 0 ≤ p) (hq : 0 ≤ q) (hbase : boxLHS H n i ≤ boxRHS n)
    (s t : ℕ) :
    boxLHS (stretchRight (stretchLeft H p s) (n + s) q t) (n + s + t) (i + s) ≤
      boxRHS (n + s + t) := by
  have := boxSlack_stretch_both hl hr hp hq s t
  linarith

/-- **Lemma S, one right cut**: a base `(n, i)` with `0 ≤ i` and a right cut at `q ≥ 0`
lengthens the right arm by any `t`. -/
theorem boxLHS_le_boxRHS_stretchRight {H : ℤ → ℤ} {n i q : ℤ} (hr : rightCut H n i q)
    (hq : 0 ≤ q) (hi : 0 ≤ i) (hbase : boxLHS H n i ≤ boxRHS n) (t : ℕ) :
    boxLHS (stretchRight H n q t) (n + t) i ≤ boxRHS (n + t) := by
  have := boxSlack_stretchRight hr hq hi t
  linarith

/-- **Lemma S, one left cut**: a base `(n, i)` with `i ≤ n` and a left cut at `p ≥ 0`
lengthens the left arm by any `s`. -/
theorem boxLHS_le_boxRHS_stretchLeft {H : ℤ → ℤ} {n i p : ℤ} (hl : leftCut H i p)
    (hp : 0 ≤ p) (hin : i ≤ n) (hbase : boxLHS H n i ≤ boxRHS n) (s : ℕ) :
    boxLHS (stretchLeft H p s) (n + s) (i + s) ≤ boxRHS (n + s) := by
  have := boxSlack_stretchLeft hl hp hin s
  linarith

end ErdosSwarm.Erdos530Gap96
