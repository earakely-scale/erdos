import ErdosSwarm.Erdos530Gap.Row
import ErdosSwarm.Erdos530Gap.WindowQuadrature

/-!
# Rational pieces for the five-window row

The affine envelope changes its minimizing index at the triangular thresholds
`j(j+1)`. All cuts, including the cuts for a translated or reflected ramp,
are produced from the five rational window parameters.
-/

namespace ErdosSwarm.Erdos530Gap.WindowQuadrature

open Pieces

private def params : List (ℚ × ℚ × ℚ) :=
  [(50, 48 / 10, 965 / 1000), (20, 106 / 10, 94 / 100), (925 / 100, 215 / 10, 915 / 1000),
    (54 / 10, 245 / 10, 905 / 1000), (225 / 100, 45, 89 / 100)]

private def beta : ℚ := 31 / 500

private theorem params_cast : Row.windows =
    params.map (fun (l, c, a) => ((l : ℝ), (c : ℝ), (a : ℝ))) := by
  norm_num [Row.windows, params]

private theorem width_pos (w) (h : w ∈ params) : 0 < w.1 := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

private def combine {α} (add : α → α → α) (p r : Pieces α) : Pieces α :=
  p.bind fun a => r.bind fun b => .leaf (add a b)

private def sumPieces {α} (zero : α) (add : α → α → α) (pieces : List (Pieces α)) : Pieces α :=
  pieces.foldr (combine add) (.leaf zero)

private lemma sumPieces_val {α} (zero : α) (add : α → α → α)
    (v : α → ℝ) (hz : v zero = 0) (ha : ∀ a b, v (add a b) = v a + v b)
    (ps : List (Pieces α)) (x : ℝ) :
    v ((sumPieces zero add ps).pick x) = (ps.map fun p => v (p.pick x)).sum := by
  induction ps with
  | nil => simpa only [sumPieces, List.foldr_nil, pick, List.map_nil, List.sum_nil] using hz
  | cons p ps ih =>
    simpa only [sumPieces, List.foldr_cons, combine, pick_bind, pick, ha, List.map_cons,
      List.sum_cons, add_right_inj] using ih

private structure Line where
  c : ℚ
  m : ℚ

private def Line.val (a : Line) (x : ℝ) : ℝ := a.c + a.m * x
private def Line.add (a b : Line) : Line := ⟨a.c + b.c, a.m + b.m⟩
private def Line.scale (s : ℚ) (a : Line) : Line := ⟨s * a.c, s * a.m⟩

private def tent (l c : ℚ) : Pieces Line :=
  .cut l false (.leaf ⟨c, -c / l⟩) (.leaf ⟨0, 0⟩)

private lemma tent_val (l c : ℚ) (hl : 0 < l) (x : ℝ) :
    ((tent l c).pick x).val x = (c : ℝ) * max (1 - x / l) 0 := by
  have h : (0 : ℝ) < l := by exact_mod_cast hl
  by_cases hx : x ≤ l
  · simp [tent, pick, hx, Line.val, max_eq_left (sub_nonneg.mpr ((div_le_one h).mpr hx))]
    ring
  · simp [tent, pick, hx, Line.val,
      max_eq_right (sub_nonpos.mpr ((one_le_div h).mpr (le_of_not_ge hx)))]

private def weights : Pieces Line :=
  sumPieces ⟨0, 0⟩ Line.add (params.map fun (l, c, _) => tent l c)

private lemma weights_val (x : ℝ) : (weights.pick x).val x = Row.weight x := by
  unfold weights
  rw [sumPieces_val ⟨0, 0⟩ Line.add (fun a => a.val x) (by simp [Line.val])
    (by intros; simp [Line.val, Line.add]; ring) _ x]
  unfold Row.weight
  rw [params_cast]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l, c, a⟩ h
  exact tent_val l c (width_pos _ h) x

/-- Select a branch by comparing an affine weight with a rational threshold. -/
private def cutWeight {α} (w : Line) (k : ℚ) (l r : Pieces α) : Pieces α :=
  if 0 < w.m then .cut ((k - w.c) / w.m) false l r
  else if w.m < 0 then .cut ((k - w.c) / w.m) true r l
  else if w.c ≤ k then l else r

private lemma pick_cutWeight {α} (w : Line) (k : ℚ) (l r : Pieces α) (x : ℝ) :
    (cutWeight w k l r).pick x = if w.val x ≤ k then l.pick x else r.pick x := by
  rcases lt_trichotomy w.m 0 with hm | hm | hm
  · have h : (w.m : ℝ) < 0 := by exact_mod_cast hm
    have he : x < ((k : ℝ) - w.c) / w.m ↔ ¬ w.val x ≤ k := by
      rw [lt_div_iff_of_neg h, Line.val]; constructor <;> intro hh <;> nlinarith
    simp [cutWeight, hm, not_lt.mpr hm.le, pick, he]
    split_ifs <;> first | rfl | linarith
  · simp [cutWeight, hm, Line.val]
    split_ifs <;> rfl
  · have h : (0 : ℝ) < w.m := by exact_mod_cast hm
    have he : x ≤ ((k : ℝ) - w.c) / w.m ↔ w.val x ≤ k := by
      rw [le_div_iff₀ h, Line.val]; constructor <;> intro hh <;> nlinarith
    simp [cutWeight, hm, pick, he]

/-- The candidate indexed by `j` beats every other candidate between its two
neighboring thresholds. Comparing with `k` factors the difference into a product. -/
private lemma envelope_eq {w : ℝ} (j : ℕ) (lo : j * ((j : ℝ) + 1) ≤ w)
    (hi : w ≤ ((j : ℝ) + 1) * (j + 2)) : Row.envelope w = (j : ℝ) + w / (j + 1) := by
  have hw : 0 ≤ w := (by positivity : (0 : ℝ) ≤ j * ((j : ℝ) + 1)).trans lo
  apply le_antisymm (ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; positivity⟩ j)
  apply le_ciInf
  intro k
  have h₁ : (0 : ℝ) < j + 1 := by positivity
  have h₂ : (0 : ℝ) < k + 1 := by positivity
  rcases lt_trichotomy k j with h | rfl | h
  · have hk : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    have hm : ((k : ℝ) + 1) * (j + 1) ≤ w := (mul_le_mul_of_nonneg_right hk h₁.le).trans lo
    field_simp
    nlinarith only [mul_nonneg (show 0 ≤ (j : ℝ) - k by linarith) (sub_nonneg.mpr hm)]
  · exact le_rfl
  · have hk : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    have hm : w ≤ ((j : ℝ) + 1) * (k + 1) := hi.trans (mul_le_mul_of_nonneg_left (by linarith) h₁.le)
    field_simp
    nlinarith only [mul_nonneg (show 0 ≤ (k : ℝ) - j by linarith) (sub_nonneg.mpr hm)]

private def candidate (w : Line) (j : ℕ) : Quad := ⟨j + w.c / (j + 1), w.m / (j + 1), 0⟩

private lemma candidate_val (w : Line) (j : ℕ) (x : ℝ) :
    (candidate w j).val x = j + w.val x / (j + 1) := by
  simp [candidate, Quad.val, Line.val]; ring

private def branches (w : Line) : ℕ → Pieces Quad
  | 0 => .leaf (candidate w 0)
  | j + 1 => cutWeight w ((j + 1) * (j + 2)) (branches w j) (.leaf (candidate w (j + 1)))

private lemma branches_val (w : Line) (n : ℕ) (x : ℝ) (hw : 0 ≤ w.val x)
    (hn : w.val x ≤ ((n : ℝ) + 1) * (n + 2)) :
    (branches w n).val x = Row.envelope (w.val x) := by
  induction n with
  | zero => simpa [branches, Pieces.val, pick, candidate_val] using
      (envelope_eq 0 (by simpa using hw) (by simpa using hn)).symm
  | succ j ih =>
    simp only [branches, Pieces.val, pick_cutWeight, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_ofNat]
    split_ifs with hk
    · exact ih hk
    · simpa [pick, candidate_val, Nat.cast_succ, add_assoc] using
        (envelope_eq (j + 1) (by push_cast; linarith) hn).symm

private def profile (s : ℚ) : Pieces Quad :=
  weights.bind fun w => branches (w.scale s) 9

def plus := profile 1
def minus := profile beta

theorem weight_nonneg (x : ℝ) : 0 ≤ Row.weight x := by
  simp [Row.weight, Row.windows]; positivity

private theorem weight_le {x : ℝ} (hx : 0 ≤ x) : Row.weight x ≤ 532 / 5 := by
  have h (l : ℝ) (hl : 0 < l) : max (1 - x / l) 0 ≤ 1 :=
    max_le (sub_le_self _ (div_nonneg hx hl.le)) zero_le_one
  simp [Row.weight, Row.windows]
  linarith only [h 50 (by norm_num), h 20 (by norm_num), h (925 / 100) (by norm_num),
    h (54 / 10) (by norm_num), h (225 / 100) (by norm_num)]

private lemma profile_val {s : ℚ} (hs : 0 ≤ s) (hs' : s ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    (profile s).val x = Row.envelope ((s : ℝ) * Row.weight x) := by
  have he : ((weights.pick x).scale s).val x = (s : ℝ) * Row.weight x := by
    rw [← weights_val]; simp [Line.scale, Line.val]; ring
  unfold profile Pieces.val
  rw [pick_bind, ← he]
  apply branches_val
  · rw [he]; exact mul_nonneg (by exact_mod_cast hs) (weight_nonneg x)
  · rw [he]
    have hu := mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ 1 by exact_mod_cast hs') (weight_nonneg x)
    norm_num
    linarith only [hu, weight_le hx]

theorem plus_val {x : ℝ} (hx : 0 ≤ x) : plus.val x = Row.forward x := by
  simpa [plus, Row.forward] using profile_val (s := 1) (by norm_num) (by norm_num) hx

theorem minus_val {x : ℝ} (hx : 0 ≤ x) : minus.val x = Row.backward x := by
  simpa [minus, beta, Row.beta, Row.backward] using
    profile_val (s := beta) (by norm_num [beta]) (by norm_num [beta]) hx

private def Quad.add (u v : Quad) : Quad := ⟨u.c + v.c, u.m + v.m, u.q + v.q⟩

/-- The quadratic `k (d + m x)²` in monomial coordinates. -/
private def squareLine (k d m : ℚ) : Quad := ⟨k * d ^ 2, 2 * k * d * m, k * m ^ 2⟩

private def rampTerm (b l k : ℚ) (rev : Bool) : Pieces Quad :=
  if rev then .cut (b - l) true (.leaf ⟨0, 0, 0⟩) (.leaf (squareLine k (l - b) 1))
  else .cut (l - b) false (.leaf (squareLine k (l - b) (-1))) (.leaf ⟨0, 0, 0⟩)

private lemma rampTerm_val (b l k : ℚ) (rev : Bool) (x : ℝ) :
    (rampTerm b l k rev).val x =
      k * (max ((l : ℝ) - (if rev then b - x else b + x)) 0) ^ 2 := by
  cases rev <;> simp only [rampTerm, Pieces.val, pick, Bool.false_eq_true, ↓reduceIte, Rat.cast_sub]
  all_goals split_ifs <;> simp [Quad.val, squareLine]
  all_goals first | right; linarith | rw [max_eq_left (by linarith)]; ring

def rampAt (b : ℚ) (rev : Bool) : Pieces Quad :=
  sumPieces ⟨0, 0, 0⟩ Quad.add (params.map fun (l, c, a) => rampTerm b l ((1 + beta) * c * a / (2 * l)) rev)

theorem rampAt_val (b : ℚ) (rev : Bool) (x : ℝ) :
    (rampAt b rev).val x = Row.ramp (if rev then b - x else b + x) := by
  unfold rampAt Pieces.val
  rw [sumPieces_val ⟨0, 0, 0⟩ Quad.add (fun a => a.val x) (by simp [Quad.val])
    (by intros; simp [Quad.val, Quad.add]; ring) _ x]
  unfold Row.ramp
  rw [params_cast]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l, c, a⟩ _
  simpa [beta, Row.beta, Pieces.val] using rampTerm_val b l ((1 + beta) * c * a / (2 * l)) rev x

end ErdosSwarm.Erdos530Gap.WindowQuadrature
