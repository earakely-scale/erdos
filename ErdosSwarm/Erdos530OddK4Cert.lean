import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Erdős #530 BOUND P9cn: the EP3C separating certificate for odd-face `K₄` subdivisions

Paper: `experiments/erdos530/upper-terminal-hperfect/EP3C.md` §§1–2,
with the point `x` of `EP3.md` §1.
`sub ℓ` is the subdivision of `K₄` whose six paths have lengths `ℓ : Fin 6 → ℕ`.

**Lean-checked here**, for every `ℓ`:

* `card_face`: if all paths have length at least `1`, the face avoiding `t` has
  `faceLen ℓ t` vertices.
* `separating`: if all paths have length at least `2` and the four faces are odd, there are `x ≥ 0`
  satisfying every edge row and the four face rows, and weights `w`, with `w(S) < w·x` for every
  stable set `S`. All three parity types (all-odd, star, C4) are covered by one argument: branch
  vertex `j` is heavy iff the path `0j` is even, and then every path has exactly one light edge.

**Proof.** With `D p` the number of uncovered non-light edges of path `p` and `l p ∈ {0, 1}` telling
whether its light edge is covered, `w·x - w(S) = 4 - ∑ l + 2 ∑ D`. Around a face, `∑ (l - D)` is
even, so at most `2`; the four faces give `∑ (l - D) ≤ 4`, which settles `∑ D ≥ 1`. If `∑ D = 0`,
then `l p` counts the ends of `p` at which `S` differs from the heavy set; at most one branch vertex
can be such an end, so `∑ l ≤ 3`.

**In `Erdos530OddK4NotHPerfect`:** the point also satisfies the rows of all other odd cycles, so
`sub ℓ` is not h-perfect; that module does not classify the odd cycles.

**Not Lean-checked:** that the four faces are the only odd cycles of `sub ℓ` (EP3 §1,
**[paper proof]**). Paths of length `1` and the link to `HasOddK4` are not treated. No bound for
Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530OddK4Cert
open Finset

/-- First ends of the six paths `01, 02, 03, 12, 13, 23`. -/
def src : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
/-- Second ends of the six paths `01, 02, 03, 12, 13, 23`. -/
def tgt : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
/-- Vertices of the subdivision: the four branch vertices, and `ℓ p - 1` inner vertices on
path `p`. -/
abbrev V (ℓ : Fin 6 → ℕ) := Fin 4 ⊕ (Σ p : Fin 6, Fin (ℓ p - 1))
/-- Vertex `i` (`0 ≤ i ≤ ℓ p`) of path `p`. -/
def pv (ℓ : Fin 6 → ℕ) (p : Fin 6) (i : ℕ) : V ℓ :=
  if i = 0 then .inl (src p) else if h : i - 1 < ℓ p - 1 then .inr ⟨p, ⟨i - 1, h⟩⟩ else .inl (tgt p)
/-- The subdivision of `K₄` with path lengths `ℓ`. -/
def sub (ℓ : Fin 6 → ℕ) : SimpleGraph (V ℓ) :=
  .fromRel fun u v => ∃ p, ∃ i < ℓ p, u = pv ℓ p i ∧ v = pv ℓ p (i + 1)
/-- Path `p` is on the face avoiding the branch vertex `t`. -/
def onFace (t : Fin 4) (p : Fin 6) : Prop := src p ≠ t ∧ tgt p ≠ t
instance (t p) : Decidable (onFace t p) := inferInstanceAs (Decidable (_ ∧ _))
/-- Length of the face avoiding `t`. -/
def faceLen (ℓ : Fin 6 → ℕ) (t : Fin 4) : ℕ := ∑ p with onFace t p, ℓ p
instance (ℓ : Fin 6 → ℕ) (t : Fin 4) :
    DecidablePred fun v : V ℓ => v.elim (· ≠ t) (fun q => onFace t q.1) := by
  rintro (b | q) <;> dsimp <;> infer_instance
/-- Vertex set of the face avoiding `t`. -/
def face (ℓ : Fin 6 → ℕ) (t : Fin 4) : Finset (V ℓ) :=
  Finset.univ.filter fun v => v.elim (· ≠ t) (fun q => onFace t q.1)

/-- The three paths of each face, spelled out. -/
lemma sum_onFace {M : Type*} [AddCommMonoid M] (F : Fin 6 → M) :
    (∑ p with onFace 0 p, F p = F 3 + F 4 + F 5) ∧ (∑ p with onFace 1 p, F p = F 1 + F 2 + F 5) ∧
    (∑ p with onFace 2 p, F p = F 0 + F 2 + F 4) ∧
    (∑ p with onFace 3 p, F p = F 0 + F 1 + F 3) := by
  have h0 : univ.filter (onFace 0) = {3, 4, 5} := by decide
  have h1 : univ.filter (onFace 1) = {1, 2, 5} := by decide
  have h2 : univ.filter (onFace 2) = {0, 2, 4} := by decide
  have h3 : univ.filter (onFace 3) = {0, 1, 3} := by decide
  rw [h0, h1, h2, h3]
  simp [add_assoc]

section sums
variable {R : Type*} [CommRing R]

lemma pv_zero (ℓ : Fin 6 → ℕ) (p : Fin 6) : pv ℓ p 0 = .inl (src p) := by simp [pv]

lemma pv_last (ℓ : Fin 6 → ℕ) (p : Fin 6) (h : 1 ≤ ℓ p) : pv ℓ p (ℓ p) = .inl (tgt p) := by
  have : ℓ p ≠ 0 := by omega
  simp [pv, this]

lemma pv_inner (ℓ : Fin 6 → ℕ) (p : Fin 6) (j : Fin (ℓ p - 1)) :
    pv ℓ p (j.val + 1) = .inr ⟨p, j⟩ := by
  simp [pv]

/-- The edge sum of `g` along a path: each end once, each inner vertex twice. -/
lemma path_sum (ℓ : Fin 6 → ℕ) (g : V ℓ → R) (p : Fin 6) (h : 1 ≤ ℓ p) :
    ∑ i ∈ range (ℓ p), (g (pv ℓ p i) + g (pv ℓ p (i + 1))) =
      g (.inl (src p)) + g (.inl (tgt p)) + 2 * ∑ j, g (.inr ⟨p, j⟩) := by
  have e : ∑ j, g (.inr ⟨p, j⟩) = ∑ i ∈ range (ℓ p - 1), g (pv ℓ p (i + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => g (pv ℓ p (i + 1)))]
    exact Finset.sum_congr rfl fun j _ => by rw [pv_inner]
  have h1 : range (ℓ p) = range (ℓ p - 1 + 1) := by congr 1; omega
  have h2 : ℓ p - 1 + 1 = ℓ p := by omega
  rw [e, sum_add_distrib, h1, sum_range_succ', sum_range_succ (fun i => g (pv ℓ p (i + 1))),
    h2, pv_last ℓ p h, pv_zero]
  ring

/-- Twice the sum of `g` over a face is its edge sum around the face. -/
lemma face_sum (ℓ : Fin 6 → ℕ) (h : ∀ p, 1 ≤ ℓ p) (g : V ℓ → R) (t : Fin 4) :
    2 * ∑ v ∈ face ℓ t, g v =
      ∑ p with onFace t p, ∑ i ∈ range (ℓ p), (g (pv ℓ p i) + g (pv ℓ p (i + 1))) := by
  have e : ∑ v ∈ face ℓ t, g v =
      ∑ b with b ≠ t, g (.inl b) + ∑ p with onFace t p, ∑ j, g (.inr ⟨p, j⟩) := by
    simp only [face, sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Sum.elim_inl,
      Sum.elim_inr]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    by_cases h : onFace t p
    · rw [if_pos h]; exact sum_congr rfl fun j _ => if_pos h
    · rw [if_neg h]; exact sum_eq_zero fun j _ => if_neg h
  have b : ∑ p with onFace t p, (g (.inl (src p)) + g (.inl (tgt p))) =
      2 * ∑ b with b ≠ t, g (.inl b) := by
    obtain ⟨a0, a1, a2, a3⟩ := sum_onFace fun p => g (.inl (src p)) + g (.inl (tgt p))
    have c : ∀ t : Fin 4, ∑ b with b ≠ t, g (.inl b) = ∑ b, g (.inl b) - g (.inl t) := by
      intro t
      rw [filter_ne', eq_sub_iff_add_eq, sum_erase_add _ _ (mem_univ t)]
    rw [c, Fin.sum_univ_four]
    match t with
    | 0 => rw [a0]; simp only [src, tgt, Matrix.cons_val]; ring
    | 1 => rw [a1]; simp only [src, tgt, Matrix.cons_val]; ring
    | 2 => rw [a2]; simp only [src, tgt, Matrix.cons_val]; ring
    | 3 => rw [a3]; simp only [src, tgt, Matrix.cons_val]; ring
  rw [sum_congr rfl fun p _ => path_sum ℓ g p (h p), sum_add_distrib, b, e, ← mul_sum]
  ring

end sums

/-- **The face avoiding `t` has `faceLen ℓ t` vertices**, if all paths have length at least `1`. -/
theorem card_face (ℓ : Fin 6 → ℕ) (h : ∀ p, 1 ≤ ℓ p) (t : Fin 4) :
    (face ℓ t).card = faceLen ℓ t := by
  have := face_sum (R := ℤ) ℓ h (fun _ => 1) t
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_mul] at this
  have h2 : ((faceLen ℓ t : ℕ) : ℤ) = ∑ p with onFace t p, (ℓ p : ℤ) := by simp [faceLen]
  rw [← h2] at this
  omega

/-- Position of the light edge on a path whose first end is heavy (`s = true`) or not: it joins
vertices `lt s` and `lt s + 1`. -/
def lt (s : Bool) : ℕ := if s then 1 else 0
/-- Is position `i` heavy, on a path whose first end is heavy (`s = true`) or not?
The patterns are `H L L H L H …` and `L L H L H …`. -/
def pat (s : Bool) (i : ℕ) : Bool :=
  if s then i = 0 ∨ (2 ≤ i ∧ i % 2 = 1) else i ≠ 0 ∧ i % 2 = 0

/-- A far end is heavy exactly when the first end is, up to the parity of the length. -/
lemma pat_parity (s : Bool) {n : ℕ} (hn : 2 ≤ n) : pat s n = (s ^^ decide (n % 2 = 0)) := by
  have h0 : n ≠ 0 := by omega
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases s <;> simp [pat, h0, hn, h]

/-- Three lengths with odd sum: the parity of the third is determined by the other two. -/
lemma parity_xor {a b c : ℕ} (h : (a + b + c) % 2 = 1) :
    (decide (a % 2 = 0) ^^ decide (b % 2 = 0)) = decide (c % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have hc : c % 2 = 1 := by omega
    simp [ha, hb, hc]
  · have hc : c % 2 = 0 := by omega
    simp [ha, hb, hc]
  · have hc : c % 2 = 0 := by omega
    simp [ha, hb, hc]
  · have hc : c % 2 = 1 := by omega
    simp [ha, hb, hc]

/-- The light edge has no heavy end, every other edge has exactly one. -/
lemma pat_edge (s : Bool) (i : ℕ) :
    (i = lt s ∧ pat s i = false ∧ pat s (i + 1) = false) ∨
      (i ≠ lt s ∧ pat s (i + 1) = !pat s i) := by
  cases s
  · simp only [lt, pat, Bool.false_eq_true, if_false, ← decide_not, decide_eq_false_iff_not,
      decide_eq_decide]
    omega
  · simp only [lt, pat, if_true, ← decide_not, decide_eq_false_iff_not, decide_eq_decide]
    omega

/-- With `a ∈ {0, 1}` the membership of a vertex in `S` and `b` its heaviness: do they differ? -/
def dfc (b : Bool) (a : ℤ) : ℤ := if b then 1 - a else a

/-- If every edge but the light one is covered exactly once, then the light edge is covered once for
each end of the path at which membership differs from heaviness. -/
lemma path_state (s : Bool) (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℤ)
    (hone : ∀ i < n, i ≠ lt s → f i + f (i + 1) = 1) :
    f (lt s) + f (lt s + 1) = dfc (pat s 0) (f 0) + dfc (pat s n) (f n) := by
  have key : ∀ i, lt s + 1 ≤ i → i ≤ n → dfc (pat s i) (f i) = f (lt s + 1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      cases s <;> simp [dfc, pat, lt]
    | succ i hi ih =>
      intro hin
      have h1 := ih (by omega)
      have h2 := hone i (by omega) (by omega)
      rcases pat_edge s i with ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · rw [h, ← h1]
        cases pat s i <;> simp [dfc] <;> linarith
  rw [key n (by cases s <;> simp [lt] <;> omega) le_rfl]
  have : dfc (pat s 0) (f 0) = f (lt s) := by
    cases s
    · simp [dfc, pat, lt]
    · have := hone 0 (by omega) (by simp [lt])
      simp [dfc, pat, lt] at *
      linarith
  rw [this]

section cert
variable (ℓ : Fin 6 → ℕ)

/-- The heavy branch vertices: `j` is heavy iff the path `0j` is even. This covers all three parity
types (no even path; the three at one vertex; a 4-cycle) at once. -/
def sg : Fin 4 → Bool := ![false, ℓ 0 % 2 = 0, ℓ 1 % 2 = 0, ℓ 2 % 2 = 0]
/-- The heavy set `Z` of EP3C. -/
def hv : V ℓ → Bool := Sum.elim (sg ℓ) fun q => pat (sg ℓ (src q.1)) (q.2.val + 1)

/-- The weights: the sum of all edge rows, counted twice except for the light edges, counted once.
The four face rows add up to all edge rows once (`3` at a branch vertex, `2` at an inner one), so
this is EP3C's `w`, the sum of the non-light edge rows and the face rows. -/
def wt (v : V ℓ) : ℕ :=
  ∑ p, ∑ i ∈ range (ℓ p), (if i = lt (sg ℓ (src p)) then 1 else 2) *
    ((if v = pv ℓ p i then 1 else 0) + (if v = pv ℓ p (i + 1) then 1 else 0))

variable {ℓ}

/-- Pairing the weights with any function, path by path. -/
lemma wt_sum {R : Type*} [CommRing R] (g : V ℓ → R) :
    ∑ v, (wt ℓ v : R) * g v = ∑ p, ∑ i ∈ range (ℓ p),
      (if i = lt (sg ℓ (src p)) then 1 else 2) * (g (pv ℓ p i) + g (pv ℓ p (i + 1))) := by
  simp only [wt, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  split_ifs <;> simp only [mul_assoc, ← mul_sum, add_mul, sum_add_distrib, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true]

/-- With odd faces the pattern of each path ends correctly at its second end. -/
lemma sg_tgt (h2 : ∀ p, 2 ≤ ℓ p) (hodd : ∀ t, Odd (faceLen ℓ t)) (p : Fin 6) :
    pat (sg ℓ (src p)) (ℓ p) = sg ℓ (tgt p) := by
  have e : ∀ t, faceLen ℓ t % 2 = 1 := fun t => Nat.odd_iff.1 (hodd t)
  obtain ⟨-, a1, a2, a3⟩ := sum_onFace ℓ
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  rw [faceLen, a1] at e1
  rw [faceLen, a2] at e2
  rw [faceLen, a3] at e3
  rw [pat_parity _ (h2 p)]
  match p with
  | 0 => exact Bool.false_xor _
  | 1 => exact Bool.false_xor _
  | 2 => exact Bool.false_xor _
  | 3 =>
    exact parity_xor (a := ℓ 0) (b := ℓ 3) (c := ℓ 1) (by omega)
  | 4 =>
    exact parity_xor (a := ℓ 0) (b := ℓ 4) (c := ℓ 2) (by omega)
  | 5 =>
    exact parity_xor (a := ℓ 1) (b := ℓ 5) (c := ℓ 2) (by omega)

/-- Heaviness of vertex `i` of path `p`. -/
lemma hv_pv (h2 : ∀ p, 2 ≤ ℓ p) (hodd : ∀ t, Odd (faceLen ℓ t)) (p : Fin 6) (i : ℕ)
    (hi : i ≤ ℓ p) : hv ℓ (pv ℓ p i) = pat (sg ℓ (src p)) i := by
  have := h2 p
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [pv_zero]
    cases h : sg ℓ (src p) <;> simp [hv, h, pat]
  rcases hi.eq_or_lt with rfl | hi
  · rw [pv_last _ _ (by omega), sg_tgt h2 hodd]; rfl
  · obtain ⟨j, rfl⟩ : ∃ j : Fin (ℓ p - 1), i = j.val + 1 :=
      ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    rw [pv_inner]; rfl

/-- Consecutive vertices of a path are adjacent. -/
lemma adj_pv (p : Fin 6) (h2 : 2 ≤ ℓ p) (i : ℕ) (hi : i < ℓ p) :
    (sub ℓ).Adj (pv ℓ p i) (pv ℓ p (i + 1)) := by
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, .inl ⟨p, i, hi, rfl, rfl⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · have := pv_inner ℓ p ⟨0, by omega⟩
    simp only at this
    rw [pv_zero, this]; simp
  · have a := pv_inner ℓ p ⟨i - 1, by omega⟩
    simp only [Nat.sub_add_cancel h0] at a
    rw [a]
    by_cases hl : i + 1 = ℓ p
    · rw [hl, pv_last _ _ (by omega)]; simp
    · have b := pv_inner ℓ p ⟨i, by omega⟩
      simp only at b
      rw [b]
      simp
      omega

lemma lt_lt (s : Bool) {n : ℕ} (hn : 2 ≤ n) : lt s < n := by
  cases s <;> simp [lt] <;> omega

/-- The point `x`: `2/3` on heavy vertices, `1/3` elsewhere -/
def pt (ℓ : Fin 6 → ℕ) (v : V ℓ) : ℚ := if hv ℓ v then 2 / 3 else 1 / 3

/-- The edge rows at `x`: `2/3` on the light edges, `1` on all others. -/
lemma pt_edge (h2 : ∀ p, 2 ≤ ℓ p) (hodd : ∀ t, Odd (faceLen ℓ t)) (p : Fin 6) (i : ℕ)
    (hi : i < ℓ p) : pt ℓ (pv ℓ p i) + pt ℓ (pv ℓ p (i + 1)) =
      1 - if i = lt (sg ℓ (src p)) then 1 / 3 else 0 := by
  rw [pt, pt, hv_pv h2 hodd p i hi.le, hv_pv h2 hodd p (i + 1) hi]
  rcases pat_edge (sg ℓ (src p)) i with ⟨h, h', h''⟩ | ⟨h, h'⟩
  · rw [h', h'', if_pos h]; norm_num
  · rw [h', if_neg h]
    cases pat (sg ℓ (src p)) i <;> norm_num

/-- Every edge row holds at `x`. -/
lemma edge_row (h2 : ∀ p, 2 ≤ ℓ p) (hodd : ∀ t, Odd (faceLen ℓ t)) (u v : V ℓ)
    (huv : (sub ℓ).Adj u v) : pt ℓ u + pt ℓ v ≤ 1 := by
  have key : ∀ p, ∀ i < ℓ p, pt ℓ (pv ℓ p i) + pt ℓ (pv ℓ p (i + 1)) ≤ 1 := by
    intro p i hi
    rw [pt_edge h2 hodd p i hi]
    split_ifs <;> norm_num
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 huv).2 with
    ⟨p, i, hi, rfl, rfl⟩ | ⟨p, i, hi, rfl, rfl⟩
  · exact key p i hi
  · rw [add_comm]; exact key p i hi

/-- **The strict inequality of the certificate**: `w(S) < w·x` for every stable set `S`. -/
theorem wt_lt (h2 : ∀ p, 2 ≤ ℓ p) (hodd : ∀ t, Odd (faceLen ℓ t)) (S : Finset (V ℓ))
    (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ (sub ℓ).Adj u v) :
    ∑ v ∈ S, (wt ℓ v : ℚ) < ∑ v, (wt ℓ v : ℚ) * pt ℓ v := by
  have h1 : ∀ p, 1 ≤ ℓ p := fun p => by have := h2 p; omega
  -- the value of the certificate at the point
  have hx : ∑ v, (wt ℓ v : ℚ) * pt ℓ v = ∑ p, (2 * (ℓ p : ℚ) - 4 / 3) := by
    rw [wt_sum]
    refine sum_congr rfl fun p _ => ?_
    have : ∀ i ∈ range (ℓ p), (if i = lt (sg ℓ (src p)) then (1 : ℚ) else 2) *
        (pt ℓ (pv ℓ p i) + pt ℓ (pv ℓ p (i + 1))) =
        2 - if i = lt (sg ℓ (src p)) then 4 / 3 else 0 := by
      intro i hi
      rw [pt_edge h2 hodd p i (mem_range.1 hi)]
      split_ifs <;> norm_num
    rw [sum_congr rfl this, sum_sub_distrib, sum_ite_eq',
      if_pos (mem_range.2 (lt_lt _ (h2 p)))]
    simp [mul_comm]
  -- the stable set
  set g : V ℓ → ℤ := fun v => if v ∈ S then 1 else 0 with hg
  set e : Fin 6 → ℕ → ℤ := fun p i => g (pv ℓ p i) + g (pv ℓ p (i + 1)) with he
  have g01 : ∀ v, 0 ≤ g v ∧ g v ≤ 1 := fun v => by simp only [hg]; split_ifs <;> simp
  have ele : ∀ p, ∀ i < ℓ p, e p i ≤ 1 := by
    intro p i hi
    by_contra hc
    have a := hS (pv ℓ p i)
    have b := adj_pv p (h2 p) i hi
    simp only [he, hg] at hc
    split_ifs at hc with q1 q2 <;> first | exact a q1 _ q2 b | simp at hc
  set l : Fin 6 → ℤ := fun p => e p (lt (sg ℓ (src p))) with hl
  set D : Fin 6 → ℤ := fun p =>
    ∑ i ∈ range (ℓ p), if i = lt (sg ℓ (src p)) then 0 else 1 - e p i with hD
  set z : Fin 4 → ℤ := fun b => dfc (sg ℓ b) (g (.inl b)) with hz
  have l1 : ∀ p, l p ≤ 1 := fun p => ele p _ (lt_lt _ (h2 p))
  have Dterm : ∀ p, ∀ i ∈ range (ℓ p),
      0 ≤ if i = lt (sg ℓ (src p)) then 0 else 1 - e p i := by
    intro p i hi
    have := ele p i (mem_range.1 hi)
    split_ifs <;> omega
  have D0 : ∀ p, 0 ≤ D p := fun p => sum_nonneg (Dterm p)
  have z0 : ∀ b, 0 ≤ z b := by
    intro b
    have := g01 (.inl b)
    simp only [hz, dfc]
    split_ifs <;> omega
  have Dl : ∀ p, D p = 0 → l p = z (src p) + z (tgt p) := by
    intro p hp
    have h := (sum_eq_zero_iff_of_nonneg (Dterm p)).1 hp
    have := path_state (sg ℓ (src p)) (ℓ p) (h2 p) (fun i => g (pv ℓ p i)) (by
      intro i hi hne
      have := h i (mem_range.2 hi)
      rw [if_neg hne] at this
      simp only [he] at this
      linarith)
    rw [sg_tgt h2 hodd, pv_zero, pv_last _ _ (h1 p)] at this
    have p0 : pat (sg ℓ (src p)) 0 = sg ℓ (src p) := by
      cases sg ℓ (src p) <;> simp [pat]
    rw [p0] at this
    exact this
  have se : ∀ p, ∑ i ∈ range (ℓ p), e p i = ℓ p - 1 - D p + l p := by
    intro p
    have : ∀ i ∈ range (ℓ p), e p i = 1 - (if i = lt (sg ℓ (src p)) then 0 else 1 - e p i) +
        (if i = lt (sg ℓ (src p)) then e p i - 1 else 0) := by
      intro i _; split_ifs <;> ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_ite_eq',
      if_pos (mem_range.2 (lt_lt _ (h2 p)))]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, hD, hl]
    ring
  have sw : ∑ v ∈ S, (wt ℓ v : ℤ) = ∑ p, (2 * (ℓ p - 1) - 2 * D p + l p) := by
    have a : ∑ v ∈ S, (wt ℓ v : ℤ) = ∑ v, (wt ℓ v : ℤ) * g v := by simp [hg]
    rw [a, wt_sum]
    refine sum_congr rfl fun p _ => ?_
    have : ∀ i ∈ range (ℓ p), (if i = lt (sg ℓ (src p)) then (1 : ℤ) else 2) *
        (g (pv ℓ p i) + g (pv ℓ p (i + 1))) =
        2 * e p i - if i = lt (sg ℓ (src p)) then e p i else 0 := by
      intro i _; simp only [he]; split_ifs <;> ring
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, se, sum_ite_eq',
      if_pos (mem_range.2 (lt_lt _ (h2 p)))]
    simp only [hl]
    ring
  have ev : ∀ t, 2 * ∑ v ∈ face ℓ t, g v = ∑ p with onFace t p, (ℓ p - 1 - D p + l p) :=
    fun t => (face_sum ℓ h1 g t).trans (sum_congr rfl fun p _ => se p)
  have main : ∑ v ∈ S, (wt ℓ v : ℤ) < ∑ p, 2 * (ℓ p : ℤ) - 8 := by
    rw [sw]
    have o : ∀ t, faceLen ℓ t % 2 = 1 := fun t => Nat.odd_iff.1 (hodd t)
    clear_value l D z g
    clear sw se hx hS ele Dterm hl hD hz he hg g01
    obtain ⟨a0, a1, a2, a3⟩ := sum_onFace ℓ
    obtain ⟨b0, b1, b2, b3⟩ := sum_onFace fun p => (ℓ p : ℤ) - 1 - D p + l p
    have q0 := (ev 0).trans b0
    have q1 := (ev 1).trans b1
    have q2 := (ev 2).trans b2
    have q3 := (ev 3).trans b3
    have o0 := o 0
    have o1 := o 1
    have o2 := o 2
    have o3 := o 3
    rw [faceLen, a0] at o0
    rw [faceLen, a1] at o1
    rw [faceLen, a2] at o2
    rw [faceLen, a3] at o3
    generalize ∑ v ∈ face ℓ 0, g v = s0 at q0
    generalize ∑ v ∈ face ℓ 1, g v = s1 at q1
    generalize ∑ v ∈ face ℓ 2, g v = s2 at q2
    generalize ∑ v ∈ face ℓ 3, g v = s3 at q3
    have d0 : D 0 = 0 → l 0 = z 0 + z 1 := Dl 0
    have d1 : D 1 = 0 → l 1 = z 0 + z 2 := Dl 1
    have d2 : D 2 = 0 → l 2 = z 0 + z 3 := Dl 2
    have d3 : D 3 = 0 → l 3 = z 1 + z 2 := Dl 3
    have d4 : D 4 = 0 → l 4 = z 1 + z 3 := Dl 4
    have d5 : D 5 = 0 → l 5 = z 2 + z 3 := Dl 5
    have := l1 0; have := l1 1; have := l1 2; have := l1 3; have := l1 4; have := l1 5
    have := D0 0; have := D0 1; have := D0 2; have := D0 3; have := D0 4; have := D0 5
    have := z0 0; have := z0 1; have := z0 2; have := z0 3
    simp only [Fin.sum_univ_six]
    -- each face sum is an even number at most `3`, hence at most `2`
    have f0 : l 3 + l 4 + l 5 - (D 3 + D 4 + D 5) ≤ 2 := by omega
    have f1 : l 1 + l 2 + l 5 - (D 1 + D 2 + D 5) ≤ 2 := by omega
    have f2 : l 0 + l 2 + l 4 - (D 0 + D 2 + D 4) ≤ 2 := by omega
    have f3 : l 0 + l 1 + l 3 - (D 0 + D 1 + D 3) ≤ 2 := by omega
    clear q0 q1 q2 q3 o0 o1 o2 o3
    by_cases hd : D 0 = 0 ∧ D 1 = 0 ∧ D 2 = 0 ∧ D 3 = 0 ∧ D 4 = 0 ∧ D 5 = 0
    · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hd
      have := d0 h0; have := d1 h1; have := d2 h2
      have := d3 h3; have := d4 h4; have := d5 h5
      clear d0 d1 d2 d3 d4 d5
      omega
    · have : 1 ≤ D 0 + D 1 + D 2 + D 3 + D 4 + D 5 := by omega
      clear d0 d1 d2 d3 d4 d5 hd
      omega
  have hc : (∑ v ∈ S, (wt ℓ v : ℚ)) < ∑ p, 2 * (ℓ p : ℚ) - 8 := by exact_mod_cast main
  rw [hx, sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num at hc ⊢
  linarith

/-- **The EP3C certificate.** For every subdivision of `K₄` with all paths of length at least `2`
and four odd faces, some `x ≥ 0` satisfies all edge rows and the four face rows, while some weights
`w` have `w(S) < w·x` for every stable set `S`. -/
theorem separating (ℓ : Fin 6 → ℕ) (h2 : ∀ p, 2 ≤ ℓ p) (hodd : ∀ t, Odd (faceLen ℓ t)) :
    ∃ (x : V ℓ → ℚ) (w : V ℓ → ℕ), (∀ v, 0 ≤ x v) ∧
      (∀ u v, (sub ℓ).Adj u v → x u + x v ≤ 1) ∧
      (∀ t, ∑ v ∈ face ℓ t, x v ≤ ((faceLen ℓ t : ℚ) - 1) / 2) ∧
      ∀ S : Finset (V ℓ), (∀ u ∈ S, ∀ v ∈ S, ¬ (sub ℓ).Adj u v) →
        (∑ v ∈ S, (w v : ℚ)) < ∑ v, (w v : ℚ) * x v := by
  have h1 : ∀ p, 1 ≤ ℓ p := fun p => by have := h2 p; omega
  refine ⟨pt ℓ, wt ℓ, fun v => ?_, fun u v huv => ?_, fun t => ?_, fun S hS => ?_⟩
  · unfold pt; split_ifs <;> norm_num
  · exact edge_row h2 hodd u v huv
  · have e := face_sum ℓ h1 (pt ℓ) t
    have e' : ∀ p, ∑ i ∈ range (ℓ p), (pt ℓ (pv ℓ p i) + pt ℓ (pv ℓ p (i + 1))) =
        (ℓ p : ℚ) - 1 / 3 := by
      intro p
      rw [sum_congr rfl fun i hi => pt_edge h2 hodd p i (mem_range.1 hi), sum_sub_distrib,
        sum_ite_eq', if_pos (mem_range.2 (lt_lt _ (h2 p)))]
      simp
    have c : ∀ t, (univ.filter (onFace t)).card = 3 := by decide
    rw [sum_congr rfl fun p _ => e' p, sum_sub_distrib, sum_const, c t] at e
    have f : (faceLen ℓ t : ℚ) = ∑ p with onFace t p, (ℓ p : ℚ) := by simp [faceLen]
    rw [f]
    simp only [nsmul_eq_mul] at e
    push_cast at e
    linarith
  · exact wt_lt h2 hodd S hS

-- the definitions on one small case
example : ∀ t, (face ![3,3,3,3,3,3] t).card = 9 ∧ faceLen ![3,3,3,3,3,3] t = 9 := by decide +kernel
end cert
end ErdosSwarm.Erdos530OddK4Cert
