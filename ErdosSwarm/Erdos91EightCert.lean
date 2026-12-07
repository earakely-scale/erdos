import Mathlib
import ErdosSwarm.Erdos91ProfileEquations

/-!
# Erdős #91, eight points: a kernel checker for integer polynomial traces

This module gives a checker for the exact certificate in
`experiments/erdos91/eight-three-distances/` and proves it sound. Each refutation in that
certificate is a trace of operations on polynomials in `ℤ[x, y]`: the input polynomials, which
vanish at a putative realization, are combined by
* `add`: `a·x^u·y^v·P_i + b·x^w·y^z·P_j`, and
* `div`: the exact quotient of `P_i` by an allowed factor, which does not vanish,
each result being normalized (divided by the gcd of its coefficients, with positive leading
coefficient in the lexicographic order with `x` before `y`). The last polynomial must be `1`.

The soundness argument needs only that every operation maps polynomials vanishing at `(x, y)`
to polynomials vanishing at `(x, y)`; no canonical form is used in the proofs. The checker
recomputes an exact quotient and accepts it only if `f·q - p` reduces to the empty list.
-/

namespace ErdosSwarm.Erdos91.ThreeDistance

namespace Cert

/-- A term `c · x ^ i · y ^ j`. -/
structure Term where
  i : ℕ
  j : ℕ
  c : ℤ

/-- Polynomials in `ℤ[x, y]` as lists of terms (kept in descending lexicographic order by the
operations below, but no proof depends on that). -/
abbrev Poly := List Term

/-- The value of a term at `(x, y)`. -/
noncomputable def Term.eval (x y : ℝ) (t : Term) : ℝ := (t.c : ℝ) * x ^ t.i * y ^ t.j

/-- The value of a polynomial at `(x, y)`. -/
noncomputable def eval (x y : ℝ) : Poly → ℝ
  | [] => 0
  | t :: p => t.eval x y + eval x y p

@[simp] theorem eval_nil (x y : ℝ) : eval x y [] = 0 := rfl

@[simp] theorem eval_cons (x y : ℝ) (t : Term) (p : Poly) :
    eval x y (t :: p) = t.eval x y + eval x y p := rfl

/-- `t` comes strictly before `u` in the descending lexicographic order. -/
def Term.gt (t u : Term) : Bool := Nat.blt u.i t.i || (Nat.beq t.i u.i && Nat.blt u.j t.j)

/-- `t` and `u` have the same monomial. -/
def Term.same (t u : Term) : Bool := Nat.beq t.i u.i && Nat.beq t.j u.j

/-- Merge `t :: p` into a list, given `rec = add p`. -/
def addAux (t : Term) (p : Poly) (rec : Poly → Poly) : Poly → Poly
  | [] => t :: p
  | u :: q =>
    bif t.gt u then t :: rec (u :: q)
    else bif t.same u then
      (bif t.c + u.c == 0 then rec q else ⟨t.i, t.j, t.c + u.c⟩ :: rec q)
    else u :: addAux t p rec q

/-- Sum of two polynomials (a merge of sorted term lists). -/
def add : Poly → Poly → Poly
  | [], q => q
  | t :: p, q => addAux t p (add p) q

theorem eval_addAux (x y : ℝ) (t : Term) (p : Poly) (rec : Poly → Poly)
    (hrec : ∀ r, eval x y (rec r) = eval x y p + eval x y r) :
    ∀ q, eval x y (addAux t p rec q) = t.eval x y + eval x y p + eval x y q
  | [] => by simp [addAux]
  | u :: q => by
    have ih := eval_addAux x y t p rec hrec q
    unfold addAux
    cases hg : t.gt u
    · cases hs : t.same u
      · simp only [cond_false, eval_cons, ih]; ring
      · have hs' : t.i = u.i ∧ t.j = u.j := by
          simpa [Term.same, Nat.beq_eq] using hs
        have e : t.eval x y + u.eval x y = ((t.c + u.c : ℤ) : ℝ) * x ^ t.i * y ^ t.j := by
          simp only [Term.eval, hs'.1, hs'.2]; push_cast; ring
        cases hc : (t.c + u.c == 0)
        · simp only [cond_true, cond_false, eval_cons, hrec]
          simp only [Term.eval] at e ⊢; linarith
        · simp only [beq_iff_eq] at hc
          simp only [cond_true, cond_false, hrec, eval_cons]
          rw [hc] at e; simp at e; linarith
    · simp only [cond_true, eval_cons, hrec]; ring

@[simp] theorem eval_add (x y : ℝ) : ∀ p q : Poly, eval x y (add p q) = eval x y p + eval x y q
  | [], q => by simp [add]
  | t :: p, q => by
    simp only [add]
    rw [eval_addAux x y t p (add p) (fun r => eval_add x y p r) q, eval_cons]

/-- `a · x ^ u · y ^ v · p`, without the zero test. -/
def smulAux (a : ℤ) (u v : ℕ) : Poly → Poly
  | [] => []
  | t :: p => ⟨t.i + u, t.j + v, a * t.c⟩ :: smulAux a u v p

/-- `a · x ^ u · y ^ v · p`. -/
def smul (a : ℤ) (u v : ℕ) (p : Poly) : Poly := bif a == 0 then [] else smulAux a u v p

theorem eval_smulAux (x y : ℝ) (a : ℤ) (u v : ℕ) :
    ∀ p, eval x y (smulAux a u v p) = (a : ℝ) * x ^ u * y ^ v * eval x y p
  | [] => by simp [smulAux]
  | t :: p => by
    simp only [smulAux, eval_cons, eval_smulAux x y a u v p, Term.eval]; push_cast; ring

@[simp] theorem eval_smul (x y : ℝ) (a : ℤ) (u v : ℕ) (p : Poly) :
    eval x y (smul a u v p) = (a : ℝ) * x ^ u * y ^ v * eval x y p := by
  unfold smul
  cases h : (a == 0)
  · simp [eval_smulAux]
  · simp only [beq_iff_eq] at h; simp [h]

/-- `-p`. -/
def neg (p : Poly) : Poly := smul (-1) 0 0 p

@[simp] theorem eval_neg (x y : ℝ) (p : Poly) : eval x y (neg p) = - eval x y p := by
  simp [neg]

/-- Product of two polynomials. -/
def mul : Poly → Poly → Poly
  | [], _ => []
  | t :: p, q => add (smul t.c t.i t.j q) (mul p q)

@[simp] theorem eval_mul (x y : ℝ) : ∀ p q : Poly, eval x y (mul p q) = eval x y p * eval x y q
  | [], q => by simp [mul]
  | t :: p, q => by
    simp only [mul, eval_add, eval_smul, eval_mul x y p q, eval_cons, Term.eval]; ring

/-- The constant `c`. -/
def cst (c : ℤ) : Poly := bif c == 0 then [] else [⟨0, 0, c⟩]

@[simp] theorem eval_cst (x y : ℝ) (c : ℤ) : eval x y (cst c) = c := by
  unfold cst
  cases h : (c == 0)
  · simp [Term.eval]
  · simp only [beq_iff_eq] at h; simp [h]

/-- The gcd of the coefficients. -/
def content : Poly → ℕ
  | [] => 0
  | t :: p => Nat.gcd t.c.natAbs (content p)

/-- Divide every coefficient by `g`. -/
def divAll (g : ℤ) : Poly → Poly
  | [] => []
  | t :: p => ⟨t.i, t.j, t.c / g⟩ :: divAll g p

theorem content_dvd : ∀ (p : Poly), ∀ t ∈ p, ((content p : ℕ) : ℤ) ∣ t.c
  | [], t, ht => by simp at ht
  | u :: p, t, ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    · exact (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (content_dvd p t ht)

theorem eval_divAll_mul (x y : ℝ) (g : ℤ) :
    ∀ p : Poly, (∀ t ∈ p, g ∣ t.c) → eval x y (divAll g p) * g = eval x y p
  | [], _ => by simp [divAll]
  | t :: p, h => by
    have ih := eval_divAll_mul x y g p (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have ht : t.c / g * g = t.c := Int.ediv_mul_cancel (h t (by simp))
    simp only [divAll, eval_cons, Term.eval, add_mul, ← ih]
    have : ((t.c / g : ℤ) : ℝ) * g = t.c := by exact_mod_cast ht
    rw [← this]; ring

theorem eval_divAll_zero (x y : ℝ) : ∀ p : Poly, eval x y (divAll 0 p) = 0
  | [] => by simp [divAll]
  | t :: p => by simp [divAll, eval_divAll_zero x y p, Term.eval]

/-- Primitive normalization: divide by the content, then make the leading coefficient
positive. -/
def prim (p : Poly) : Poly :=
  match divAll (content p : ℤ) p with
  | [] => []
  | t :: q => bif decide (t.c < 0) then neg (t :: q) else t :: q

theorem eval_prim_eq_zero (x y : ℝ) (p : Poly) (hp : eval x y p = 0) : eval x y (prim p) = 0 := by
  have hd : eval x y (divAll (content p : ℤ) p) = 0 := by
    by_cases hg : ((content p : ℕ) : ℤ) = 0
    · rw [hg]; exact eval_divAll_zero x y p
    · have h := eval_divAll_mul x y _ p (content_dvd p)
      rw [hp] at h
      have hg' : ((content p : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hg
      exact (mul_eq_zero.mp h).resolve_right hg'
  unfold prim
  split
  · rfl
  · rename_i t q heq
    rw [heq] at hd
    cases decide (t.c < 0) <;> simp [hd]

/-! ### Exact division by an allowed factor -/

/-- Long division by `f` with leading term `lf`, at most `n` rounds; returns the reversed
quotient. Its correctness is never used: `divStep` checks the result. -/
def divLoop (f : Poly) (lf : Term) : ℕ → Poly → Poly → Poly
  | 0, _, q => q
  | _ + 1, [], q => q
  | n + 1, t :: r, q =>
    divLoop f lf n (add (t :: r) (smul (-(t.c / lf.c)) (t.i - lf.i) (t.j - lf.j) f))
      (⟨t.i - lf.i, t.j - lf.j, t.c / lf.c⟩ :: q)

/-- A candidate quotient of `p` by `f`. -/
def quot (f p : Poly) : Poly :=
  match f with
  | [] => []
  | lf :: _ => (divLoop f lf 400 p []).reverse

/-- The quotient of `p` by `f`, if `f · q - p` reduces to the empty list. -/
def divStep (f p : Poly) : Option Poly :=
  let q := quot f p
  bif (add (mul f q) (neg p)).isEmpty then some q else none

theorem eval_of_divStep (x y : ℝ) {f p q : Poly} (h : divStep f p = some q) :
    eval x y p = eval x y f * eval x y q := by
  unfold divStep at h
  cases he : (add (mul f (quot f p)) (neg p)).isEmpty
  · simp [he] at h
  · simp only [he, cond_true, Option.some.injEq] at h
    subst h
    have h0 := congrArg (eval x y) (List.isEmpty_iff.mp he)
    simp only [eval_add, eval_mul, eval_neg, eval_nil] at h0
    linarith

/-! ### Traces -/

/-- One instruction of a trace. -/
inductive Step
  /-- `a·x^u·y^v·P_i + b·x^w·y^z·P_j`, normalized. -/
  | add (i : ℕ) (a : ℤ) (u v : ℕ) (j : ℕ) (b : ℤ) (w z : ℕ)
  /-- The exact quotient of `P_i` by the allowed factor number `h`, normalized. -/
  | div (i h : ℕ)

/-- Polynomial number `i` when `vals` lists the `n` polynomials so far, latest first. -/
def get (vals : List Poly) (n i : ℕ) : Poly := vals.getD (n - 1 - i) []

/-- An index at or beyond `n` selects the newest polynomial, or `[]` for an empty history. -/
theorem get_eq_headD_of_le (vals : List Poly) {n i : ℕ} (hi : n ≤ i) :
    get vals n i = vals.headD [] := by
  rw [get, Nat.sub_eq_zero_of_le ((Nat.sub_le n 1).trans hi)]
  cases vals <;> rfl

/-- Replay a trace with allowed factors `fs`. -/
def run (fs : List Poly) : List Step → ℕ → List Poly → Option (ℕ × List Poly)
  | [], n, vals => some (n, vals)
  | .add i a u v j b w z :: ss, n, vals =>
    run fs ss (n + 1) (prim (add (smul a u v (get vals n i)) (smul b w z (get vals n j))) :: vals)
  | .div i h :: ss, n, vals =>
    match divStep (fs.getD h [⟨0, 0, 1⟩]) (get vals n i) with
    | some q => run fs ss (n + 1) (prim q :: vals)
    | none => none

/-- The polynomial `1`. -/
def isOne : Poly → Bool
  | [t] => Nat.beq t.i 0 && Nat.beq t.j 0 && t.c == 1
  | _ => false

theorem eval_isOne (x y : ℝ) {p : Poly} (h : isOne p = true) : eval x y p = 1 := by
  match p, h with
  | [t], h =>
    simp only [isOne, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
    simp [Term.eval, h.1.1, h.1.2, h.2]

/-- Every polynomial in the list vanishes at `(x, y)`. -/
def AllZero (x y : ℝ) (vals : List Poly) : Prop := ∀ p ∈ vals, eval x y p = 0

theorem eval_get (x y : ℝ) {vals : List Poly} (h : AllZero x y vals) (n i : ℕ) :
    eval x y (get vals n i) = 0 := by
  unfold get
  rcases Nat.lt_or_ge (n - 1 - i) vals.length with hl | hl
  · rw [List.getD_eq_getElem _ _ hl]; exact h _ (List.getElem_mem hl)
  · rw [List.getD_eq_default _ _ hl]; rfl

theorem run_sound (x y : ℝ) (fs : List Poly) (hfs : ∀ f ∈ fs, eval x y f ≠ 0) :
    ∀ (ss : List Step) (n : ℕ) (vals : List Poly) (m : ℕ) (out : List Poly),
      AllZero x y vals → run fs ss n vals = some (m, out) → AllZero x y out
  | [], n, vals, m, out, h, hr => by
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hr
    exact hr.2 ▸ h
  | .add i a u v j b w z :: ss, n, vals, m, out, h, hr => by
    simp only [run] at hr
    refine run_sound x y fs hfs ss _ _ m out ?_ hr
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · apply eval_prim_eq_zero
      simp [eval_get x y h]
    · exact h p hp
  | .div i k :: ss, n, vals, m, out, h, hr => by
    simp only [run] at hr
    split at hr
    · rename_i q hq
      refine run_sound x y fs hfs ss _ _ m out ?_ hr
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · apply eval_prim_eq_zero
        have e := eval_of_divStep x y hq
        rw [eval_get x y h] at e
        have hf : eval x y (fs.getD k [⟨0, 0, 1⟩]) ≠ 0 := by
          rcases Nat.lt_or_ge k fs.length with hl | hl
          · rw [List.getD_eq_getElem _ _ hl]; exact hfs _ (List.getElem_mem hl)
          · rw [List.getD_eq_default _ _ hl]; simp [Term.eval]
        exact (mul_eq_zero.mp e.symm).resolve_left hf
      · exact h p hp
    · simp at hr

/-- Replay `ss` from the inputs and check that polynomial number `one` is `1`. -/
def checkTrace (fs inputs : List Poly) (ss : List Step) (one : ℕ) : Bool :=
  match run fs ss inputs.length inputs.reverse with
  | some (n, vals) => isOne (get vals n one)
  | none => false

theorem checkTrace_sound (x y : ℝ) {fs inputs : List Poly} {ss : List Step} {one : ℕ}
    (h : checkTrace fs inputs ss one = true) (hfs : ∀ f ∈ fs, eval x y f ≠ 0)
    (hin : ∀ p ∈ inputs, eval x y p = 0) : False := by
  unfold checkTrace at h
  split at h
  · rename_i n vals hr
    have hz := run_sound x y fs hfs ss _ _ n vals (fun p hp => hin p (List.mem_reverse.mp hp)) hr
    have h1 := eval_isOne x y h
    rw [eval_get x y hz] at h1
    exact zero_ne_one h1
  · simp at h

/-! ### The input polynomials -/

/-- The polynomial `x`. -/
def X : Poly := [⟨1, 0, 1⟩]

/-- The polynomial `y`. -/
def Y : Poly := [⟨0, 1, 1⟩]

@[simp] theorem eval_X (x y : ℝ) : eval x y X = x := by simp [X, Term.eval]

@[simp] theorem eval_Y (x y : ℝ) : eval x y Y = y := by simp [Y, Term.eval]

/-- The labels `1`, `x`, `y` by digit, as a function on `ℕ`. -/
noncomputable def lab (x y : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | _ => y

/-- The labels as polynomials. -/
def labP : ℕ → Poly
  | 0 => cst 1
  | 1 => X
  | _ => Y

@[simp] theorem eval_labP (x y : ℝ) (t : ℕ) : eval x y (labP t) = lab x y t := by
  match t with
  | 0 => simp [labP, lab]
  | 1 => simp [labP, lab]
  | _ + 2 => simp [labP, lab]

theorem lab_eq_label (x y : ℝ) {t : ℕ} (ht : t < 3) : lab x y t = label x y ⟨t, ht⟩ := by
  interval_cases t <;> simp [lab, label]

theorem decode_eq (x y : ℝ) (q : Fin 27) :
    decode x y q = (lab x y (q / 9), lab x y (q / 3 % 3), lab x y (q % 3)) := by
  have h9 : (q : ℕ) / 9 < 3 := by have := q.isLt; omega
  have h3 : (q : ℕ) / 3 % 3 < 3 := Nat.mod_lt _ (by decide)
  have h1 : (q : ℕ) % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [lab_eq_label x y h9, lab_eq_label x y h3, lab_eq_label x y h1]
  rfl

/-- `axisSum` of the profile with index `i`, as a polynomial. -/
def AP (i : ℕ) : Poly :=
  add (cst 2) (add (smul 2 0 0 (labP (i / 9))) (add (neg (labP (i / 3 % 3))) (neg (labP (i % 3)))))

/-- `axisDiff` of the profile with index `i`, as a polynomial. -/
def BP (i : ℕ) : Poly := add (labP (i % 3)) (neg (labP (i / 3 % 3)))

theorem eval_AP (x y : ℝ) (q : Fin 27) : eval x y (AP q) = axisSum (decode x y q) := by
  rw [decode_eq]; simp [AP, axisSum]; ring

theorem eval_BP (x y : ℝ) (q : Fin 27) : eval x y (BP q) = axisDiff (decode x y q) := by
  rw [decode_eq]; simp [BP, axisDiff]; ring

/-- `phi` as a polynomial. -/
def phiP (s a b e : Poly) : Poly :=
  add (mul s (mul a a)) (add (mul (add (cst 4) (neg s)) (mul b b))
    (neg (smul 4 0 0 (mul s (mul (add (cst 4) (neg s)) e)))))

@[simp] theorem eval_phiP (x y : ℝ) (s a b e : Poly) :
    eval x y (phiP s a b e) = phi (eval x y s) (eval x y a) (eval x y b) (eval x y e) := by
  simp [phiP, phi]; ring

/-- The vertex equation of profile `i` for the base label with digit `base`, before
normalization. -/
def vertexP (base i : ℕ) : Poly := phiP (labP base) (AP i) (BP i) (labP (i / 9))

/-- The pair equation of profiles `i` and `j` (the product over the three labels), before
normalization. -/
def edgeP (base i j : ℕ) : Poly :=
  let a := add (AP i) (neg (AP j))
  let b := add (BP i) (neg (BP j))
  mul (phiP (labP base) a b (labP 0)) (mul (phiP (labP base) a b (labP 1)) (phiP (labP base) a b (labP 2)))

theorem eval_vertexP (x y : ℝ) (base : ℕ) (q : Fin 27) :
    eval x y (vertexP base q) = vertex x y (lab x y base) q := by
  simp only [vertexP, eval_phiP, eval_labP, eval_AP, eval_BP, vertex]
  rw [decode_eq]

theorem eval_edgeP (x y : ℝ) (base : ℕ) (q q' : Fin 27) :
    eval x y (edgeP base q q') = edge x y (lab x y base) q q' := by
  simp only [edgeP, eval_mul, eval_phiP, eval_add, eval_neg, eval_labP, eval_AP, eval_BP, edge,
    pair, ← sub_eq_add_neg]
  rw [← mul_assoc]; rfl

/-- The pairs `(a, b)` with `a` before `b` in the list. -/
def pairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairs l

theorem mem_pairs : ∀ {P : List ℕ} {a b : ℕ}, P.Nodup → (a, b) ∈ pairs P → a ∈ P ∧ b ∈ P ∧ a ≠ b
  | [], _, _, _, h => by simp [pairs] at h
  | c :: l, a, b, hP, h => by
    rw [List.nodup_cons] at hP
    simp only [pairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨d, hd, he⟩ | h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hd, fun hab => hP.1 (hab ▸ hd)⟩
    · obtain ⟨ha, hb, hab⟩ := mem_pairs hP.2 h
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hab⟩

/-- The inputs of a refutation of the profiles `P`: the normalized vertex equations in the
order of `P`, then the normalized pair equations in lexicographic order of the index pairs. -/
def inputs (base : ℕ) (P : List ℕ) : List Poly :=
  P.map (fun i => prim (vertexP base i)) ++ (pairs P).map (fun ab => prim (edgeP base ab.1 ab.2))

/-- The allowed factors `x, x - 1, y, y - 1, x - y`, and `x - 4` when the base is `x`. -/
def factors (base : ℕ) : List Poly :=
  [X, add X (cst (-1)), Y, add Y (cst (-1)), add X (neg Y)] ++
    (bif Nat.beq base 1 then [add X (cst (-4))] else [])

/-- A refutation: the profile indices, the trace and the index of the final `1`. -/
structure Ref where
  P : List ℕ
  steps : List Step
  one : ℕ

/-- No repeated entries. -/
def nodupB : List ℕ → Bool
  | [] => true
  | a :: l => !(l.contains a) && nodupB l

theorem nodup_of_nodupB : ∀ {P : List ℕ}, nodupB P = true → P.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun ha => ?_, nodup_of_nodupB h.2⟩
    have hc : l.contains a = true := by simpa using ha
    rw [hc] at h; exact Bool.noConfusion h.1

/-- Check one refutation in the case whose base label has digit `base` (`0` for `s = 1`,
`1` for `s = x`). -/
def checkRef (base : ℕ) (r : Ref) : Bool :=
  nodupB r.P && checkTrace (factors base) (inputs base r.P) r.steps r.one

/-- The nonvanishing of the allowed factors. -/
structure Labels (x y : ℝ) (base : ℕ) : Prop where
  x0 : x ≠ 0
  x1 : x ≠ 1
  y0 : y ≠ 0
  y1 : y ≠ 1
  xy : x ≠ y
  x4 : base = 1 → x ≠ 4

/-- Soundness of `checkRef`: an accepted refutation excludes every profile set containing its
profiles. -/
theorem not_equations_of_checkRef {x y : ℝ} {base : ℕ} (hL : Labels x y base) {r : Ref}
    (hr : checkRef base r = true) {T : Finset (Fin 27)} (hT : ∀ i ∈ r.P, ∃ q ∈ T, (q : ℕ) = i) :
    ¬ Equations x y (lab x y base) T := by
  rintro ⟨hN, hE⟩
  simp only [checkRef, Bool.and_eq_true] at hr
  have hnd := nodup_of_nodupB hr.1
  refine checkTrace_sound x y hr.2 ?_ ?_
  · intro f hf
    simp only [factors, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((rfl | rfl | rfl | rfl | rfl) | hf)
    · simpa using hL.x0
    · simpa [sub_eq_add_neg] using sub_ne_zero.mpr hL.x1
    · simpa using hL.y0
    · simpa [sub_eq_add_neg] using sub_ne_zero.mpr hL.y1
    · simpa [sub_eq_add_neg] using sub_ne_zero.mpr hL.xy
    · cases hb : Nat.beq base 1
      · simp [hb] at hf
      · simp only [hb, cond_true, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        have := hL.x4 (Nat.beq_eq.mp hb)
        simpa [sub_eq_add_neg] using sub_ne_zero.mpr this
  · intro p hp
    simp only [inputs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · apply eval_prim_eq_zero
      obtain ⟨q, hq, rfl⟩ := hT i hi
      rw [eval_vertexP]; exact hN q hq
    · obtain ⟨hi, hj, hne⟩ := mem_pairs hnd hij
      apply eval_prim_eq_zero
      obtain ⟨q, hq, rfl⟩ := hT i hi
      obtain ⟨q', hq', rfl⟩ := hT j hj
      rw [eval_edgeP]; exact hE q hq q' hq' (fun h => hne (h ▸ rfl))

end Cert

open Cert

/-- Soundness of the checker in the base case `s = 1`: if it accepts a refutation, then no
profile set containing the refutation's profiles satisfies the equations, for real labels with
`x ≠ 0, 1`, `y ≠ 0, 1` and `x ≠ y`. -/
theorem not_equations_one_of_checkRef {x y : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0)
    (hy1 : y ≠ 1) (hxy : x ≠ y) {r : Ref} (hr : checkRef 0 r = true) {T : Finset (Fin 27)}
    (hT : ∀ i ∈ r.P, ∃ q ∈ T, (q : ℕ) = i) : ¬ Equations x y 1 T :=
  not_equations_of_checkRef (base := 0) ⟨hx0, hx1, hy0, hy1, hxy, by simp⟩ hr hT

/-- Soundness of the checker in the base case `s = x`, with also `x ≠ 4`. -/
theorem not_equations_x_of_checkRef {x y : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0)
    (hy1 : y ≠ 1) (hxy : x ≠ y) (hx4 : x ≠ 4) {r : Ref} (hr : checkRef 1 r = true)
    {T : Finset (Fin 27)} (hT : ∀ i ∈ r.P, ∃ q ∈ T, (q : ℕ) = i) : ¬ Equations x y x T :=
  not_equations_of_checkRef (base := 1) ⟨hx0, hx1, hy0, hy1, hxy, fun _ => hx4⟩ hr hT

end ErdosSwarm.Erdos91.ThreeDistance
