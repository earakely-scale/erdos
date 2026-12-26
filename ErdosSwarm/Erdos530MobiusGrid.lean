import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Erdős #530: the Möbius grid `M(k,k)` and Lemma F of MOBTERM_TAU6

This is the first Lean step towards Theorem (M) of
`experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU9.md`: for odd `k`, deleting any `k - 2` sites from the
Möbius grid leaves a subdivision of `K₄` with four odd faces. The paper proof formalised here is
`MOBTERM_TAU6.md` §§1–2.

**Lean-checked here**, for every odd `k`:

* `parity`: an edge of `mob k` is a closure edge exactly when its ends have the same colour `(row + column) % 2`;
* `lemmaF_mirror`, Lemma F (i): two free mirror rows and two free columns give an odd-face `K₄` subdivision;
* `lemmaF_boundary`, Lemma F (ii): two free rows and the two free boundary columns give one too.

**Not proved here:** Theorem (M) itself, and any step from it to h-perfection. This module changes no bound on Sidon
subsets, so the bounds known for Erdős #530 are the same as before.

`HasPath` and its lemmas `HasPath.join`, `hasPath_row`, `hasPath_col`, together with the builder
`hasOddK4_of_hasPath`, are meant for reuse.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

/-- `p q` is a closure edge of the Möbius grid, from the last column to the first, with the rows reversed. -/
def clos (k : ℕ) (p q : Fin k × Fin k) : Prop :=
  p.2.val + 1 = k ∧ q.2.val = 0 ∧ p.1.val + q.1.val + 1 = k

/-- The Möbius grid `M(k,k)` on sites (row, column): the grid edges and the `k` closure edges. -/
def mob (k : ℕ) : SimpleGraph (Fin k × Fin k) := .fromRel fun p q =>
  (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨ (p.2 = q.2 ∧ p.1.val + 1 = q.1.val) ∨ clos k p q

/-- `G` has a `K₄` subdivision that avoids `T` and whose four faces are odd cycles: four distinct branch vertices
`b`, and for `i < j` a path `P i j` from `b i` to `b j`, any two of which meet only in a common branch end. -/
def HasOddK4 {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∃ (b : Fin 4 → V) (P : ∀ i j, G.Walk (b i) (b j)), b.Injective ∧
    (∀ i j, i < j → (P i j).IsPath ∧ ∀ v ∈ (P i j).support, v ∉ T) ∧
    (∀ i j i' j', i < j → i' < j' → (i, j) ≠ (i', j') →
      ∀ v ∈ (P i j).support, v ∈ (P i' j').support →
        ∃ l, v = b l ∧ (l = i ∨ l = j) ∧ (l = i' ∨ l = j')) ∧
    ∀ i j l, i < j → j < l → Odd ((P i j).length + (P j l).length + (P i l).length)

/-! ### Paths with a known length and a bound on their support -/

section HasPath

variable {V : Type*} {G : SimpleGraph V} {a b c d : V} {m n : ℕ} {S S' : V → Prop}

/-- `G` has a path from `a` to `b` of length `n` all of whose vertices satisfy `S`. -/
def HasPath (G : SimpleGraph V) (a b : V) (n : ℕ) (S : V → Prop) : Prop :=
  ∃ p : G.Walk a b, p.IsPath ∧ p.length = n ∧ ∀ v ∈ p.support, S v

theorem HasPath.nil (h : S a) : HasPath G a a 0 S :=
  ⟨.nil, .nil, rfl, by simpa using h⟩

theorem HasPath.mono (h : HasPath G a b n S) (hS : ∀ v, S v → S' v) : HasPath G a b n S' :=
  let ⟨p, hp, hn, hs⟩ := h
  ⟨p, hp, hn, fun v hv => hS v (hs v hv)⟩

theorem HasPath.symm (h : HasPath G a b n S) : HasPath G b a n S :=
  let ⟨p, hp, hn, hs⟩ := h
  ⟨p.reverse, hp.reverse, by simpa using hn, by simpa using hs⟩

/-- Two paths on disjoint vertex sets, joined by an edge. -/
theorem HasPath.join (h : HasPath G a b m S) (e : G.Adj b c) (h' : HasPath G c d n S')
    (hd : ∀ v, S v → ¬ S' v) : HasPath G a d (m + 1 + n) fun v => S v ∨ S' v := by
  obtain ⟨p, hp, rfl, hs⟩ := h
  obtain ⟨q, hq, rfl, hs'⟩ := h'
  refine ⟨p.append (.cons e q), ?_, by simp; omega, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
    exact List.Nodup.append hp.support_nodup hq.support_nodup fun v hv hv' => hd v (hs v hv) (hs' v hv')
  · intro v hv
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_append] at hv
    exact hv.imp (hs v) (hs' v)

/-- An odd-face `K₄` subdivision from six paths given by their lengths `n i j` and vertex bounds `S i j`. -/
theorem hasOddK4_of_hasPath {T : Finset V} (b : Fin 4 → V) (n : Fin 4 → Fin 4 → ℕ) (S : Fin 4 → Fin 4 → V → Prop)
    (hb : b.Injective) (hP : ∀ i j, i < j → HasPath G (b i) (b j) (n i j) (S i j))
    (hT : ∀ i j, i < j → ∀ v, S i j v → v ∉ T)
    (hS : ∀ i j i' j', i < j → i' < j' → (i, j) ≠ (i', j') → ∀ v, S i j v → S i' j' v →
      ∃ l, v = b l ∧ (l = i ∨ l = j) ∧ (l = i' ∨ l = j'))
    (hn : ∀ i j l, i < j → j < l → Odd (n i j + n j l + n i l)) : HasOddK4 G T := by
  have key : ∀ i j, ∃ p : G.Walk (b i) (b j),
      i < j → p.IsPath ∧ p.length = n i j ∧ ∀ v ∈ p.support, S i j v := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hP i j h).imp fun _ hp _ => hp
    · exact ⟨.nil, fun h => absurd h (lt_irrefl _)⟩
    · exact ⟨(hP j i h).choose.reverse, fun h' => absurd h' h.asymm⟩
  choose P hP' using key
  refine ⟨b, P, hb, fun i j h => ⟨(hP' i j h).1, fun v hv => hT i j h v ((hP' i j h).2.2 v hv)⟩, ?_, ?_⟩
  · intro i j i' j' h h' hne v hv hv'
    exact hS i j i' j' h h' hne v ((hP' i j h).2.2 v hv) ((hP' i' j' h').2.2 v hv')
  · intro i j l h h'
    rw [(hP' i j h).2.1, (hP' j l h').2.1, (hP' i l (h.trans h')).2.1]
    exact hn i j l h h'

end HasPath

/-! ### Edges and segments of the Möbius grid -/

variable {k : ℕ}

/-- Grid edges change the colour `(row + column) % 2` and closure edges keep it. -/
theorem parity (hk : Odd k) {p q : Fin k × Fin k} (h : (mob k).Adj p q) :
    (clos k p q ∨ clos k q p) ↔ (p.1.val + p.2.val) % 2 = (q.1.val + q.2.val) % 2 := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨m, rfl⟩ := hk
  simp only [mob, SimpleGraph.fromRel_adj, clos, Fin.ext_iff] at *
  omega

theorem adj_row (r : Fin k) {x y : Fin k} (h : x.val + 1 = y.val) : (mob k).Adj (r, x) (r, y) := by
  rw [mob, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, .inl (.inl ⟨rfl, h⟩)⟩
  have := congrArg (fun p => p.2.val) e
  simp only at this
  omega

theorem adj_col (c : Fin k) {x y : Fin k} (h : x.val + 1 = y.val) : (mob k).Adj (x, c) (y, c) := by
  rw [mob, SimpleGraph.fromRel_adj]
  refine ⟨fun e => ?_, .inl (.inr (.inl ⟨rfl, h⟩))⟩
  have := congrArg (fun p => p.1.val) e
  simp only at this
  omega

/-- A closure edge; `1 < k` only excludes the loop of `M(1,1)`. -/
theorem adj_clos (hk : 1 < k) {p q : Fin k × Fin k} (h : clos k p q) : (mob k).Adj p q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [mob, SimpleGraph.fromRel_adj, clos, ne_eq, Prod.mk.injEq, Fin.ext_iff] at *
  omega

/-- The segment of row `r` from column `x` to column `y`. -/
theorem hasPath_row (r : Fin k) {x y : Fin k} (h : x ≤ y) :
    HasPath (mob k) (r, x) (r, y) (y.val - x.val) fun v => v.1.val = r.val ∧ x.val ≤ v.2.val ∧ v.2.val ≤ y.val := by
  obtain ⟨n, hn⟩ : ∃ n, y.val - x.val = n := ⟨_, rfl⟩
  rw [hn]
  induction n generalizing x with
  | zero =>
    obtain rfl : x = y := Fin.ext (by rw [Fin.le_def] at h; omega)
    exact .nil ⟨rfl, le_rfl, le_rfl⟩
  | succ n ih =>
    have hz : x.val + 1 < k := by omega
    have := (HasPath.nil (G := mob k) (a := (r, x)) (S := fun v => v = (r, x)) rfl).join
      (adj_row r (y := ⟨x.val + 1, hz⟩) rfl) (ih (by rw [Fin.le_def]; simp only; omega) (by simp only; omega))
      (by rintro _ rfl; simp)
    rw [show 0 + 1 + n = n + 1 by omega] at this
    refine this.mono ?_
    rintro v (rfl | hv)
    · exact ⟨rfl, le_rfl, h⟩
    · simp only at hv
      omega

/-- The segment of column `c` from row `x` to row `y`. -/
theorem hasPath_col (c : Fin k) {x y : Fin k} (h : x ≤ y) :
    HasPath (mob k) (x, c) (y, c) (y.val - x.val) fun v => v.2.val = c.val ∧ x.val ≤ v.1.val ∧ v.1.val ≤ y.val := by
  obtain ⟨n, hn⟩ : ∃ n, y.val - x.val = n := ⟨_, rfl⟩
  rw [hn]
  induction n generalizing x with
  | zero =>
    obtain rfl : x = y := Fin.ext (by rw [Fin.le_def] at h; omega)
    exact .nil ⟨rfl, le_rfl, le_rfl⟩
  | succ n ih =>
    have hz : x.val + 1 < k := by omega
    have := (HasPath.nil (G := mob k) (a := (x, c)) (S := fun v => v = (x, c)) rfl).join
      (adj_col c (y := ⟨x.val + 1, hz⟩) rfl) (ih (by rw [Fin.le_def]; simp only; omega) (by simp only; omega))
      (by rintro _ rfl; simp)
    rw [show 0 + 1 + n = n + 1 by omega] at this
    refine this.mono ?_
    rintro v (rfl | hv)
    · exact ⟨rfl, le_rfl, h⟩
    · simp only at hv
      omega

/-- From `(r, x)` along row `r` to the last column, across the closure edge, and along the mirror row `r'` to
`(r', y)`. -/
theorem hasPath_row_clos {r r' : Fin k} (hm : r.val + r'.val + 1 = k) (hr : r ≠ r') (x y : Fin k) :
    HasPath (mob k) (r, x) (r', y) (k - x.val + y.val) fun v =>
      (v.1.val = r.val ∧ x.val ≤ v.2.val) ∨ (v.1.val = r'.val ∧ v.2.val ≤ y.val) := by
  have hr' : r.val ≠ r'.val := fun h => hr (Fin.ext h)
  have hx := x.isLt
  have := (hasPath_row r (x := x) (y := ⟨k - 1, by omega⟩) (by rw [Fin.le_def]; simp only; omega)).join
    (adj_clos (by omega) (q := (r', ⟨0, by omega⟩)) ⟨by simp only; omega, rfl, hm⟩)
    (hasPath_row r' (y := y) (by rw [Fin.le_def]; simp)) (by intro v; simp only; omega)
  simp only at this
  rw [show k - 1 - x.val + 1 + (y.val - 0) = k - x.val + y.val by omega] at this
  exact this.mono fun v hv => by omega

/-- From `(x, c)` in the first column down to the last row, across the closure edge to row `0` of the last column
`c'`, and down to `(y, c')`. -/
theorem hasPath_col_clos {c c' : Fin k} (hk : 1 < k) (hc : c.val = 0) (hc' : c'.val + 1 = k) (x y : Fin k) :
    HasPath (mob k) (x, c) (y, c') (k - x.val + y.val) fun v =>
      (v.2.val = c.val ∧ x.val ≤ v.1.val) ∨ (v.2.val = c'.val ∧ v.1.val ≤ y.val) := by
  have hx := x.isLt
  have := (hasPath_col c (x := x) (y := ⟨k - 1, by omega⟩) (by rw [Fin.le_def]; simp only; omega)).join
    (adj_clos hk (p := (⟨0, by omega⟩, c')) ⟨hc', hc, by simp only; omega⟩).symm
    (hasPath_col c' (y := y) (by rw [Fin.le_def]; simp)) (by intro v; simp only; omega)
  simp only at this
  rw [show k - 1 - x.val + 1 + (y.val - 0) = k - x.val + y.val by omega] at this
  exact this.mono fun v hv => by omega

/-- The same with the columns exchanged: from the last column `c` across to the first column `c'`. -/
theorem hasPath_col_clos' {c c' : Fin k} (hk : 1 < k) (hc : c.val + 1 = k) (hc' : c'.val = 0) (x y : Fin k) :
    HasPath (mob k) (x, c) (y, c') (k - x.val + y.val) fun v =>
      (v.2.val = c.val ∧ x.val ≤ v.1.val) ∨ (v.2.val = c'.val ∧ v.1.val ≤ y.val) := by
  have hx := x.isLt
  have := (hasPath_col c (x := x) (y := ⟨k - 1, by omega⟩) (by rw [Fin.le_def]; simp only; omega)).join
    (adj_clos hk (q := (⟨0, by omega⟩, c')) ⟨hc, hc', by simp only; omega⟩)
    (hasPath_col c' (y := y) (by rw [Fin.le_def]; simp)) (by intro v; simp only; omega)
  simp only at this
  rw [show k - 1 - x.val + 1 + (y.val - 0) = k - x.val + y.val by omega] at this
  exact this.mono fun v hv => by omega

/-! ### Lemma F -/

/-- The six paths `P i j`, `i < j`, of a `K₄` as a function of `i` and `j`; the other values don't matter. -/
def six {α : Type*} (x01 x02 x03 x12 x13 x23 : α) (i j : Fin 4) : α :=
  if i = 0 then if j = 1 then x01 else if j = 2 then x02 else x03
  else if i = 1 then if j = 2 then x12 else x13 else x23

/-- A `K₄` builder with the four branch vertices and the six paths written out. The hypotheses on the vertex bounds
are the fifteen pairs of paths: three disjoint pairs, and three pairs at each branch vertex. -/
theorem hasOddK4_of_six {V : Type*} {G : SimpleGraph V} {T : Finset V} {b0 b1 b2 b3 : V}
    {n01 n02 n03 n12 n13 n23 : ℕ} {S01 S02 S03 S12 S13 S23 : V → Prop}
    (hb : b0 ≠ b1 ∧ b0 ≠ b2 ∧ b0 ≠ b3 ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3)
    (h01 : HasPath G b0 b1 n01 S01) (h02 : HasPath G b0 b2 n02 S02) (h03 : HasPath G b0 b3 n03 S03)
    (h12 : HasPath G b1 b2 n12 S12) (h13 : HasPath G b1 b3 n13 S13) (h23 : HasPath G b2 b3 n23 S23)
    (hT : ∀ v, S01 v ∨ S02 v ∨ S03 v ∨ S12 v ∨ S13 v ∨ S23 v → v ∉ T)
    (hd : ∀ v, ¬ (S01 v ∧ S23 v) ∧ ¬ (S02 v ∧ S13 v) ∧ ¬ (S03 v ∧ S12 v))
    (h0 : ∀ v, S01 v ∧ S02 v ∨ S01 v ∧ S03 v ∨ S02 v ∧ S03 v → v = b0)
    (h1 : ∀ v, S01 v ∧ S12 v ∨ S01 v ∧ S13 v ∨ S12 v ∧ S13 v → v = b1)
    (h2 : ∀ v, S02 v ∧ S12 v ∨ S02 v ∧ S23 v ∨ S12 v ∧ S23 v → v = b2)
    (h3 : ∀ v, S03 v ∧ S13 v ∨ S03 v ∧ S23 v ∨ S13 v ∧ S23 v → v = b3)
    (hn : Odd (n01 + n12 + n02) ∧ Odd (n01 + n13 + n03) ∧ Odd (n02 + n23 + n03) ∧ Odd (n12 + n23 + n13)) :
    HasOddK4 G T := by
  refine hasOddK4_of_hasPath ![b0, b1, b2, b3] (six n01 n02 n03 n12 n13 n23) (six S01 S02 S03 S12 S13 S23)
    ?_ ?_ ?_ ?_ ?_
  · obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hb
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h h01
      | exact absurd h.symm h01
      | exact absurd h h02
      | exact absurd h.symm h02
      | exact absurd h h03
      | exact absurd h.symm h03
      | exact absurd h h12
      | exact absurd h.symm h12
      | exact absurd h h13
      | exact absurd h.symm h13
      | exact absurd h h23
      | exact absurd h.symm h23
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | assumption
  · intro i j h v hv
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | exact hT v (.inl hv)
      | exact hT v (.inr (.inl hv))
      | exact hT v (.inr (.inr (.inl hv)))
      | exact hT v (.inr (.inr (.inr (.inl hv))))
      | exact hT v (.inr (.inr (.inr (.inr (.inl hv)))))
      | exact hT v (.inr (.inr (.inr (.inr (.inr hv)))))
  · intro i j i' j' h h' hne v hv hv'
    have d0 : S01 v → S23 v → False := fun h h' => (hd v).1 ⟨h, h'⟩
    have d1 : S02 v → S13 v → False := fun h h' => (hd v).2.1 ⟨h, h'⟩
    have d2 : S03 v → S12 v → False := fun h h' => (hd v).2.2 ⟨h, h'⟩
    have e0a : S01 v → S02 v → v = b0 := fun h h' => h0 v (.inl ⟨h, h'⟩)
    have e0b : S01 v → S03 v → v = b0 := fun h h' => h0 v (.inr (.inl ⟨h, h'⟩))
    have e0c : S02 v → S03 v → v = b0 := fun h h' => h0 v (.inr (.inr ⟨h, h'⟩))
    have e1a : S01 v → S12 v → v = b1 := fun h h' => h1 v (.inl ⟨h, h'⟩)
    have e1b : S01 v → S13 v → v = b1 := fun h h' => h1 v (.inr (.inl ⟨h, h'⟩))
    have e1c : S12 v → S13 v → v = b1 := fun h h' => h1 v (.inr (.inr ⟨h, h'⟩))
    have e2a : S02 v → S12 v → v = b2 := fun h h' => h2 v (.inl ⟨h, h'⟩)
    have e2b : S02 v → S23 v → v = b2 := fun h h' => h2 v (.inr (.inl ⟨h, h'⟩))
    have e2c : S12 v → S23 v → v = b2 := fun h h' => h2 v (.inr (.inr ⟨h, h'⟩))
    have e3a : S03 v → S13 v → v = b3 := fun h h' => h3 v (.inl ⟨h, h'⟩)
    have e3b : S03 v → S23 v → v = b3 := fun h h' => h3 v (.inr (.inl ⟨h, h'⟩))
    have e3c : S13 v → S23 v → v = b3 := fun h h' => h3 v (.inr (.inr ⟨h, h'⟩))
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | skip
    all_goals
      fin_cases i' <;> fin_cases j' <;> first
        | exact absurd h' (by decide)
        | exact absurd rfl hne
        | exact (d0 hv hv').elim
        | exact (d0 hv' hv).elim
        | exact (d1 hv hv').elim
        | exact (d1 hv' hv).elim
        | exact (d2 hv hv').elim
        | exact (d2 hv' hv).elim
        | exact ⟨0, e0a hv hv', by decide, by decide⟩
        | exact ⟨0, e0a hv' hv, by decide, by decide⟩
        | exact ⟨0, e0b hv hv', by decide, by decide⟩
        | exact ⟨0, e0b hv' hv, by decide, by decide⟩
        | exact ⟨0, e0c hv hv', by decide, by decide⟩
        | exact ⟨0, e0c hv' hv, by decide, by decide⟩
        | exact ⟨1, e1a hv hv', by decide, by decide⟩
        | exact ⟨1, e1a hv' hv, by decide, by decide⟩
        | exact ⟨1, e1b hv hv', by decide, by decide⟩
        | exact ⟨1, e1b hv' hv, by decide, by decide⟩
        | exact ⟨1, e1c hv hv', by decide, by decide⟩
        | exact ⟨1, e1c hv' hv, by decide, by decide⟩
        | exact ⟨2, e2a hv hv', by decide, by decide⟩
        | exact ⟨2, e2a hv' hv, by decide, by decide⟩
        | exact ⟨2, e2b hv hv', by decide, by decide⟩
        | exact ⟨2, e2b hv' hv, by decide, by decide⟩
        | exact ⟨2, e2c hv hv', by decide, by decide⟩
        | exact ⟨2, e2c hv' hv, by decide, by decide⟩
        | exact ⟨3, e3a hv hv', by decide, by decide⟩
        | exact ⟨3, e3a hv' hv, by decide, by decide⟩
        | exact ⟨3, e3b hv hv', by decide, by decide⟩
        | exact ⟨3, e3b hv' hv, by decide, by decide⟩
        | exact ⟨3, e3c hv hv', by decide, by decide⟩
        | exact ⟨3, e3c hv' hv, by decide, by decide⟩
  · intro i j l h h'
    obtain ⟨a, b, c, d⟩ := hn
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | skip
    all_goals fin_cases l <;> first | exact absurd h' (by decide) | assumption

/-- **Lemma F (i).** Free mirror rows `r < r'` and free columns `c < c'` give an odd-face `K₄` subdivision. The two
rows and the two closure edges between them form the even cycle, and the two columns are the chords. -/
theorem lemmaF_mirror (hk : Odd k) (T : Finset (Fin k × Fin k)) (r r' c c' : Fin k)
    (hr : r < r') (hm : r.val + r'.val + 1 = k) (hc : c < c')
    (h1 : ∀ x, (r, x) ∉ T ∧ (r', x) ∉ T) (h2 : ∀ y, (y, c) ∉ T ∧ (y, c') ∉ T) :
    HasOddK4 (mob k) T := by
  have hrow : ∀ v : Fin k × Fin k, v.1.val = r.val ∨ v.1.val = r'.val → v ∉ T := by
    rintro ⟨y, x⟩ (h | h)
    · obtain rfl : y = r := Fin.ext h
      exact (h1 x).1
    · obtain rfl : y = r' := Fin.ext h
      exact (h1 x).2
  have hcol : ∀ v : Fin k × Fin k, v.2.val = c.val ∨ v.2.val = c'.val → v ∉ T := by
    rintro ⟨y, x⟩ (h | h)
    · obtain rfl : x = c := Fin.ext h
      exact (h2 y).1
    · obtain rfl : x = c' := Fin.ext h
      exact (h2 y).2
  have hc'k := c'.isLt
  refine hasOddK4_of_six (b0 := (r, c)) (b1 := (r, c')) (b2 := (r', c)) (b3 := (r', c')) ?_
    (hasPath_row r hc.le) (hasPath_col c hr.le) (hasPath_row_clos (by omega) hr.ne' c' c).symm
    (hasPath_row_clos hm hr.ne c' c) (hasPath_col c' hr.le) (hasPath_row r' hc.le) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [Fin.lt_def] at hr hc
  · simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]
    omega
  · intro v hv
    by_cases h : v.1.val = r.val ∨ v.1.val = r'.val
    · exact hrow v h
    · exact hcol v (by omega)
  · intro v
    omega
  iterate 4
    · intro v hv
      rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
      simp only
      omega
  · obtain ⟨m, rfl⟩ := hk
    simp only [Nat.odd_iff]
    omega

/-- **Lemma F (ii).** Free rows `r < r'` and free boundary columns `0` and `k - 1` give an odd-face `K₄`
subdivision. The two columns and the two closure edges at the corners form the even cycle, and the two rows are the
chords. -/
theorem lemmaF_boundary (hk : Odd k) (T : Finset (Fin k × Fin k)) (r r' : Fin k)
    (hr : r < r') (h1 : ∀ x, (r, x) ∉ T ∧ (r', x) ∉ T)
    (h2 : ∀ y c : Fin k, c.val = 0 ∨ c.val + 1 = k → (y, c) ∉ T) :
    HasOddK4 (mob k) T := by
  have hrow : ∀ v : Fin k × Fin k, v.1.val = r.val ∨ v.1.val = r'.val → v ∉ T := by
    rintro ⟨y, x⟩ (h | h)
    · obtain rfl : y = r := Fin.ext h
      exact (h1 x).1
    · obtain rfl : y = r' := Fin.ext h
      exact (h1 x).2
  have hr'k := r'.isLt
  have hr0 := hr
  rw [Fin.lt_def] at hr0
  obtain ⟨c, hc⟩ : ∃ c : Fin k, c.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : Fin k, c'.val + 1 = k := ⟨⟨k - 1, by omega⟩, by simp only; omega⟩
  have hcc : c ≤ c' := by rw [Fin.le_def]; omega
  refine hasOddK4_of_six (b0 := (r, c)) (b1 := (r', c)) (b2 := (r, c')) (b3 := (r', c')) ?_
    (hasPath_col c hr.le) (hasPath_row r hcc) (hasPath_col_clos' (by omega) hc' hc r' r).symm
    (hasPath_col_clos (by omega) hc hc' r' r) (hasPath_row r' hcc) (hasPath_col c' hr.le) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]
    omega
  · intro v hv
    by_cases h : v.1.val = r.val ∨ v.1.val = r'.val
    · exact hrow v h
    · exact h2 v.1 v.2 (by omega)
  · intro v
    omega
  iterate 4
    · intro v hv
      rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
      simp only
      omega
  · obtain ⟨m, rfl⟩ := hk
    simp only [Nat.odd_iff]
    omega

end ErdosSwarm.Erdos530MobiusGrid
