import ErdosSwarm.Erdos530HPerfectPieces

/-!
# Erdős #530 BOUND P9df: almost bipartite graphs are h-perfect (Fonlupt–Uhry)

Paper: `experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU.md` §4 and `MOBTERM_LK24.md`, which
cite the theorem from the literature (Fonlupt–Uhry 1982). The definitions `stab`, `InHStab` and
`HPerfect` are those of `Erdos530HPerfect`.

**Lean-checked here**, for finite graphs, triangles allowed:

* `hPerfect_of_almost_bipartite`: if `G - v` is bipartite for some vertex `v`, then `G` is
  h-perfect.
* `hPerfect_of_transversal`: if `G - T` is bipartite and `v ∈ T`, then `G - (T \ {v})` is h-perfect.
  So deleting all but one vertex of an odd cycle transversal is enough: `τ_nhp ≤ oct - 1` when
  `oct ≥ 1`.

**The proof.** Scale the point to an integer vector `X` with common denominator `N`, and let
`col` be the 2-colouring of `G - v`. We split `X = u + (X - u)`, where `u` will be carried by the
stable sets through `v` and `X - u` by the others. The conditions on `u` are `0 ≤ u ≤ X`, `u = 0` on
the neighbours of `v`, and `u a + u b ≤ X v` and `(X - u) a + (X - u) b ≤ N - X v` on the edges of
`G - v`. With `p = u` on one class and `p = X v - u` on the other, they are difference constraints,
and we take for `p` the least upper bound value they imply (`PotBound`, a shortest-path distance).
The lower bounds on `p` are the invariant `PotSpec`; the odd-cycle rows enter only
through odd closed walks at `v` (`le_slack_of_odd`: such a walk has total edge slack at least `N`).
Then `mem_stab_of_arcs` puts both halves in the stable-set polytope of `G` itself, on circles of length
`X v` and `N - X v`.

**Not Lean-checked here:** that the routed Möbius hosts have an odd cycle transversal of `k`
vertices, and hence that `τ_nhp = k - 1` for them, which is still on paper (`MOBTERM_TAU9.md` §3);
series-parallel graphs. This formalises a known theorem; no bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

/-- The total slack `∑ (N - X i - X j)` of the edge rows along a walk. -/
def slack {G : SimpleGraph V} (X : V → ℤ) (N : ℤ) {a b : V} (p : G.Walk a b) : ℤ :=
  (p.darts.map fun d => N - X d.fst - X d.snd).sum

lemma slack_cons {G : SimpleGraph V} (X : V → ℤ) (N : ℤ) {a b c : V} (h : G.Adj a b)
    (p : G.Walk b c) : slack X N (.cons h p) = N - X a - X b + slack X N p := by
  simp [slack]

lemma slack_append {G : SimpleGraph V} (X : V → ℤ) (N : ℤ) {a b c : V} (p : G.Walk a b)
    (q : G.Walk b c) : slack X N (p.append q) = slack X N p + slack X N q := by
  simp [slack, Walk.darts_append]

lemma slack_nonneg {G : SimpleGraph V} {X : V → ℤ} {N : ℤ}
    (hX : ∀ a b, G.Adj a b → X a + X b ≤ N) {a b : V} (p : G.Walk a b) : 0 ≤ slack X N p := by
  induction p with
  | nil => simp [slack]
  | cons h p ih =>
    have := hX _ _ h
    rw [slack_cons]
    linarith

lemma slack_eq {G : SimpleGraph V} (X : V → ℤ) (N : ℤ) {a b : V} (p : G.Walk a b) :
    slack X N p = N * p.length - 2 * (p.support.tail.map X).sum - X a + X b := by
  induction p with
  | nil => simp [slack]
  | cons h p ih =>
    rw [slack_cons, ih, Walk.support_cons, List.tail_cons, ← Walk.cons_tail_support p,
      List.map_cons, List.sum_cons, Walk.length_cons, List.tail_cons]
    push_cast
    ring

/-- A closed walk `cons h₀ q` in which `q` repeats a vertex splits into two shorter closed walks;
lengths and slacks add up. -/
lemma exists_split {G : SimpleGraph V} (X : V → ℤ) (N : ℤ) {s u : V} (h₀ : G.Adj u s)
    (q : G.Walk s u) (hq : ¬ q.IsPath) :
    ∃ (x : V) (C : G.Walk x x) (A : G.Walk u u), 0 < C.length ∧ 0 < A.length ∧
      C.length + A.length = (Walk.cons h₀ q).length ∧
      slack X N C + slack X N A = slack X N (Walk.cons h₀ q) := by
  classical
  rw [Walk.isPath_def, List.nodup_iff_count_le_one] at hq
  push Not at hq
  obtain ⟨x, hx⟩ := hq
  have hxq : x ∈ q.support := List.count_pos_iff.mp (by omega)
  have hspec := q.take_spec hxq
  have hcountT : (q.takeUntil x hxq).support.count x = 1 :=
    q.count_support_takeUntil_eq_one hxq
  have hcount : q.support.count x =
      (q.takeUntil x hxq).support.count x + (q.dropUntil x hxq).support.tail.count x := by
    conv_lhs => rw [← hspec]
    rw [Walk.support_append, List.count_append]
  have hD : x ∈ (q.dropUntil x hxq).support.tail := List.count_pos_iff.mp (by omega)
  generalize q.takeUntil x hxq = T at hspec
  generalize q.dropUntil x hxq = D at hD hspec
  subst hspec
  cases D with
  | nil => simp at hD
  | cons h r =>
    simp only [Walk.support_cons, List.tail_cons] at hD
    have hr := r.take_spec hD
    generalize r.takeUntil x hD = r₁ at hr
    generalize r.dropUntil x hD = r₂ at hr
    subst hr
    refine ⟨x, .cons h r₁, .cons h₀ (T.append r₂), by simp, by simp, ?_, ?_⟩
    · simp only [Walk.length_cons, Walk.length_append]
      omega
    · simp only [slack_cons, slack_append]
      ring

/-- The odd-cycle rows and the edge rows give every odd closed walk slack at least `N`. -/
lemma le_slack_of_odd {G : SimpleGraph V} {X : V → ℤ} {N : ℤ}
    (hX : ∀ a b, G.Adj a b → X a + X b ≤ N)
    (hC : ∀ (a : V) (c : G.Walk a a), c.IsCycle → Odd c.length → N ≤ slack X N c) :
    ∀ (n : ℕ) {u : V} (w : G.Walk u u), w.length = n → Odd n → N ≤ slack X N w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u w hw hodd
  cases w with
  | nil =>
    simp only [Walk.length_nil] at hw
    subst hw
    simp at hodd
  | cons h₀ q =>
    by_cases hq : q.IsPath
    · refine hC u _ ?_ (hw ▸ hodd)
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨by simpa using hq, ?_⟩
      simp only [Walk.length_cons] at hw ⊢
      rcases Nat.lt_or_ge q.length 2 with hlt | hge
      · interval_cases hq0 : q.length
        · exact absurd (Walk.eq_of_length_eq_zero hq0 ▸ h₀) (G.loopless.irrefl _)
        · subst hw
          exact absurd hodd (by decide)
      · omega
    · obtain ⟨x, C, A, hC', hA', hsum, hsl⟩ := exists_split X N h₀ q hq
      rw [hw] at hsum
      have c0 := slack_nonneg hX C
      have a0 := slack_nonneg hX A
      rcases Nat.even_or_odd C.length with he | ho
      · have hAo : Odd A.length := by
          rcases he with ⟨a, ha⟩
          rcases hodd with ⟨b, hb⟩
          exact ⟨b - a, by omega⟩
        have := ih A.length (by omega) A rfl hAo
        linarith
      · have := ih C.length (by omega) C rfl ho
        linarith

/-- The upper bounds on the potential `p` that the difference constraints
`p a ≤ p b ≤ p a + (N - X a - X b)` (`a` in the class `true`, `b` in the class `false`, `a ~ b`)
derive from the bounds at single vertices. -/
inductive PotBound (G : SimpleGraph V) (v : V) (col : V → Bool) (X : V → ℤ) (N : ℤ) : V → ℤ → Prop
  | self {a} : a ≠ v → col a = true → PotBound G v col X N a (X a)
  | top {a} : a ≠ v → PotBound G v col X N a (X v)
  | zero {a} : G.Adj v a → col a = true → PotBound G v col X N a 0
  | compl {b} : b ≠ v → col b = false → PotBound G v col X N b (N - X b)
  | up {a b r} : G.Adj a b → b ≠ v → col a = true → col b = false → PotBound G v col X N a r →
      PotBound G v col X N b (r + (N - X a - X b))
  | down {a b r} : G.Adj b a → a ≠ v → col a = true → col b = false → PotBound G v col X N b r →
      PotBound G v col X N a r

/-- What every derived upper bound satisfies. The last alternative records the walk from `v` along
which the bound was derived. -/
def PotSpec (G : SimpleGraph V) (v : V) (X : V → ℤ) (N : ℤ) (w : V) (r : ℤ) : Bool → Prop
  | true => 0 ≤ r ∧ X v - N + X w ≤ r ∧ (X w ≤ r ∨ X v ≤ r ∨
      ∃ q : G.Walk v w, Odd q.length ∧ slack X N q = 2 * r + N - X v - X w)
  | false => 0 ≤ r ∧ X v - X w ≤ r ∧ (N - X w ≤ r ∨ X v ≤ r ∨
      ∃ q : G.Walk v w, Even q.length ∧ slack X N q = 2 * r - X v + X w)

lemma PotBound.inv {G : SimpleGraph V} {v : V} {col : V → Bool} {X : V → ℤ} {N : ℤ}
    (h0 : ∀ a, 0 ≤ X a) (h1 : ∀ a, X a ≤ N) (hX : ∀ a b, G.Adj a b → X a + X b ≤ N)
    {w : V} {r : ℤ} (h : PotBound G v col X N w r) : PotSpec G v X N w r (col w) := by
  have hv0 := h0 v
  have hv1 := h1 v
  induction h with
  | @self a _ hc =>
    rw [hc]
    exact ⟨h0 a, by linarith, .inl le_rfl⟩
  | @top a _ =>
    have := h0 a
    have := h1 a
    cases col a
    · exact ⟨hv0, by linarith, .inr (.inl le_rfl)⟩
    · exact ⟨hv0, by linarith, .inr (.inl le_rfl)⟩
  | @zero a h hc =>
    have := hX _ _ h
    rw [hc]
    refine ⟨le_rfl, by linarith, .inr (.inr ⟨.cons h .nil, by simp, ?_⟩)⟩
    rw [slack_cons]
    simp [slack]
  | @compl b _ hc =>
    have := h1 b
    rw [hc]
    exact ⟨by linarith, by linarith, .inl le_rfl⟩
  | @up a b r h _ ha hb _ ih =>
    have e := hX _ _ h
    rw [ha] at ih
    rw [hb]
    obtain ⟨i0, i1, i2⟩ := ih
    refine ⟨by linarith, by linarith, ?_⟩
    rcases i2 with i | i | ⟨q, hq, hs⟩
    · exact .inl (by linarith)
    · exact .inr (.inl (by linarith))
    · refine .inr (.inr ⟨q.append (.cons h .nil), by simpa using hq.add_one, ?_⟩)
      rw [slack_append, slack_cons, hs]
      simp only [slack, Walk.darts_nil, List.map_nil, List.sum_nil]
      ring
  | @down a b r h _ ha hb _ ih =>
    have e := hX _ _ h
    rw [hb] at ih
    rw [ha]
    obtain ⟨i0, i1, i2⟩ := ih
    refine ⟨i0, by linarith, ?_⟩
    rcases i2 with i | i | ⟨q, hq, hs⟩
    · exact .inl (by linarith)
    · exact .inr (.inl i)
    · refine .inr (.inr ⟨q.append (.cons h .nil), by simpa using hq.add_one, ?_⟩)
      rw [slack_append, slack_cons, hs]
      simp only [slack, Walk.darts_nil, List.map_nil, List.sum_nil]
      ring

/-- **The splitting function.** `u` is the part of `X` carried by the stable sets through `v`. -/
lemma exists_splitting {G : SimpleGraph V} {v : V} {col : V → Bool}
    (hcol : ∀ a b, a ≠ v → b ≠ v → G.Adj a b → col a ≠ col b) {X : V → ℤ} {N : ℤ}
    (h0 : ∀ a, 0 ≤ X a) (h1 : ∀ a, X a ≤ N) (hX : ∀ a b, G.Adj a b → X a + X b ≤ N)
    (hC : ∀ (a : V) (c : G.Walk a a), Odd c.length → N ≤ slack X N c) :
    ∃ u : V → ℤ, (∀ a, a ≠ v → 0 ≤ u a ∧ u a ≤ X a ∧ u a ≤ X v ∧ X a - u a ≤ N - X v) ∧
      (∀ a, G.Adj v a → u a = 0) ∧
      ∀ a b, a ≠ v → b ≠ v → G.Adj a b →
        u a + u b ≤ X v ∧ X a - u a + (X b - u b) ≤ N - X v := by
  set P : V → Set ℤ := fun a => {r | PotBound G v col X N a r} with hP
  have bdd : ∀ a, BddBelow (P a) := fun a => ⟨0, fun r hr => by
    have := PotBound.inv h0 h1 hX hr
    cases h : col a <;> rw [h] at this <;> exact this.1⟩
  have mem : ∀ a, a ≠ v → PotBound G v col X N a (sInf (P a)) := fun a ha =>
    Int.csInf_mem ⟨X v, PotBound.top ha⟩ (bdd a)
  have le : ∀ a r, PotBound G v col X N a r → sInf (P a) ≤ r := fun a r h => csInf_le (bdd a) h
  have edge : ∀ a b, a ≠ v → b ≠ v → G.Adj a b → col a = true → col b = false →
      sInf (P a) ≤ sInf (P b) ∧ sInf (P b) ≤ sInf (P a) + (N - X a - X b) :=
    fun a b ha hb h ca cb =>
      ⟨le _ _ (.down h.symm ha ca cb (mem b hb)), le _ _ (.up h hb ca cb (mem a ha))⟩
  refine ⟨fun a => if col a then sInf (P a) else X v - sInf (P a), ?_, ?_, ?_⟩
  · intro a ha
    have i := PotBound.inv h0 h1 hX (mem a ha)
    have t := le _ _ (.top ha)
    cases h : col a <;> rw [h] at i <;> obtain ⟨i0, i1, -⟩ := i
    · have := le _ _ (.compl ha h)
      simp only [h, Bool.false_eq_true, if_false]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have := le _ _ (.self ha h)
      simp only [h, if_true]
      exact ⟨i0, this, t, by linarith⟩
  · intro a h
    have ha : a ≠ v := h.ne'
    have i := PotBound.inv h0 h1 hX (mem a ha)
    have t := le _ _ (.top ha)
    cases hc : col a <;> rw [hc] at i <;> obtain ⟨i0, i1, i2⟩ := i
    · simp only [hc, Bool.false_eq_true, if_false]
      have e := hX _ _ h
      rcases i2 with i | i | ⟨q, hq, hs⟩
      · linarith
      · linarith
      · -- close the walk through `v`
        have := hC v (.cons h q.reverse) (by simpa using hq.add_one)
        have hr : slack X N q.reverse = slack X N q := by
          simp only [slack, Walk.darts_reverse, List.map_reverse, List.sum_reverse, List.map_map]
          congr 1
          refine List.map_congr_left fun d _ => ?_
          simp only [Function.comp, Dart.symm]
          simp
          ring
        rw [slack_cons, hr, hs] at this
        linarith
    · have := le _ _ (.zero h hc)
      simp only [hc, if_true]
      linarith
  · intro a b ha hb h
    have hne := hcol a b ha hb h
    cases ca : col a <;> cases cb : col b
    · simp [ca, cb] at hne
    · obtain ⟨e1, e2⟩ := edge b a hb ha h.symm cb ca
      simp only [ca, cb, Bool.false_eq_true, if_false, if_true]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨e1, e2⟩ := edge a b ha hb h ca cb
      simp only [ca, cb, Bool.false_eq_true, if_false, if_true]
      exact ⟨by linarith, by linarith⟩
    · simp [ca, cb] at hne

/-- **Fonlupt–Uhry**: a finite graph that is bipartite after deleting one vertex is h-perfect. -/
theorem hPerfect_of_almost_bipartite [Finite V] {G : SimpleGraph V} (v : V)
    (c : (G.induce {u | u ≠ v}).Coloring Bool) : HPerfect G := by
  classical
  intro x hx
  obtain ⟨N, hN, X, hXx⟩ := exists_common_den x
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have h0 : ∀ a, 0 ≤ X a := fun a => by
    have := mul_nonneg hN'.le (hx.nonneg a)
    rw [hXx] at this
    exact_mod_cast this
  have h1 : ∀ a, X a ≤ N := fun a => by
    have h : x a ≤ 1 := by simpa using hx.clique {a} (by simp)
    have := mul_le_mul_of_nonneg_left h hN'.le
    rw [hXx, mul_one] at this
    exact_mod_cast this
  have hX : ∀ a b, G.Adj a b → X a + X b ≤ N := fun a b h => by
    have := mul_le_mul_of_nonneg_left (hx.edge a b h) hN'.le
    rw [mul_add, hXx, hXx, mul_one] at this
    exact_mod_cast this
  have hC : ∀ (a : V) (w : G.Walk a a), Odd w.length → N ≤ slack X N w := by
    refine fun a w hw => le_slack_of_odd hX (fun a w hw ho => ?_) _ w rfl hw
    have h := mul_le_mul_of_nonneg_left (hx.cycle a w hw ho) hN'.le
    have e : ∀ l : List V, (N : ℚ) * (l.map x).sum = ((l.map X).sum : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons b l ih => simp [mul_add, hXx, ih]
    rw [e] at h
    rw [slack_eq]
    have h' : 2 * (((w.support.tail.map X).sum : ℤ) : ℚ) ≤ N * w.length - N := by linarith
    have h2 : 2 * (w.support.tail.map X).sum ≤ N * w.length - N := by exact_mod_cast h'
    linarith
  set col : V → Bool := fun a => if h : a = v then false else c ⟨a, h⟩ with hcoldef
  have hcol : ∀ a b, a ≠ v → b ≠ v → G.Adj a b → col a ≠ col b := by
    intro a b ha hb h
    simp only [hcoldef, dif_neg ha, dif_neg hb]
    exact c.valid (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) h
  obtain ⟨u, hu, huN, huE⟩ := exists_splitting hcol h0 h1 hX hC
  -- a function on `V - v`, extended by `t` at `v`, whose arcs fit on a circle of length `M`
  have arcs : ∀ (M t : ℤ) (m : V → ℤ) (y : V → ℚ), 0 < M → (t = 0 ∨ t = M) → m v = t →
      (∀ a, a ≠ v → 0 ≤ m a ∧ m a ≤ M) → (∀ a, G.Adj v a → t + m a ≤ M) →
      (∀ a b, a ≠ v → b ≠ v → G.Adj a b → m a + m b ≤ M) → (∀ a, (M : ℚ) * y a = m a) →
      y ∈ stab G := by
    intro M t m y hM ht hv hm hmv hmE hy
    have b0 : ∀ a, 0 ≤ m a ∧ m a ≤ M := fun a => by
      by_cases ha : a = v
      · subst ha
        rcases ht with rfl | rfl <;> constructor <;> linarith
      · exact hm a ha
    set s : V → ℤ := fun a => if a = v then 0 else if col a then M - m a else 0 with hs
    -- an arc at `v` and an arc at a neighbour
    have star : ∀ a, G.Adj v a → ∃ t', s a ≡ s v + t' [ZMOD M] ∧ m v ≤ t' ∧ t' + m a ≤ M := by
      intro a h
      have ha : a ≠ v := h.ne'
      have h3 := hmv a h
      have h4 := (b0 a).1
      simp only [hs, if_neg ha, if_true, zero_add, hv]
      rcases ht with rfl | rfl
      · cases col a
        · exact ⟨0, by simp, le_rfl, by linarith⟩
        · exact ⟨M - m a, by simp, by linarith, by linarith⟩
      · have h5 : m a = 0 := by linarith
        refine ⟨t, ?_, le_rfl, by linarith⟩
        rw [h5]
        cases col a
        · simp [Int.ModEq]
        · simp
    refine mem_stab_of_arcs hM m s (fun a => (b0 a).1) (fun a => (b0 a).2) hy fun a b h => ?_
    by_cases ha : a = v
    · subst ha
      exact .inl (star b h)
    by_cases hb : b = v
    · subst hb
      exact .inr (star a h.symm)
    have hc := hcol a b ha hb h
    have h3 := hmE a b ha hb h
    simp only [hs, if_neg ha, if_neg hb]
    cases ca : col a <;> cases cb : col b
    · simp [ca, cb] at hc
    · exact .inl ⟨M - m b, by simp, by linarith, by linarith⟩
    · exact .inr ⟨M - m a, by simp, by linarith, by linarith⟩
    · simp [ca, cb] at hc
  -- the two halves
  set U : V → ℤ := fun a => if a = v then X v else u a with hU
  have Uv : U v = X v := by simp [hU]
  have Ua : ∀ a, a ≠ v → U a = u a := fun a ha => by simp [hU, ha]
  have hy : 0 < X v → (fun a => (U a : ℚ) / X v) ∈ stab G := fun hl => by
    have hl' : (X v : ℚ) ≠ 0 := by exact_mod_cast hl.ne'
    refine arcs (X v) (X v) U _ hl (.inr rfl) Uv (fun a ha => ?_) (fun a h => ?_)
      (fun a b ha hb h => ?_) fun a => mul_div_cancel₀ _ hl'
    · rw [Ua a ha]
      exact ⟨(hu a ha).1, (hu a ha).2.2.1⟩
    · rw [Ua a h.ne', huN a h, add_zero]
    · rw [Ua a ha, Ua b hb]
      exact (huE a b ha hb h).1
  have hz : 0 < N - X v → (fun a => ((X a - U a : ℤ) : ℚ) / (N - X v : ℤ)) ∈ stab G := fun hl => by
    have hl' : ((N - X v : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hl.ne'
    refine arcs (N - X v) 0 (fun a => X a - U a) _ hl (.inl rfl) (by simp [Uv]) (fun a ha => ?_)
      (fun a h => ?_) (fun a b ha hb h => ?_) fun a => mul_div_cancel₀ _ hl'
    · simp only [Ua a ha]
      exact ⟨by linarith [(hu a ha).2.1], (hu a ha).2.2.2⟩
    · simp only [Ua a h.ne', huN a h]
      linarith [hX _ _ h]
    · simp only [Ua a ha, Ua b hb]
      exact (huE a b ha hb h).2
  have xe : ∀ a, x a = X a / N := fun a => by
    rw [← hXx, mul_div_cancel_left₀ _ hN'.ne']
  rcases (h0 v).eq_or_lt with hl | hl
  · -- `x v = 0`: the first half is empty
    have := hz (by linarith)
    convert this using 1
    ext a
    have : U a = 0 := by
      by_cases ha : a = v
      · rw [ha, Uv, ← hl]
      · rw [Ua a ha]
        linarith [(hu a ha).1, (hu a ha).2.2.1]
    simp [xe, this, ← hl]
  rcases (h1 v).eq_or_lt with hr | hr
  · -- `x v = 1`: the second half is empty
    convert hy hl using 1
    ext a
    have : U a = X a := by
      by_cases ha : a = v
      · rw [ha, Uv]
      · rw [Ua a ha]
        linarith [(hu a ha).2.1, (hu a ha).2.2.2]
    rw [xe, this, hr]
  have hl' : (0 : ℚ) < X v := by exact_mod_cast hl
  have hr' : (0 : ℚ) < (N - X v : ℤ) := by exact_mod_cast (by linarith : 0 < N - X v)
  have key := (convex_convexHull ℚ _ : Convex ℚ (stab G)) (hy hl) (hz (by linarith))
    (div_nonneg hl'.le hN'.le) (div_nonneg hr'.le hN'.le)
    (by rw [← add_div, div_eq_one_iff_eq hN'.ne']; push_cast; ring)
  have e : x = ((X v : ℚ) / N) • (fun a => (U a : ℚ) / X v) +
      (((N - X v : ℤ) : ℚ) / N) • fun a => ((X a - U a : ℤ) : ℚ) / (N - X v : ℤ) := by
    ext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [xe, div_mul_div_comm, div_mul_div_comm, mul_comm (N : ℚ), mul_comm (N : ℚ),
      mul_div_mul_left _ _ hl'.ne', mul_div_mul_left _ _ hr'.ne', ← add_div]
    push_cast
    ring
  rw [e]
  exact key

/-- Deleting all but one vertex of an odd cycle transversal gives an h-perfect graph. -/
theorem hPerfect_of_transversal [Finite V] {G : SimpleGraph V} (T : Set V) {v : V}
    (_hv : v ∈ T) (c : (G.induce {u | u ∉ T}).Coloring Bool) :
    HPerfect (G.induce {u | u ∉ T \ {v}}) :=
  hPerfect_of_almost_bipartite ⟨v, fun h => h.2 rfl⟩
    (Coloring.mk (fun u => c ⟨u.1.1, fun h => u.1.2 ⟨h, fun e => u.2 (Subtype.ext e)⟩⟩)
      fun {a b} h => c.valid (v := ⟨a.1.1, _⟩) (w := ⟨b.1.1, _⟩) h)

end ErdosSwarm.Erdos530HPerfect
