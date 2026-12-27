import ErdosSwarm.Erdos530HPerfectPieces
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Erdős #530 BOUND P9dj: a parity functional with `|L(C)| ≤ 1` on cycles gives h-perfection

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/THREE_SUMS.md`, Appendix, and
`TWO_SUMS.md` §6 (Lemma A). The definitions `stab`, `InHStab` and `HPerfect` are those of
`Erdos530HPerfect`.

**Lean-checked here**, for a finite graph `G` and functions on ordered pairs of vertices:

* `exists_potential`: if the weights of every edge's two directions add up to at least `0`, and
  every cycle has weight at least `0`, then some `φ` satisfies `φ v - φ u ≤ w u v` on all edges.
* `hPerfect_of_odd_offsets`: if `n` is antisymmetric and odd on edges, with `|∑ n| ≤ 1` around every
  cycle, then `G` is h-perfect.
* `hPerfect_of_parity_functional`: the same if `k` is antisymmetric and its sum around every cycle
  has the parity of the cycle's length. This is the paper's Lemma A, with the functional `L` given
  as `walkSum k`. On paper, every `L` has this form: let `k` be `0` on a spanning forest and `L` of
  the fundamental cycle on every other edge.

**The proof.** Cutting cycles and back-and-forth steps out of a walk leaves a path
(`exists_isPath_sub_mem`). So the least weight of a path ending at `v` is a potential `φ`. For a
point `x` satisfying the rows, use the weights `n u v + 1 - x u - x v`: an even cycle has `∑ n = 0`,
and on an odd cycle the odd-cycle row gives `∑ (1 - x u - x v) ≥ 1`. The arcs of length `x v`
centred at `φ v / 2` on a circle of length `1` are then disjoint for adjacent vertices, and
`mem_stab_of_arcs` applies. For the last theorem, the same cutting modulo `2` gives `b` with
`k u v + b v - b u` odd.

**Not Lean-checked:** the other steps of TWO_SUMS and THREE_SUMS (the lift, the embedding in the
plane and the winding numbers), so neither note's theorem. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V R : Type*} {G : SimpleGraph V}

/-- The sum of `n` over the directed edges of a walk. -/
def walkSum [AddMonoid R] (n : V → V → R) {u v : V} (p : G.Walk u v) : R :=
  (p.darts.map fun d => n d.fst d.snd).sum

@[simp] lemma walkSum_nil [AddMonoid R] (n : V → V → R) (u : V) :
    walkSum n (Walk.nil : G.Walk u u) = 0 := by simp [walkSum]

@[simp] lemma walkSum_cons [AddMonoid R] (n : V → V → R) {u v w : V} (h : G.Adj u v)
    (p : G.Walk v w) : walkSum n (.cons h p) = n u v + walkSum n p := by simp [walkSum]

lemma walkSum_append [AddMonoid R] (n : V → V → R) {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) : walkSum n (p.append q) = walkSum n p + walkSum n q := by
  simp [walkSum, Walk.darts_append]

lemma walkSum_reverse [AddCommGroup R] (n : V → V → R) (hn : ∀ u v, G.Adj u v → n v u = -n u v)
    {u v : V} (p : G.Walk u v) : walkSum n p.reverse = -walkSum n p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, walkSum_append, ih, walkSum_cons, walkSum_cons, walkSum_nil, hn _ _ h]
    abel

/-- A path from `v` to `u` that uses the edge `uv` is that edge. -/
lemma walkSum_of_mem_edges [AddMonoid R] (n : V → V → R) {u v : V} (p : G.Walk v u)
    (hp : p.IsPath) (h : s(u, v) ∈ p.edges) : walkSum n p = n v u := by
  cases p with
  | nil => simp at h
  | @cons _ x _ h' q =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with h | h
    · obtain rfl : u = x := by
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨h, -⟩
        · rfl
        · exact h
      obtain rfl := Walk.eq_nil_iff_nil.2 (Walk.isPath_iff_nil.1 hp.1)
      simp
    · exact absurd (q.snd_mem_support_of_mem_edges h) hp.2

/-- **Cutting a walk down to a path** changes its sum by an element of `S`, if `S` contains the sums
of all cycles and of all back-and-forth steps. -/
lemma exists_isPath_sub_mem [AddCommGroup R] (S : AddSubmonoid R) (n : V → V → R)
    (h2 : ∀ u v, G.Adj u v → n u v + n v u ∈ S)
    (hc : ∀ v (c : G.Walk v v), c.IsCycle → walkSum n c ∈ S) {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ walkSum n p - walkSum n q ∈ S := by
  classical
  induction p with
  | nil => exact ⟨.nil, .nil, by simp⟩
  | @cons u w v h p ih =>
    obtain ⟨q, hq, hs⟩ := ih
    by_cases hu : u ∈ q.support
    · refine ⟨q.dropUntil u hu, hq.dropUntil hu, ?_⟩
      have e := congrArg (walkSum n) (q.take_spec hu)
      rw [walkSum_append] at e
      have key : n u w + walkSum n (q.takeUntil u hu) ∈ S := by
        by_cases he : s(u, w) ∈ (q.takeUntil u hu).edges
        · rw [walkSum_of_mem_edges n _ (hq.takeUntil hu) he]
          exact h2 _ _ h
        · rw [← walkSum_cons n h]
          exact hc _ _ ((Walk.cons_isCycle_iff _ _).2 ⟨hq.takeUntil hu, he⟩)
      have := S.add_mem hs key
      rw [← e] at this
      rw [walkSum_cons]
      convert this using 1
      abel
    · refine ⟨.cons h q, (Walk.cons_isPath_iff _ _).2 ⟨hq, hu⟩, ?_⟩
      rw [walkSum_cons, walkSum_cons, add_sub_add_left_eq_sub]
      exact hs

/-- **Potentials**: difference constraints on the edges of a finite graph have a solution if no
cycle and no back-and-forth step has negative weight. -/
theorem exists_potential [Finite V] (w : V → V → ℚ)
    (h2 : ∀ u v, G.Adj u v → 0 ≤ w u v + w v u)
    (hc : ∀ v (c : G.Walk v v), c.IsCycle → 0 ≤ walkSum w c) :
    ∃ φ : V → ℚ, ∀ u v, G.Adj u v → φ v - φ u ≤ w u v := by
  classical
  cases nonempty_fintype V
  have hmin : ∀ v, ∃ q : Σ a, G.Path a v, ∀ r : Σ a, G.Path a v,
      walkSum w q.2.1 ≤ walkSum w r.2.1 := fun v =>
    haveI : Nonempty (Σ a, G.Path a v) := ⟨⟨v, Path.nil⟩⟩
    Finite.exists_min fun q : Σ a, G.Path a v => walkSum w q.2.1
  choose q hq using hmin
  refine ⟨fun v => walkSum w (q v).2.1, fun u v h => ?_⟩
  obtain ⟨r, hr, hs⟩ := exists_isPath_sub_mem (AddSubmonoid.nonneg ℚ) w h2 hc
    ((q u).2.1.append (.cons h .nil))
  have h1 := hq v ⟨_, r, hr⟩
  rw [AddSubmonoid.mem_nonneg, walkSum_append, walkSum_cons, walkSum_nil] at hs
  dsimp only at h1 ⊢
  linarith

/-- The slacks of the edge rows along a walk. -/
lemma walkSum_slack (n : V → V → ℤ) (x : V → ℚ) {u v : V} (p : G.Walk u v) :
    walkSum (fun a b => (n a b : ℚ) + 1 - x a - x b) p =
      (walkSum n p : ℤ) + p.length - 2 * (p.support.tail.map x).sum + x v - x u := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    rw [walkSum_cons, walkSum_cons, ih, Walk.support_cons, List.tail_cons, ← Walk.cons_tail_support,
      List.map_cons, List.sum_cons, Walk.length_cons, List.tail_cons]
    push_cast
    ring

/-- Odd steps add up to the parity of the length. -/
lemma walkSum_parity (n : V → V → ℤ) (hodd : ∀ u v, G.Adj u v → Odd (n u v)) {u v : V}
    (p : G.Walk u v) : (walkSum n p - p.length) % 2 = 0 := by
  induction p with
  | nil => simp
  | cons h p ih =>
    obtain ⟨j, hj⟩ := hodd _ _ h
    rw [walkSum_cons, Walk.length_cons]
    push_cast
    omega

/-- **Odd offsets**: if `n` is antisymmetric and odd on the edges of a finite graph and `|∑ n| ≤ 1`
around every cycle, then the graph is h-perfect. -/
theorem hPerfect_of_odd_offsets [Finite V] (n : V → V → ℤ)
    (hanti : ∀ u v, G.Adj u v → n v u = -n u v) (hodd : ∀ u v, G.Adj u v → Odd (n u v))
    (hc : ∀ v (c : G.Walk v v), c.IsCycle → |walkSum n c| ≤ 1) : HPerfect G := by
  intro x hx
  obtain ⟨φ, hφ⟩ := exists_potential (G := G) (fun a b => (n a b : ℚ) + 1 - x a - x b)
    (fun u v h => by
      have := hx.edge u v h
      rw [hanti u v h]
      push_cast
      linarith)
    (fun v c hcyc => by
      rw [walkSum_slack]
      have hp := walkSum_parity n hodd c
      have hb := abs_le.1 (hc v c hcyc)
      rcases Nat.even_or_odd c.length with he | ho
      · have h0 : walkSum n c = 0 := by
          obtain ⟨j, hj⟩ := he
          omega
        have := two_mul_sum_tail_le hx.edge c
        rw [h0]
        push_cast
        linarith
      · have := hx.cycle v c hcyc ho
        have hb' : (-1 : ℚ) ≤ walkSum n c := by exact_mod_cast hb.1
        linarith)
  obtain ⟨N, hN, m, hm⟩ := exists_common_den (V := V ⊕ V)
    (Sum.elim (fun v => φ v / 2) fun v => x v / 2)
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have ha : ∀ v, (N : ℚ) * φ v = 2 * m (.inl v) := fun v => by
    have := hm (.inl v)
    simp only [Sum.elim_inl] at this
    linarith
  have hb : ∀ v, (N : ℚ) * x v = 2 * m (.inr v) := fun v => by
    have := hm (.inr v)
    simp only [Sum.elim_inr] at this
    linarith
  refine mem_stab_of_arcs hN (fun v => 2 * m (.inr v)) (fun v => m (.inl v) - m (.inr v))
    (fun v => ?_) (fun v => ?_) (fun v => by rw [hb]; push_cast; rfl) fun u v h => .inl ?_
  · have := mul_nonneg hN'.le (hx.nonneg v)
    rw [hb] at this
    exact_mod_cast this
  · have h1 : x v ≤ 1 := by simpa using hx.clique {v} (by simp)
    have := mul_le_mul_of_nonneg_left h1 hN'.le
    rw [hb, mul_one] at this
    exact_mod_cast this
  · obtain ⟨j, hj⟩ := hodd u v h
    have h1 := mul_le_mul_of_nonneg_left (hφ u v h) hN'.le
    have h2 := mul_le_mul_of_nonneg_left (hφ v u h.symm) hN'.le
    rw [hanti u v h] at h2
    rw [hj] at h1 h2
    push_cast at h1 h2
    simp only [mul_sub, mul_add, mul_neg, mul_one, ha, hb] at h1 h2
    refine ⟨m (.inl v) - m (.inr v) - (m (.inl u) - m (.inr u)) - N * j, ?_, ?_, ?_⟩
    · refine Int.modEq_iff_dvd.2 ⟨-j, by ring⟩
    · have : (2 * m (.inr u) : ℚ) ≤
          m (.inl v) - m (.inr v) - (m (.inl u) - m (.inr u)) - N * j := by linarith
      exact_mod_cast this
    · have : (m (.inl v) - m (.inr v) - (m (.inl u) - m (.inr u)) - N * j + 2 * m (.inr v) : ℚ)
          ≤ N := by linarith
      exact_mod_cast this

/-- A coboundary does not change the sum around a closed walk. -/
lemma walkSum_add_coboundary (k : V → V → ℤ) (b : V → ℤ) {u v : V} (p : G.Walk u v) :
    walkSum (fun a c => k a c + b c - b a) p = walkSum k p + b v - b u := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkSum_cons, walkSum_cons, ih]
    ring

/-- The sum of `k + 1` modulo `2`. -/
lemma walkSum_zmod (k : V → V → ℤ) {u v : V} (p : G.Walk u v) :
    walkSum (fun a c => ((k a c + 1 : ℤ) : ZMod 2)) p =
      ((walkSum k p + p.length : ℤ) : ZMod 2) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkSum_cons, walkSum_cons, ih, Walk.length_cons]
    push_cast
    ring

/-- **Lemma A of TWO_SUMS and THREE_SUMS**: if `k` is antisymmetric on the edges of a finite graph,
and its sum around every cycle has the parity of the cycle's length and absolute value at most `1`,
then the graph is h-perfect. -/
theorem hPerfect_of_parity_functional [Finite V] (k : V → V → ℤ)
    (hanti : ∀ u v, G.Adj u v → k v u = -k u v)
    (hpar : ∀ v (c : G.Walk v v), c.IsCycle → (walkSum k c - c.length) % 2 = 0)
    (hc : ∀ v (c : G.Walk v v), c.IsCycle → |walkSum k c| ≤ 1) : HPerfect G := by
  set f : V → V → ZMod 2 := fun a c => ((k a c + 1 : ℤ) : ZMod 2) with hf
  have hfa : ∀ u v, G.Adj u v → f v u = -f u v := fun u v h => by
    rw [eq_neg_iff_add_eq_zero]
    simp only [hf]
    rw [hanti u v h, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨1, by push_cast; ring⟩
  -- the sum modulo `2` of every closed walk is `0`
  have closed : ∀ v (p : G.Walk v v), walkSum f p = 0 := fun v p => by
    obtain ⟨q, hq, hs⟩ := exists_isPath_sub_mem (⊥ : AddSubmonoid (ZMod 2)) f
      (fun u v h => by rw [AddSubmonoid.mem_bot, hfa u v h, add_neg_cancel])
      (fun v c h => by
        rw [AddSubmonoid.mem_bot, hf, walkSum_zmod, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have := hpar v c h
        push_cast
        omega) p
    obtain rfl := Walk.eq_nil_iff_nil.2 (Walk.isPath_iff_nil.1 hq)
    simpa using hs
  -- `b v` is the sum modulo `2` along a walk from the root of the component of `v`
  have hroot : ∀ v, G.Reachable (G.connectedComponentMk v).out v := fun v =>
    ConnectedComponent.exact (Quot.out_eq _)
  have hb : ∀ v, ∃ b : ℤ, ∀ p : G.Walk (G.connectedComponentMk v).out v,
      (b : ZMod 2) = walkSum f p := fun v => by
    obtain ⟨p⟩ := hroot v
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective (walkSum f p)
    refine ⟨b, fun q => ?_⟩
    have := closed _ (p.append q.reverse)
    rw [walkSum_append, walkSum_reverse f hfa, ← sub_eq_add_neg, sub_eq_zero] at this
    rw [hb, this]
  choose b hb using hb
  refine hPerfect_of_odd_offsets (fun u v => k u v + b v - b u) (fun u v h => ?_) (fun u v h => ?_)
    fun v c h => ?_
  · rw [hanti u v h]
    ring
  · obtain ⟨p⟩ := hroot u
    have hv := hb v
    rw [← ConnectedComponent.connectedComponentMk_eq_of_adj h] at hv
    have h1 := hv (p.append (.cons h .nil))
    rw [walkSum_append, ← hb u p, walkSum_cons, walkSum_nil, add_zero] at h1
    have h2 : ((b v - (b u + (k u v + 1)) : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, h1, Int.cast_add, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    rw [Int.odd_iff]
    push_cast at h2
    omega
  · rw [walkSum_add_coboundary, add_sub_cancel_right]
    exact hc v c h

end ErdosSwarm.Erdos530HPerfect
