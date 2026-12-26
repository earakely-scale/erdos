import ErdosSwarm.Erdos530HPerfect
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Erdős #530 BOUND P9cu: bipartite graphs and cycles are h-perfect

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/SINGLE_PAIR.md`, "Stable-set polytopes of
the pieces". The definitions `stab`, `InHStab` and `HPerfect` are those of `Erdos530HPerfect`.

**Lean-checked here:**

* `mem_stab_of_arcs`: if the coordinates of `x` are the lengths of arcs on a circle, and adjacent
  vertices get disjoint arcs, then `x` lies in the stable-set polytope.
* `hPerfect_of_coloring_bool`: a finite graph with a proper `Bool` colouring is h-perfect.
* `hPerfect_cycleGraph_odd`: the cycle on `2 * j + 3` vertices is h-perfect.
* `hPerfect_cycleGraph`: `cycleGraph n` is h-perfect for every `n`.

**The proof.** Let `N` be a common denominator of `x` and `m = N x`. Give the vertex `v` an arc of
length `m v` on the integers mod `N`. For each point `c` of the circle the vertices whose arc
contains `c` form a stable set, and the average of these `N` sets is `x`. On a bipartite graph one
side's arcs start at `0` and the other side's arcs end at `N`; this is the paper's threshold `u`. On
an odd cycle with `n = 2 j + 3` vertices the proof differs from the paper's, which looks at the tight
rows of an extreme point. Place the arcs one after the other. The step from vertex `i` to `i + 1` may
be any integer from `m i` to `N - m (i + 1)`, and the arcs close up when the steps add up to
`(j + 1) N`. The rank row says `∑ m ≤ (j + 1) N`, hence `(j + 1) N ≤ n N - ∑ m`, so such steps exist.

**Not Lean-checked here:** clique sums (see `Erdos530CliqueSum`), and SINGLE_PAIR's theorem itself
(that the graphs of one recorded pair are clique sums of these pieces). No bound for Sidon subsets
changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

/-- An arc of length `m` on the integers mod `N` has `m` points. -/
lemma card_arc {N m : ℤ} (s : ℤ) (hN : 0 < N) (hm : m ≤ N) (h0 : 0 ≤ m) :
    (((Finset.Ico 0 N).filter fun c => (c - s) % N < m).card : ℤ) = m := by
  have : ((Finset.Ico 0 N).filter fun c => (c - s) % N < m).card = (Finset.Ico 0 m).card := by
    refine Finset.card_nbij' (fun c => (c - s) % N) (fun d => (d + s) % N) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hc
      simpa using ⟨Int.emod_nonneg _ hN.ne', hc.2⟩
    · intro d hd
      simp only [Finset.coe_Ico, Set.mem_Ico] at hd
      have e : ((d + s) % N - s) % N = d := by
        rw [Int.emod_sub_emod, add_sub_cancel_right, Int.emod_eq_of_lt hd.1 (hd.2.trans_le hm)]
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq, e]
      exact ⟨⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩, hd.2⟩
    · intro c hc
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hc
      simp only [Int.emod_add_emod, sub_add_cancel]
      exact Int.emod_eq_of_lt hc.1.1 hc.1.2
    · intro d hd
      simp only [Finset.coe_Ico, Set.mem_Ico] at hd
      simp only [Int.emod_sub_emod, add_sub_cancel_right]
      exact Int.emod_eq_of_lt hd.1 (hd.2.trans_le hm)
  rw [this, Int.card_Ico, sub_zero, Int.toNat_of_nonneg h0]

/-- Arcs `[s, s + a)` and `[s + t, s + t + b)` with `a ≤ t` and `t + b ≤ N` are disjoint mod `N`. -/
lemma arc_disjoint {N s s' t a b c : ℤ} (hN : 0 < N) (hs : s' ≡ s + t [ZMOD N]) (ha : a ≤ t)
    (hb : t + b ≤ N) (h1 : (c - s) % N < a) (h2 : (c - s') % N < b) : False := by
  have p1 := Int.emod_nonneg (c - s) hN.ne'
  have p2 := Int.emod_nonneg (c - s') hN.ne'
  have e : (c - s) % N ≡ t + (c - s') % N [ZMOD N] := by
    have h3 : c - s ≡ t + (c - s') [ZMOD N] := by
      have := hs.add_left (c - s - s')
      rwa [sub_add_cancel, show c - s - s' + (s + t) = t + (c - s') by ring] at this
    exact (Int.mod_modEq _ _).trans (h3.trans ((Int.mod_modEq _ _).symm.add_left t))
  have e1 := Int.emod_eq_of_lt p1 (by linarith : (c - s) % N < N)
  have e2 := Int.emod_eq_of_lt (by linarith : 0 ≤ t + (c - s') % N)
    (by linarith : t + (c - s') % N < N)
  have := e1.symm.trans (e.eq.trans e2)
  linarith

/-- **Arcs on a circle**: if `N x v` is the length of an arc starting at `s v` on the integers mod
`N`, and the arcs of adjacent vertices are disjoint (one of them starts `t` steps after the other,
with room for both), then `x` is an average of `N` stable sets. -/
theorem mem_stab_of_arcs {G : SimpleGraph V} {x : V → ℚ} {N : ℤ} (hN : 0 < N) (m s : V → ℤ)
    (h0 : ∀ v, 0 ≤ m v) (h1 : ∀ v, m v ≤ N) (hx : ∀ v, (N : ℚ) * x v = m v)
    (hadj : ∀ u v, G.Adj u v → (∃ t, s v ≡ s u + t [ZMOD N] ∧ m u ≤ t ∧ t + m v ≤ N) ∨
      ∃ t, s u ≡ s v + t [ZMOD N] ∧ m v ≤ t ∧ t + m u ≤ N) : x ∈ stab G := by
  classical
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hc : ((Finset.Ico 0 N).card : ℚ) = N := by
    have : ((Finset.Ico 0 N).card : ℤ) = N := by
      rw [Int.card_Ico, sub_zero, Int.toNat_of_nonneg hN.le]
    exact_mod_cast this
  have key := (convex_convexHull ℚ
      {x : V → ℚ | ∃ S : Set V, G.IsIndepSet S ∧ x = S.indicator 1}).sum_mem
    (t := Finset.Ico 0 N) (w := fun _ => (N : ℚ)⁻¹)
    (z := fun c => {v | (c - s v) % N < m v}.indicator 1)
    (fun _ _ => inv_nonneg.2 hN'.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, hc, mul_inv_cancel₀ hN'.ne'])
    (by
      intro c _
      refine subset_convexHull ℚ _ ⟨_, fun u hu v hv _ huv => ?_, rfl⟩
      rcases hadj u v huv with ⟨t, h, ha, hb⟩ | ⟨t, h, ha, hb⟩
      · exact arc_disjoint hN h ha hb hu hv
      · exact arc_disjoint hN h ha hb hv hu)
  have e : x = ∑ c ∈ Finset.Ico 0 N,
      (N : ℚ)⁻¹ • ({v | (c - s v) % N < m v} : Set V).indicator (1 : V → ℚ) := by
    ext v
    have h := card_arc (s v) hN (h1 v) (h0 v)
    have h' : (((Finset.Ico 0 N).filter fun c => (c - s v) % N < m v).card : ℚ) = m v := by
      exact_mod_cast h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Set.indicator_apply,
      Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
    rw [h', ← hx v, inv_mul_cancel_left₀ hN'.ne']
  rw [e]
  exact key

/-- Finitely many rationals have a common denominator. -/
lemma exists_common_den [Finite V] (x : V → ℚ) :
    ∃ N : ℤ, 0 < N ∧ ∃ m : V → ℤ, ∀ v, (N : ℚ) * x v = m v := by
  classical
  cases nonempty_fintype V
  refine ⟨∏ v, ((x v).den : ℤ), Finset.prod_pos fun v _ => by exact_mod_cast (x v).den_pos, ?_⟩
  refine ⟨fun v => (∏ u ∈ Finset.univ.erase v, ((x u).den : ℤ)) * (x v).num, fun v => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
  push_cast
  rw [mul_assoc, mul_comm ((x v).den : ℚ), Rat.mul_den_eq_num]

/-- **Bipartite graphs are h-perfect.** -/
theorem hPerfect_of_coloring_bool [Finite V] {G : SimpleGraph V} (c : G.Coloring Bool) :
    HPerfect G := by
  intro x hx
  obtain ⟨N, hN, m, hm⟩ := exists_common_den x
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have h0 : ∀ v, 0 ≤ m v := fun v => by
    have := mul_nonneg hN'.le (hx.nonneg v)
    rw [hm] at this
    exact_mod_cast this
  have h1 : ∀ v, m v ≤ N := fun v => by
    have h : x v ≤ 1 := by simpa using hx.clique {v} (by simp)
    have := mul_le_mul_of_nonneg_left h hN'.le
    rw [hm, mul_one] at this
    exact_mod_cast this
  have h2 : ∀ u v, G.Adj u v → m u + m v ≤ N := fun u v h => by
    have := mul_le_mul_of_nonneg_left (hx.edge u v h) hN'.le
    rw [mul_add, hm, hm, mul_one] at this
    exact_mod_cast this
  refine mem_stab_of_arcs hN m (fun v => if c v then N - m v else 0) h0 h1 hm fun u v h => ?_
  have hc := c.valid h
  have h3 := h2 u v h
  cases hu : c u <;> cases hv : c v
  · simp [hu, hv] at hc
  · exact .inl ⟨N - m v, by simp, by linarith, by linarith⟩
  · exact .inr ⟨N - m u, by simp, by linarith, by linarith⟩
  · simp [hu, hv] at hc

/-- Integers between given bounds reach every sum between the sums of the bounds. -/
lemma exists_sum_eq {a b : ℕ → ℤ} (hab : ∀ i, a i ≤ b i) (n : ℕ) :
    ∀ T, ∑ i ∈ Finset.range n, a i ≤ T → T ≤ ∑ i ∈ Finset.range n, b i →
      ∃ t : ℕ → ℤ, (∀ i, a i ≤ t i ∧ t i ≤ b i) ∧ ∑ i ∈ Finset.range n, t i = T := by
  induction n with
  | zero =>
    intro T h1 h2
    exact ⟨a, fun i => ⟨le_rfl, hab i⟩, le_antisymm (by simpa using h1) (by simpa using h2)⟩
  | succ n ih =>
    intro T h1 h2
    rw [Finset.sum_range_succ] at h1 h2
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => hab i
    have h4 := hab n
    obtain ⟨r, hr1, hr2, hr3, hr4⟩ : ∃ r, a n ≤ r ∧ r ≤ b n ∧
        ∑ i ∈ Finset.range n, a i ≤ T - r ∧ T - r ≤ ∑ i ∈ Finset.range n, b i := by
      refine ⟨max (a n) (T - ∑ i ∈ Finset.range n, b i), ?_⟩
      omega
    obtain ⟨t, ht, hs⟩ := ih (T - r) hr3 hr4
    refine ⟨Function.update t n r, fun i => ?_, ?_⟩
    · rcases eq_or_ne i n with rfl | hi
      · simpa using ⟨hr1, hr2⟩
      · simpa [hi] using ht i
    · rw [Finset.sum_range_succ, Function.update_self, Finset.sum_congr rfl fun i hi =>
        Function.update_of_ne (Finset.mem_range.1 hi).ne r t, hs, sub_add_cancel]

/-- The row of the whole odd cycle. -/
lemma sum_cycleGraph_le {j : ℕ} {x : Fin (2 * j + 3) → ℚ}
    (hx : InHStab (cycleGraph (2 * j + 3)) x) : ∑ v, x v ≤ j + 1 := by
  classical
  have hc := cycleGraph.isCycle_cycle (n := 2 * j)
  have hl := cycleGraph.length_cycle (n := 2 * j)
  have h := hx.cycle 0 _ hc (by rw [hl]; exact ⟨j + 1, by ring⟩)
  have hu : (cycleGraph.cycle (2 * j)).support.tail.toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support, hl]
    simp
  rw [← List.sum_toFinset _ hc.support_nodup, hu, hl] at h
  push_cast at h
  linarith

/-- **Odd cycles are h-perfect.** -/
theorem hPerfect_cycleGraph_odd (j : ℕ) : HPerfect (cycleGraph (2 * j + 3)) := by
  intro x hx
  obtain ⟨N, hN, m, hm⟩ := exists_common_den x
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have h0 : ∀ v, 0 ≤ m v := fun v => by
    have := mul_nonneg hN'.le (hx.nonneg v)
    rw [hm] at this
    exact_mod_cast this
  have h2 : ∀ u v, (cycleGraph (2 * j + 3)).Adj u v → m u + m v ≤ N := fun u v h => by
    have := mul_le_mul_of_nonneg_left (hx.edge u v h) hN'.le
    rw [mul_add, hm, hm, mul_one] at this
    exact_mod_cast this
  have adj : ∀ v : Fin (2 * j + 3), (cycleGraph (2 * j + 3)).Adj v (v + 1) := fun v =>
    cycleGraph_adj.2 (.inr (add_sub_cancel_left v 1))
  have h1 : ∀ v, m v ≤ N := fun v => by linarith [h2 v _ (adj v), h0 (v + 1)]
  have hr : ∑ v, m v ≤ (j + 1) * N := by
    have := mul_le_mul_of_nonneg_left (sum_cycleGraph_le hx) hN'.le
    rw [Finset.mul_sum, Finset.sum_congr rfl fun v _ => hm v, mul_comm (N : ℚ)] at this
    exact_mod_cast this
  -- the lengths around the cycle, as a periodic function on `ℕ`
  set M : ℕ → ℤ := fun i => m (Fin.ofNat (2 * j + 3) i) with hM
  have Mv : ∀ v : Fin (2 * j + 3), M v = m v := fun v => by simp [hM]
  have ofs : ∀ i, Fin.ofNat (2 * j + 3) (i + 1) = Fin.ofNat (2 * j + 3) i + 1 := fun i => by
    ext; simp [Fin.val_add]
  have Ms : ∑ i ∈ Finset.range (2 * j + 3), M i = ∑ v, m v := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun v _ => Mv v
  have Ms' : ∑ i ∈ Finset.range (2 * j + 3), M (i + 1) = ∑ v, m v := by
    have e := (Finset.sum_range_succ' M (2 * j + 3)).symm.trans (Finset.sum_range_succ M _)
    have : M (2 * j + 3) = M 0 := by simp [hM, Fin.ofNat]
    rw [this] at e
    rw [← Ms]
    exact add_right_cancel e
  obtain ⟨t, ht, hs⟩ := exists_sum_eq (a := M) (b := fun i => N - M (i + 1))
    (fun i => by
      have := h2 _ _ (adj (Fin.ofNat (2 * j + 3) i))
      simp only [hM, ofs]
      linarith) (2 * j + 3) ((j + 1) * N) (by rw [Ms]; exact hr) (by
      rw [Finset.sum_sub_distrib, Ms', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      linarith)
  -- the step from `u` to `u + 1`
  have step : ∀ u : Fin (2 * j + 3), ∃ r, ∑ i ∈ Finset.range (u + 1 : Fin (2 * j + 3)), t i ≡
      ∑ i ∈ Finset.range u, t i + r [ZMOD N] ∧ m u ≤ r ∧ r + m (u + 1) ≤ N := by
    intro u
    have h3 := ht u
    have e : M (u + 1) = m (u + 1) := by simp only [hM, ofs]; simp
    rw [Mv, e] at h3
    refine ⟨t u, ?_, h3.1, by linarith⟩
    rw [← Finset.sum_range_succ]
    rcases eq_or_ne u (Fin.last _) with rfl | hu
    · rw [Fin.last_add_one, Fin.val_last, hs]
      simp [Int.ModEq]
    · rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hu)]
  refine mem_stab_of_arcs hN m (fun v => ∑ i ∈ Finset.range v, t i) h0 h1 hm fun u v h => ?_
  rcases cycleGraph_adj.1 h with h | h
  · obtain rfl : u = v + 1 := by rw [← h, add_sub_cancel]
    exact .inr (step v)
  · obtain rfl : v = u + 1 := by rw [← h, add_sub_cancel]
    exact .inl (step u)

/-- **Cycles are h-perfect.** -/
theorem hPerfect_cycleGraph (n : ℕ) : HPerfect (cycleGraph n) := by
  rcases Nat.even_or_odd n with h | ⟨j, rfl⟩
  · exact hPerfect_of_coloring_bool (cycleGraph.bicoloring_of_even n h)
  · cases j with
    | zero => rw [show 2 * 0 + 1 = 1 from rfl, cycleGraph_one_eq_top]; exact hPerfect_top
    | succ j => exact hPerfect_cycleGraph_odd j

end ErdosSwarm.Erdos530HPerfect
