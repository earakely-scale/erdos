import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic

/-!
# Erdős #530 BOUND P9cp: h-perfection, its heredity, and the certificate criterion

Paper: `experiments/erdos530/upper-terminal-hperfect/SIGFOLD6.md` §1. A graph is *h-perfect* when
nonnegativity, the clique rows `x(K) ≤ 1` and the odd-cycle rows `x(C) ≤ (|C| - 1) / 2` cut out its
stable-set polytope. `stab G` is that polytope over `ℚ`, `InHStab G x` says that `x` satisfies all
the rows, and `HPerfect G` that every such `x` lies in `stab G`.

**Lean-checked here:**

* `inHStab_of_mem_stab`: every point of `stab G` satisfies all the rows, for any graph `G`.
* `HPerfect.of_embedding`: an induced subgraph of an h-perfect graph is h-perfect, for any graphs.
* `not_hPerfect_of_cert`: on a finite graph, a point `x` satisfying the rows and weights `w` with
  `w(S) < w·x` for every stable set `S` show that the graph is not h-perfect.
* `hPerfect_top`: finite complete graphs are h-perfect.

**Heredity.** Extend a point of the subgraph by `0`. An odd cycle inside the subgraph keeps its row.
For an odd cycle through an outside vertex `z`, start at `z`: `x z = 0`, and the other `|C| - 1`
vertices pair up into edges, so their sum is at most `(|C| - 1) / 2`. Then restrict the convex
combination given by h-perfection.

**All odd cycles, or only odd holes [paper proof].** `InHStab` has a row for every odd cycle,
induced or not; both choices define the same polytope. A triangle's row is a clique row. A chord of a longer
odd cycle `C` splits it into an odd cycle `C'` and an even one, and the `|C| - |C'|` vertices of `C`
outside `C'` form a path with an even number of vertices, so the row of `C` is the row of `C'` plus
`(|C| - |C'|) / 2` edge rows. By induction on `|C|`, the rows of the odd holes and the cliques imply
all others.

**Not Lean-checked:** that any host graph, or the subdivision of `Erdos530OddK4Cert`, is not
h-perfect; clique sums and the 2-cut rule. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V W : Type*}

/-- The stable-set polytope: the convex hull of the indicators of stable sets. -/
def stab (G : SimpleGraph V) : Set (V → ℚ) :=
  convexHull ℚ {x | ∃ S : Set V, G.IsIndepSet S ∧ x = S.indicator 1}

/-- The point `x` satisfies nonnegativity, all clique rows and all odd-cycle rows. -/
structure InHStab (G : SimpleGraph V) (x : V → ℚ) : Prop where
  nonneg : ∀ v, 0 ≤ x v
  clique : ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, x v ≤ 1
  cycle : ∀ (v : V) (c : G.Walk v v), c.IsCycle → Odd c.length →
    (c.support.tail.map x).sum ≤ ((c.length : ℚ) - 1) / 2

/-- `G` is h-perfect: the clique rows and odd-cycle rows cut out the stable-set polytope. -/
def HPerfect (G : SimpleGraph V) : Prop := ∀ x, InHStab G x → x ∈ stab G

/-- A row is linear in the point. -/
lemma sum_map_comb (l : List V) (a b : V → ℚ) (s t : ℚ) :
    (l.map (s • a + t • b)).sum = s * (l.map a).sum + t * (l.map b).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The rows cut out a convex set. -/
lemma convex_inHStab (G : SimpleGraph V) : Convex ℚ {x | InHStab G x} := by
  intro a ha b hb s t hs ht hst
  refine ⟨fun v => ?_, fun K hK => ?_, fun v c hc ho => ?_⟩
  · exact add_nonneg (mul_nonneg hs (ha.nonneg v)) (mul_nonneg ht (hb.nonneg v))
  · have e : ∑ v ∈ K, (s • a + t • b) v = s * ∑ v ∈ K, a v + t * ∑ v ∈ K, b v := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e]
    calc _ ≤ s * 1 + t * 1 := add_le_add (mul_le_mul_of_nonneg_left (ha.clique K hK) hs)
          (mul_le_mul_of_nonneg_left (hb.clique K hK) ht)
      _ = 1 := by rw [← add_mul, hst, one_mul]
  · rw [sum_map_comb]
    calc _ ≤ s * (((c.length : ℚ) - 1) / 2) + t * (((c.length : ℚ) - 1) / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (ha.cycle v c hc ho) hs)
            (mul_le_mul_of_nonneg_left (hb.cycle v c hc ho) ht)
      _ = _ := by rw [← add_mul, hst, one_mul]

/-- Adding up the edge rows along a walk. -/
lemma two_mul_sum_tail_le {G : SimpleGraph V} {x : V → ℚ} (hx : ∀ u v, G.Adj u v → x u + x v ≤ 1)
    {u v : V} (p : G.Walk u v) : 2 * (p.support.tail.map x).sum ≤ p.length + x v - x u := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have := hx _ _ h
    rw [Walk.support_cons, List.tail_cons, ← Walk.cons_tail_support, List.map_cons, List.sum_cons,
      Walk.length_cons]
    push_cast
    linarith

/-- On a walk of even length, all vertices but the last pair up into edges. -/
lemma sum_support_le {G : SimpleGraph V} {x : V → ℚ} (hx : ∀ u v, G.Adj u v → x u + x v ≤ 1) :
    ∀ {u v : V} (p : G.Walk u v), Even p.length →
      (p.support.map x).sum ≤ (p.length : ℚ) / 2 + x v
  | _, _, .nil, _ => by simp
  | _, _, .cons _ .nil, h => by simp at h
  | _, _, .cons h (.cons h' p), hp => by
    have := sum_support_le hx p (by simpa [Nat.even_add_one] using hp)
    have := hx _ _ h
    simp only [Walk.support_cons, List.map_cons, List.sum_cons, Walk.length_cons]
    push_cast
    linarith

/-- Edge rows are clique rows. -/
lemma InHStab.edge {G : SimpleGraph V} {x : V → ℚ} (hx : InHStab G x) (u v : V) (h : G.Adj u v) :
    x u + x v ≤ 1 := by
  classical
  have := hx.clique {u, v} (by
    rw [Finset.coe_pair, isClique_pair]
    exact fun _ => h)
  rwa [Finset.sum_pair h.ne] at this

/-- Indicators have integral row values. -/
lemma sum_indicator_int (S : Set V) (l : List V) :
    ∃ n : ℤ, (l.map (S.indicator (1 : V → ℚ))).sum = n := by
  classical
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons v l ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨(if v ∈ S then 1 else 0) + n, ?_⟩
    rw [List.map_cons, List.sum_cons, hn, Set.indicator_apply]
    split_ifs <;> simp

/-- The indicator of a stable set satisfies all rows. -/
lemma inHStab_indicator {G : SimpleGraph V} {S : Set V} (hS : G.IsIndepSet S) :
    InHStab G (S.indicator 1) := by
  classical
  have clique : ∀ K : Finset V, G.IsClique (K : Set V) →
      ∑ v ∈ K, S.indicator (1 : V → ℚ) v ≤ 1 := by
    intro K hK
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    have : (K.filter (· ∈ S)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      rw [Finset.mem_filter] at ha hb
      by_contra hab
      exact hS ha.2 hb.2 hab (hK ha.1 hb.1 hab)
    exact_mod_cast this
  refine ⟨fun v => Set.indicator_nonneg (fun _ _ => zero_le_one) v, clique, fun v c _ ho => ?_⟩
  have edge : ∀ a b, G.Adj a b →
      S.indicator (1 : V → ℚ) a + S.indicator (1 : V → ℚ) b ≤ 1 := by
    intro a b h
    have := clique {a, b} (by
      rw [Finset.coe_pair, isClique_pair]
      exact fun _ => h)
    rwa [Finset.sum_pair h.ne] at this
  have h := two_mul_sum_tail_le edge c
  obtain ⟨n, hn⟩ := sum_indicator_int S c.support.tail
  obtain ⟨m, hm⟩ := ho
  rw [hn, hm] at h
  rw [hn, hm]
  have h' : 2 * n ≤ 2 * (m : ℤ) + 1 := by
    have : 2 * (n : ℚ) ≤ 2 * (m : ℚ) + 1 := by push_cast at h; linarith
    exact_mod_cast this
  have h2 : (n : ℚ) ≤ (m : ℤ) := by exact_mod_cast (show n ≤ (m : ℤ) by omega)
  push_cast at h2 ⊢
  linarith

/-- **Every point of the stable-set polytope satisfies all the rows.** -/
theorem inHStab_of_mem_stab {G : SimpleGraph V} {x : V → ℚ} (hx : x ∈ stab G) : InHStab G x := by
  refine convexHull_min (t := {x | InHStab G x}) ?_ (convex_inHStab G) hx
  rintro _ ⟨S, hS, rfl⟩
  exact inHStab_indicator hS

/-- A walk inside the range of an induced embedding is the image of a walk. -/
lemma exists_map_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : H ↪g G) {u v : V}
    (p : G.Walk u v) : (∀ z ∈ p.support, z ∈ Set.range f) → ∀ (a b : W) (ha : f a = u)
      (hb : f b = v), ∃ q : H.Walk a b, (q.map f.toHom).copy ha hb = p := by
  induction p with
  | nil =>
    rintro - a b ha hb
    obtain rfl : a = b := f.injective (ha.trans hb.symm)
    subst ha
    exact ⟨.nil, rfl⟩
  | @cons u w v h p ih =>
    intro hp a b ha hb
    obtain ⟨d, hd⟩ := hp w (by simp)
    obtain ⟨q, hq⟩ := ih (fun z hz => hp z (by simp [hz])) d b hd hb
    subst ha hb hd
    refine ⟨.cons (f.map_adj_iff.1 h) q, ?_⟩
    simp only [Walk.copy_rfl_rfl] at hq ⊢
    rw [Walk.map_cons, hq]

/-- Extending by `0` along an induced embedding keeps all rows. -/
lemma InHStab.extend {G : SimpleGraph V} {H : SimpleGraph W} (f : H ↪g G) {x : W → ℚ}
    (hx : InHStab H x) : InHStab G (Function.extend f x 0) := by
  classical
  set y : V → ℚ := Function.extend f x 0 with hy
  have yf : ∀ w, y (f w) = x w := fun w => f.injective.extend_apply _ _ _
  have y0 : ∀ v, v ∉ Set.range f → y v = 0 := fun v hv => Function.extend_apply' _ _ _ hv
  have nonneg : ∀ v, 0 ≤ y v := by
    intro v
    by_cases hv : v ∈ Set.range f
    · obtain ⟨w, rfl⟩ := hv
      rw [yf]; exact hx.nonneg w
    · rw [y0 v hv]
  have clique : ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, y v ≤ 1 := by
    intro K hK
    rw [← Finset.sum_preimage f K f.injective.injOn y fun v _ hv => y0 v hv]
    simp only [yf]
    refine hx.clique _ fun a ha b hb hab => ?_
    rw [Finset.mem_coe, Finset.mem_preimage] at ha hb
    exact f.map_adj_iff.1 (hK ha hb (f.injective.ne hab))
  have edge : ∀ u v, G.Adj u v → y u + y v ≤ 1 := by
    intro a b h
    have := clique {a, b} (by
      rw [Finset.coe_pair, isClique_pair]
      exact fun _ => h)
    rwa [Finset.sum_pair h.ne] at this
  refine ⟨nonneg, clique, fun v c hc ho => ?_⟩
  by_cases hr : ∀ z ∈ c.support, z ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hr v c.start_mem_support
    obtain ⟨q, hq⟩ := exists_map_eq f c hr a a rfl rfl
    rw [Walk.copy_rfl_rfl] at hq
    subst hq
    rw [Walk.length_map] at ho ⊢
    rw [Walk.support_map, ← List.map_tail, List.map_map]
    have e : y ∘ f.toHom = x := funext yf
    rw [e]
    exact hx.cycle a q ((Walk.isCycle_map_iff_of_injective f.injective).1 hc) ho
  · -- start the cycle at a vertex outside the range, where the point is `0`
    push Not at hr
    obtain ⟨z, hz, hzr⟩ := hr
    have e := (c.support_rotate z hz).perm
    have el : (c.rotate z hz).length = c.length := by
      simp
    rw [← (e.map y).sum_eq, ← el]
    rw [← el] at ho
    generalize c.rotate z hz = d at ho
    cases d with
    | nil => simp at ho
    | cons h p =>
      rw [Walk.length_cons] at ho ⊢
      have := sum_support_le edge p (by simpa [Nat.odd_add_one] using ho)
      rw [y0 z hzr] at this
      rw [Walk.support_cons, List.tail_cons]
      push_cast
      linarith

/-- **Heredity**: an induced subgraph of an h-perfect graph is h-perfect. -/
theorem HPerfect.of_embedding {G : SimpleGraph V} {H : SimpleGraph W} (f : H ↪g G)
    (h : HPerfect G) : HPerfect H := by
  intro x hx
  have key : stab G ⊆ LinearMap.funLeft ℚ ℚ f ⁻¹' stab H := by
    refine convexHull_min ?_ ((convex_convexHull ℚ _).linear_preimage _)
    rintro _ ⟨S, hS, rfl⟩
    refine subset_convexHull ℚ _ ⟨f ⁻¹' S, fun a ha b hb hab hadj => ?_, rfl⟩
    exact hS ha hb (f.injective.ne hab) (f.map_adj_iff.2 hadj)
  have := key (h _ (hx.extend f))
  rwa [Set.mem_preimage, show LinearMap.funLeft ℚ ℚ f (Function.extend f x 0) = x from
    funext fun w => f.injective.extend_apply _ _ _] at this

/-- **The certificate criterion**: a point `x` satisfying all rows and weights `w` with
`w(S) < w·x` for every stable set `S` show that `G` is not h-perfect. -/
theorem not_hPerfect_of_cert [Fintype V] {G : SimpleGraph V} {x : V → ℚ} (hx : InHStab G x)
    (w : V → ℚ) (hw : ∀ S : Finset V, G.IsIndepSet (S : Set V) →
      ∑ v ∈ S, w v < ∑ v, w v * x v) : ¬ HPerfect G := by
  classical
  intro h
  have key : stab G ⊆ {y | ∑ v, w v * y v < ∑ v, w v * x v} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨S, hS, rfl⟩
      have := hw S.toFinset (by simpa using hS)
      simpa [Set.indicator_apply, Finset.sum_ite, Finset.sum_filter, ← Set.mem_toFinset] using this
    · intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq] at *
      have e : ∑ v, w v * (s • a + t • b) v = s * ∑ v, w v * a v + t * ∑ v, w v * b v := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      rcases hs.eq_or_lt with rfl | hs
      · obtain rfl : t = 1 := by linarith
        linarith
      · have h1 := mul_lt_mul_of_pos_left ha hs
        have h2 := mul_le_mul_of_nonneg_left hb.le ht
        have h3 : s * ∑ v, w v * x v + t * ∑ v, w v * x v = ∑ v, w v * x v := by
          rw [← add_mul, hst, one_mul]
        linarith
  have h0 : ∑ v, w v * x v < ∑ v, w v * x v := key (h x hx)
  exact lt_irrefl _ h0

/-- **Complete graphs are h-perfect**: `x` is the combination of `∅` and the singletons with
weights `1 - ∑ x` and `x v`. -/
theorem hPerfect_top [Fintype V] : HPerfect (⊤ : SimpleGraph V) := by
  classical
  intro x hx
  have h1 : ∑ v, x v ≤ 1 := hx.clique Finset.univ fun a _ b _ hab => hab
  have key := (convex_convexHull ℚ
      {x : V → ℚ | ∃ S : Set V, (⊤ : SimpleGraph V).IsIndepSet S ∧ x = S.indicator 1}).sum_mem
    (t := (Finset.univ : Finset (Option V))) (w := fun o => o.elim (1 - ∑ v, x v) x)
    (z := fun o => o.elim 0 fun v => ({v} : Set V).indicator 1)
    (by
      rintro (_ | v) _
      · simpa using h1
      · exact hx.nonneg v)
    (by simp [Fintype.sum_option])
    (by
      rintro (_ | v) _
      · exact subset_convexHull ℚ _ ⟨∅, by simp [IsIndepSet], by simp; rfl⟩
      · exact subset_convexHull ℚ _ ⟨{v}, by simp [IsIndepSet], rfl⟩)
  rw [Fintype.sum_option] at key
  have e : x = (1 - ∑ v, x v) • (0 : V → ℚ) + ∑ v, x v • ({v} : Set V).indicator (1 : V → ℚ) := by
    ext u
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact key

end ErdosSwarm.Erdos530HPerfect
