import ErdosSwarm.Erdos530CliqueSum
import Mathlib.Data.Set.Finite.List

/-!
# Erdős #530 BOUND P9dx: gluing h-perfect graphs across a nonadjacent two-vertex cut

Paper: `experiments/erdos530/upper-terminal-hperfect/MOBTERM_LK43.md` §1. Let `G` be finite and
covered by `A` and `B`, with `A ∩ B = {u, v}`, `u ≠ v`, `uv` not an edge and no edge between
`A \ B` and `B \ A`. `addPath H s t m` is `H` plus a path with `m` new vertices from `s` to `t`,
so `m = 1, 2` are the paper's `X_2, X_3` (named there by the number of edges).

**Lean-checked here.** `HPerfect.of_two_cut`: if both sides are h-perfect after adding a `u`–`v`
path with one new vertex, and also after adding one with two, then `G` is h-perfect.

**Proof.** Fix a point `x` satisfying the rows of `G`, and let `τ` be the largest of `0`,
`x u + x v - 1` and `x(P) - |P| / 2` over the even `u`–`v` paths `P` of `G`. An even and an odd
`u`–`v` walk close up to an odd closed walk, whose row holds (`even_odd_row`), so `τ` also meets
the upper bounds that odd walks impose. The test with two new vertices then realizes `x` on a side
with `Pr(u, v both chosen) ≤ τ`, the test with one realizes it with `≥ τ`, and a mixture has
exactly `τ` (`side`). With the same `τ` on both sides, the traces on `{u, v}` have the same law,
and the two laws glue conditionally on the trace (`mem_stab_of_joint`). The paper compares an
interval for each side; here one `τ` serves both.

**Not Lean-checked:** the sharper necessary and sufficient form, which asks only for the parities
that occur, and the application to `F` (`τ_nhp(F) ≤ 52`). No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

section Walks
variable {G : SimpleGraph V} {x : V → ℚ}

/-- A path closed up by an edge satisfies the odd-cycle row when its length is odd. -/
private lemma cons_path_row (hx : InHStab G x) {u v : V} (h : G.Adj u v) (p : G.Walk v u)
    (hp : p.IsPath) (he : Even p.length) :
    (p.support.map x).sum ≤ (p.length : ℚ) / 2 := by
  have hc : (Walk.cons h p).IsCycle := by
    refine (Walk.cons_isCycle_iff p h).2 ⟨hp, fun hm => ?_⟩
    have h1 : p.length = 1 := by
      cases p with
      | nil => simp at hm
      | @cons _ w _ h' q =>
        rw [Walk.edges_cons, List.mem_cons] at hm
        rw [Walk.cons_isPath_iff] at hp
        rcases hm with hm | hm
        · obtain rfl : u = w := Sym2.congr_right.1 (Sym2.eq_swap.trans hm)
          simp [(Walk.isPath_iff_nil.1 hp.1).eq_nil]
        · exact (hp.2 (Walk.snd_mem_support_of_mem_edges _ hm)).elim
    rw [h1] at he
    exact absurd he (by decide)
  have := hx.cycle u _ hc (by simpa using he.add_one)
  rw [Walk.support_cons, List.tail_cons, Walk.length_cons] at this
  push_cast at this
  linarith

/-- The total slack `∑ (1 - x a - x b)` of the edges of a walk. -/
private def slack (x : V → ℚ) : {u v : V} → G.Walk u v → ℚ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => (1 - x u - x w) + slack x p

private lemma slack_eq {u v : V} (p : G.Walk u v) :
    slack x p = p.length - 2 * (p.support.map x).sum + x u + x v := by
  induction p with
  | nil => simp [slack]; ring
  | cons h p ih =>
    rw [slack, ih, Walk.support_cons, Walk.length_cons, List.map_cons, List.sum_cons]
    push_cast
    ring

private lemma slack_nonneg (hx : InHStab G x) {u v : V} (p : G.Walk u v) : 0 ≤ slack x p := by
  induction p with
  | nil => simp [slack]
  | cons h p ih => rw [slack]; linarith [hx.edge _ _ h]

private lemma slack_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    slack x (p.append q) = slack x p + slack x q := by
  induction p with
  | nil => simp [slack]
  | cons h p ih => rw [Walk.cons_append, slack, slack, ih]; ring

/-- Shortcutting a walk to a path keeps the parity, or saves slack at least 1. -/
private lemma exists_path (hx : InHStab G x) {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ (slack x q + 1 ≤ slack x p ∨
      slack x q ≤ slack x p ∧ (Even q.length ↔ Even p.length)) := by
  classical
  induction p with
  | nil => exact ⟨.nil, .nil, .inr ⟨le_rfl, Iff.rfl⟩⟩
  | @cons u w v h p ih =>
    obtain ⟨q, hq, hs⟩ := ih
    have h0 := hx.edge _ _ h
    by_cases hu : u ∈ q.support
    · refine ⟨q.dropUntil u hu, hq.dropUntil hu, ?_⟩
      have hl := congrArg Walk.length (q.take_spec hu)
      have hw := congrArg (slack x) (q.take_spec hu)
      rw [slack_append] at hw
      rw [Walk.length_append] at hl
      have ht := slack_nonneg hx (q.takeUntil u hu)
      rw [slack, Walk.length_cons]
      by_cases he : Even (q.takeUntil u hu).length
      · have := cons_path_row hx h _ (hq.takeUntil hu) he
        have e := slack_eq (x := x) (q.takeUntil u hu)
        left
        rcases hs with hs | hs <;> linarith
      · rcases hs with hs | ⟨hs, hp⟩
        · left; linarith
        · refine .inr ⟨by linarith, ?_⟩
          rw [Nat.even_add_one, ← hp, ← hl, Nat.even_add]
          tauto
    · refine ⟨.cons h q, hq.cons hu, ?_⟩
      rw [slack, slack, Walk.length_cons, Walk.length_cons, Nat.even_add_one, Nat.even_add_one]
      rcases hs with hs | ⟨hs, hp⟩
      · left; linarith
      · exact .inr ⟨by linarith, not_congr hp⟩

/-- An even and an odd walk with the same ends form an odd closed walk, and its row holds. -/
private lemma even_odd_row (hx : InHStab G x) {u v : V} (p q : G.Walk u v)
    (hp : Even p.length) (hq : Odd q.length) :
    (p.support.map x).sum + (q.support.map x).sum ≤
      ((p.length : ℚ) + q.length - 1) / 2 + x u + x v := by
  obtain ⟨r, hr, h⟩ := exists_path hx (p.append q.reverse)
  obtain rfl := (Walk.isPath_iff_nil.1 hr).eq_nil
  have ho : ¬ Even (p.append q.reverse).length := by
    rw [Walk.length_append, Walk.length_reverse, Nat.even_add]
    have := Nat.not_even_iff_odd.2 hq
    tauto
  rw [slack_append, slack_eq p, slack_eq q.reverse, Walk.support_reverse, Walk.length_reverse,
    List.map_reverse, List.sum_reverse] at h
  rcases h with h | ⟨-, h⟩
  · simp only [slack] at h
    linarith
  · exact (ho (h.1 (by simp))).elim

/-- An odd walk pairs up into edges. -/
private lemma odd_sum_le (hx : InHStab G x) {u v : V} (q : G.Walk u v) (hq : Odd q.length) :
    (q.support.map x).sum ≤ ((q.length : ℚ) + 1) / 2 ∧
      (q.support.map x).sum ≤ ((q.length : ℚ) - 1) / 2 + x u + x v := by
  cases q with
  | nil => simp at hq
  | cons h p =>
    have hp : Even p.length := by simpa [Nat.odd_add_one] using hq
    have h1 := sum_support_le hx.edge p hp
    have h2 := sum_support_le hx.edge p.reverse (by simpa using hp)
    rw [Walk.support_reverse, Walk.length_reverse, List.map_reverse, List.sum_reverse] at h2
    have := hx.edge _ _ h
    rw [Walk.support_cons, List.map_cons, List.sum_cons, Walk.length_cons]
    push_cast
    constructor <;> linarith

/-- An even walk: all vertices but one end pair up into edges. -/
private lemma even_sum_le (hx : InHStab G x) {u v : V} (p : G.Walk u v) (hp : Even p.length) :
    (p.support.map x).sum ≤ (p.length : ℚ) / 2 + x u ∧
      (p.support.map x).sum ≤ (p.length : ℚ) / 2 + x v := by
  have h2 := sum_support_le hx.edge p.reverse (by simpa using hp)
  rw [Walk.support_reverse, Walk.length_reverse, List.map_reverse, List.sum_reverse] at h2
  exact ⟨h2, sum_support_le hx.edge p hp⟩

/-- A cycle through a vertex `a` with only two neighbours `s`, `t` is a path from `s` to `t`
that avoids `a`, closed up at `a`. -/
private lemma cycle_at {a s t : V} (ha : ∀ w, G.Adj a w → w = s ∨ w = t) (c : G.Walk a a)
    (hc : c.IsCycle) : ∃ q : G.Walk s t, q.IsPath ∧ a ∉ q.support ∧ c.length = q.length + 2 ∧
      (c.support.tail.map x).sum = x a + (q.support.map x).sum := by
  have hne := hc.snd_ne_penultimate
  cases c with
  | nil => simp at hc
  | @cons _ w _ h p =>
    have hp := ((Walk.cons_isCycle_iff p h).1 hc).1
    have hn : ¬ p.Nil := Walk.not_nil_of_ne h.ne'
    have hq := hp.dropLast
    have hs := Walk.support_dropLast_concat hn
    have hl := Walk.length_dropLast_add_one hn
    have hnd := hp.support_nodup
    rw [← hs] at hnd
    have haq : a ∉ p.dropLast.support := by
      intro hm
      exact (List.nodup_append.1 hnd).2.2 a hm a (by simp) rfl
    have hsum : (p.support.map x).sum = x a + (p.dropLast.support.map x).sum := by
      rw [← hs]; simp [add_comm]
    have hpen := ha _ (p.adj_penultimate hn).symm
    have hw := ha _ h
    have hne' : w ≠ p.penultimate := by
      rwa [Walk.snd_cons, Walk.penultimate_cons_of_not_nil _ _ hn] at hne
    rw [Walk.support_cons, List.tail_cons, Walk.length_cons, hsum]
    generalize p.dropLast = q at *
    generalize p.penultimate = z at *
    rcases hw with rfl | rfl <;> rcases hpen with rfl | rfl
    · exact (hne' rfl).elim
    · exact ⟨q, hq, haq, by omega, rfl⟩
    · exact ⟨q.reverse, hq.reverse, by simpa using haq, by simp; omega, by simp⟩
    · exact (hne' rfl).elim

end Walks

/-- `H` plus a path with `m` new vertices from `s` to `t`. -/
def addPath (H : SimpleGraph V) (s t : V) (m : ℕ) : SimpleGraph (V ⊕ Fin m) :=
  .fromRel fun
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr i => u = s ∧ i.val = 0 ∨ u = t ∧ i.val + 1 = m
    | .inr i, .inr j => i.val + 1 = j.val
    | .inr _, .inl _ => False

section AddPath
variable {H : SimpleGraph V} {s t : V} {m : ℕ}

@[simp] lemma addPath_inl_inl {u v : V} : (addPath H s t m).Adj (.inl u) (.inl v) ↔ H.Adj u v := by
  simp only [addPath, fromRel_adj, ne_eq, Sum.inl.injEq, H.adj_comm v u, or_self]
  exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩

@[simp] lemma addPath_inl_inr {u : V} {i : Fin m} : (addPath H s t m).Adj (.inl u) (.inr i) ↔
    u = s ∧ i.val = 0 ∨ u = t ∧ i.val + 1 = m := by
  simp [addPath]

@[simp] lemma addPath_inr_inl {u : V} {i : Fin m} : (addPath H s t m).Adj (.inr i) (.inl u) ↔
    u = s ∧ i.val = 0 ∨ u = t ∧ i.val + 1 = m := by
  rw [adj_comm, addPath_inl_inr]

@[simp] lemma addPath_inr_inr {i j : Fin m} : (addPath H s t m).Adj (.inr i) (.inr j) ↔
    i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  simp only [addPath, fromRel_adj, ne_eq, Sum.inr.injEq, Fin.ext_iff]
  omega
end AddPath

section Joint
open scoped Classical

/-- Indicator of a set, with the indicator that it contains both `s` and `t`. -/
private noncomputable def jpt (s t : V) (S : Set V) : (V → ℚ) × ℚ :=
  (S.indicator 1, if s ∈ S ∧ t ∈ S then 1 else 0)

/-- Marginals of random stable sets, with the probability of containing both `s` and `t`. -/
private noncomputable def joint (H : SimpleGraph V) (s t : V) : Set ((V → ℚ) × ℚ) :=
  convexHull ℚ {z | ∃ S : Set V, H.IsIndepSet S ∧ z = jpt s t S}

variable {H : SimpleGraph V} {s t : V}

/-- A linear bound on the new vertices that holds for stable sets holds on average. -/
private lemma exists_joint {m : ℕ} (α β : ℚ) (l : (V ⊕ Fin m → ℚ) →ₗ[ℚ] ℚ)
    (hl : ∀ S : Set (V ⊕ Fin m), (addPath H s t m).IsIndepSet S →
      l (S.indicator 1) ≤ α + β * (if .inl s ∈ S ∧ .inl t ∈ S then 1 else 0))
    {y : V ⊕ Fin m → ℚ} (hy : y ∈ stab (addPath H s t m)) :
    ∃ τ, (y ∘ Sum.inl, τ) ∈ joint H s t ∧ l y ≤ α + β * τ := by
  refine convexHull_min (t := {y | ∃ τ, (y ∘ Sum.inl, τ) ∈ joint H s t ∧ l y ≤ α + β * τ})
    ?_ ?_ hy
  · rintro _ ⟨S, hS, rfl⟩
    refine ⟨_, subset_convexHull ℚ _ ⟨Sum.inl ⁻¹' S, ?_, rfl⟩, hl S hS⟩
    intro a ha b hb hab hadj
    exact hS ha hb (fun h => hab (Sum.inl.inj h)) (addPath_inl_inl.2 hadj)
  · rintro a ⟨τ, ha, ha'⟩ b ⟨σ, hb, hb'⟩ p q hp hq hpq
    refine ⟨p * τ + q * σ, (convex_convexHull ℚ _) ha hb hp hq hpq, ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc _ ≤ p * (α + β * τ) + q * (α + β * σ) :=
          add_le_add (mul_le_mul_of_nonneg_left ha' hp) (mul_le_mul_of_nonneg_left hb' hq)
      _ = (p + q) * α + β * (p * τ + q * σ) := by ring
      _ = _ := by rw [hpq, one_mul]

private lemma joint_between {x : V → ℚ} {a b τ : ℚ} (ha : (x, a) ∈ joint H s t)
    (hb : (x, b) ∈ joint H s t) (h1 : a ≤ τ) (h2 : τ ≤ b) : (x, τ) ∈ joint H s t := by
  have hc : Convex ℚ {r : ℚ | (x, r) ∈ joint H s t} := by
    intro r hr r' hr' p q hp hq hpq
    have := (convex_convexHull ℚ _) hr hr' hp hq hpq
    rwa [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hpq, one_smul] at this
  exact hc.ordConnected.out ha hb ⟨h1, h2⟩

/-- A coordinate as a linear form. -/
private def coord {W : Type*} (w : W) : (W → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj w

private lemma coord_apply {W : Type*} (w : W) (y : W → ℚ) : coord w y = y w := rfl

/-- The test with one new vertex realizes a joint probability at least `τ`. -/
private lemma upper {x : V → ℚ} {τ : ℚ}
    (h : Sum.elim x (fun _ => 1 - x s - x t + τ) ∈ stab (addPath H s t 1)) :
    ∃ σ, (x, σ) ∈ joint H s t ∧ τ ≤ σ := by
  obtain ⟨σ, h1, h2⟩ := exists_joint (H := H) (s := s) (t := t) (m := 1) 1 1
    (coord (.inr 0) + coord (.inl s) + coord (.inl t)) (by
      intro S hS
      have hs : Sum.inr 0 ∈ S → Sum.inl s ∉ S := fun h h' => hS h h' (by simp) (by simp)
      have ht : Sum.inr 0 ∈ S → Sum.inl t ∉ S := fun h h' => hS h h' (by simp) (by simp)
      simp only [LinearMap.add_apply, coord_apply, Set.indicator_apply, Pi.one_apply]
      by_cases h0 : Sum.inr 0 ∈ S <;> by_cases h1 : Sum.inl s ∈ S <;>
        by_cases h2 : Sum.inl t ∈ S <;> simp_all) h
  refine ⟨σ, h1, ?_⟩
  simp only [LinearMap.add_apply, coord_apply, Sum.elim_inl, Sum.elim_inr] at h2
  linarith

/-- The test with two new vertices realizes a joint probability at most `τ`. -/
private lemma lower {x : V → ℚ} {τ : ℚ} {z : Fin 2 → ℚ} (hz : z 0 + z 1 = 1 - τ)
    (h : Sum.elim x z ∈ stab (addPath H s t 2)) :
    ∃ σ, (x, σ) ∈ joint H s t ∧ σ ≤ τ := by
  obtain ⟨σ, h1, h2⟩ := exists_joint (H := H) (s := s) (t := t) (m := 2) 1 (-1)
    (coord (.inr 0) + coord (.inr 1)) (by
      intro S hS
      have hs : Sum.inr 0 ∈ S → Sum.inl s ∉ S := fun h h' => hS h h' (by simp) (by simp)
      have ht : Sum.inr 1 ∈ S → Sum.inl t ∉ S := fun h h' => hS h h' (by simp) (by simp)
      have hb : Sum.inr 0 ∈ S → Sum.inr 1 ∉ S := fun h h' => hS h h' (by simp) (by simp)
      simp only [LinearMap.add_apply, coord_apply, Set.indicator_apply, Pi.one_apply]
      by_cases h0 : Sum.inr 0 ∈ S <;> by_cases h3 : Sum.inr 1 ∈ S <;>
        by_cases h1 : Sum.inl s ∈ S <;> by_cases h2 : Sum.inl t ∈ S <;> simp_all) h
  refine ⟨σ, h1, ?_⟩
  simp only [LinearMap.add_apply, coord_apply, Sum.elim_inr] at h2
  linarith

open private couple sum_left union_ok from ErdosSwarm.Erdos530CliqueSum

/-- A finite law of stable sets inside `A` with marginals `x` and joint probability `τ`. -/
private lemma exists_law₂ {G : SimpleGraph V} {A : Set V} {x : V → ℚ} {u v : V} {τ : ℚ}
    (hu : u ∈ A) (hv : v ∈ A)
    (h : ((fun a : A => x a), τ) ∈ joint (G.induce A) ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℚ) (S : I → Set V), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, S i ⊆ A) ∧ (∀ i, G.IsIndepSet (S i)) ∧
      (∀ a ∈ A, ∑ i, p i * (S i).indicator (1 : V → ℚ) a = x a) ∧
      ∑ i, p i * (if u ∈ S i ∧ v ∈ S i then 1 else 0) = τ := by
  obtain ⟨I, _, p, z, hp, hp1, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp h
  change ∀ i, ∃ S : Set A, (G.induce A).IsIndepSet S ∧ z i = jpt _ _ S at hz
  choose T ht heq using hz
  have e : ∀ i a (ha : a ∈ A), a ∈ Subtype.val '' T i ↔ (⟨a, ha⟩ : A) ∈ T i := by
    intro i a ha
    simp [ha]
  refine ⟨I, inferInstance, p, fun i => Subtype.val '' T i, hp, hp1, ?_, ?_, ?_, ?_⟩
  · rintro i _ ⟨a, _, rfl⟩
    exact a.property
  · rintro i _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact ht i ha hb (fun h => hne (congrArg Subtype.val h))
  · intro a ha
    have h := congrFun (congrArg Prod.fst he) (⟨a, ha⟩ : A)
    rw [Prod.fst_sum, Finset.sum_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    simp only [heq, jpt, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Set.indicator_apply, e i a ha,
      Pi.one_apply]
  · have h := congrArg Prod.snd he
    rw [Prod.snd_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    simp only [heq, jpt, Prod.smul_snd, smul_eq_mul, e i u hu, e i v hv]

/-- The law of the trace on `{u, v}` is fixed by two marginals and the joint probability. -/
private lemma trace_law {I : Type} [Fintype I] {p : I → ℚ} {S : I → Set V} {u v : V} {a b τ : ℚ}
    (h1 : ∑ i, p i = 1) (hu : ∑ i, p i * (S i).indicator (1 : V → ℚ) u = a)
    (hv : ∑ i, p i * (S i).indicator (1 : V → ℚ) v = b)
    (ht : ∑ i, p i * (if u ∈ S i ∧ v ∈ S i then 1 else 0) = τ) (U : Set V) :
    (∑ i, if S i ∩ {u, v} = U then p i else 0) =
      (if ∅ = U then 1 else 0) * (1 - a - b + τ) + (if {u} = U then 1 else 0) * (a - τ) +
        (if {v} = U then 1 else 0) * (b - τ) + (if {u, v} = U then 1 else 0) * τ := by
  have h0 : 1 - a - b + τ = ∑ i, p i - a - b + τ := by rw [h1]
  rw [h0, ← hu, ← hv, ← ht]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : u ∈ S i <;> by_cases h' : v ∈ S i
  · have e : S i ∩ {u, v} = {u, v} := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl) <;> simp_all
    simp [e, h, h']
  · have e : S i ∩ {u, v} = {u} := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw, rfl | rfl⟩ <;> simp_all
      · rintro rfl; simp_all
    simp [e, h, h']
  · have e : S i ∩ {u, v} = {v} := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw, rfl | rfl⟩ <;> simp_all
      · rintro rfl; simp_all
    simp [e, h, h']
  · have e : S i ∩ {u, v} = ∅ := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hw, rfl | rfl⟩ <;> simp_all
    simp [e, h, h']

/-- Laws on the two sides with the same joint probability at the cut glue. -/
private lemma mem_stab_of_joint {G : SimpleGraph V} {A B : Set V} {x : V → ℚ} {u v : V}
    {τ : ℚ} (hAB : A ∪ B = Set.univ) (hK : A ∩ B = {u, v})
    (hsep : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (uA : u ∈ A) (vA : v ∈ A) (uB : u ∈ B) (vB : v ∈ B)
    (hA : ((fun a : A => x a), τ) ∈ joint (G.induce A) ⟨u, uA⟩ ⟨v, vA⟩)
    (hB : ((fun b : B => x b), τ) ∈ joint (G.induce B) ⟨u, uB⟩ ⟨v, vB⟩) : x ∈ stab G := by
  obtain ⟨I, _, p, S, hp, hp1, hSA, hS, hSm, hSt⟩ := exists_law₂ uA vA hA
  obtain ⟨J, _, q, T, hq, hq1, hTB, hT, hTm, hTt⟩ := exists_law₂ uB vB hB
  obtain ⟨w, hw, hrow, hcol, hmatch⟩ := couple (f := fun i => S i ∩ {u, v})
    (g := fun j => T j ∩ {u, v}) hp hq fun U =>
      (trace_law hp1 (hSm u uA) (hSm v vA) hSt U).trans
        (trace_law hq1 (hTm u uB) (hTm v vB) hTt U).symm
  let U := fun i j => if w i j = 0 then ∅ else S i ∪ T j
  have ok := fun i j (h : w i j ≠ 0) =>
    union_ok hsep (hSA i) (hTB j) (hS i) (hT j) (by rw [hK]; exact hmatch i j h)
  refine mem_convexHull_of_exists_fintype (s := {z | ∃ S, G.IsIndepSet S ∧ z = S.indicator 1})
    (fun ij : I × J => w ij.1 ij.2) (fun ij => (U ij.1 ij.2).indicator 1)
    (fun ij => hw _ _) ?_ ?_ ?_
  · simp_rw [Fintype.sum_prod_type, hrow, hp1]
  · rintro ⟨i, j⟩
    refine ⟨U i j, ?_, rfl⟩
    unfold U
    split
    · simp [IsIndepSet]
    · exact (ok i j ‹_›).1
  · funext a
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    simp only [Pi.smul_apply, smul_eq_mul]
    have ha : a ∈ A ∪ B := hAB.symm ▸ Set.mem_univ a
    rcases ha with ha | ha
    · refine Eq.trans (sum_left w hrow (fun i j => (U i j).indicator 1 a) _ ?_) (hSm a ha)
      intro i j h
      simp only [U, if_neg h, Set.indicator_apply, (ok i j h).2.1 a ha]
    · rw [Finset.sum_comm]
      refine Eq.trans (sum_left (fun j i => w i j) hcol (fun j i => (U i j).indicator 1 a) _ ?_)
        (hTm a ha)
      intro j i h
      simp only [U, if_neg h, Set.indicator_apply, (ok i j h).2.2 a ha]

end Joint

/-- Rows of the extended point: edges, and odd cycles through a new vertex, are enough. -/
private lemma inHStab_addPath {H : SimpleGraph V} {s t : V} (hn : ¬ H.Adj s t) (hst : s ≠ t)
    {m : ℕ} {x : V → ℚ} (hx : InHStab H x) {z : Fin m → ℚ} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hs : ∀ i : Fin m, i.val = 0 → x s + z i ≤ 1)
    (ht : ∀ i : Fin m, i.val + 1 = m → x t + z i ≤ 1)
    (hzz : ∀ i j : Fin m, i.val + 1 = j.val → z i + z j ≤ 1)
    (hc : ∀ (i : Fin m) (c : (addPath H s t m).Walk (.inr i) (.inr i)), c.IsCycle →
      Odd c.length → (c.support.tail.map (Sum.elim x z)).sum ≤ ((c.length : ℚ) - 1) / 2) :
    InHStab (addPath H s t m) (Sum.elim x z) := by
  classical
  have edge : ∀ (i : Fin m) w, (addPath H s t m).Adj (.inr i) w →
      z i + Sum.elim x z w ≤ 1 := by
    rintro i (w | j) h
    · rcases addPath_inr_inl.1 h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · simpa [add_comm] using hs i h'
      · simpa [add_comm] using ht i h'
    · rcases addPath_inr_inr.1 h with h | h
      · exact hzz i j h
      · simpa [add_comm] using hzz j i h
  have tri : ∀ (i : Fin m) v w, (addPath H s t m).Adj (.inr i) v →
      (addPath H s t m).Adj (.inr i) w → ¬ (addPath H s t m).Adj v w := by
    rintro i (v | j) (w | k) h1 h2 h3 <;>
      simp only [addPath_inl_inl, addPath_inl_inr, addPath_inr_inl, addPath_inr_inr] at h1 h2 h3
    · have := h3.ne
      rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact this rfl
      · exact hn h3
      · exact hn h3.symm
      · exact this rfl
    · have := i.2; have := k.2
      rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | exact hst h | exact hst h.symm | omega
    · have := i.2; have := j.2
      rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | exact hst h | exact hst h.symm | omega
    · omega
  refine ⟨?_, fun K hK => ?_, fun v c hcy ho => ?_⟩
  · rintro (v | i)
    · exact hx.nonneg v
    · exact (hz i).1
  · by_cases hi : ∃ i, .inr i ∈ K
    · obtain ⟨i, hi⟩ := hi
      rw [← Finset.add_sum_erase K _ hi]
      have hadj : ∀ w ∈ K.erase (.inr i), (addPath H s t m).Adj (.inr i) w := fun w hw =>
        hK hi (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
      have h1 : (K.erase (.inr i)).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
        by_contra hab
        exact tri i a b (hadj a ha) (hadj b hb)
          (hK (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)
      have : Nonempty (V ⊕ Fin m) := ⟨.inr i⟩
      obtain ⟨w, hw⟩ := Finset.card_le_one_iff_subset_singleton.1 h1
      rcases Finset.subset_singleton_iff.1 hw with h | h
      · rw [h, Finset.sum_empty, add_zero]
        exact (hz i).2
      · rw [h, Finset.sum_singleton]
        exact edge i w (hadj w (by simp [h]))
    · have hr : ∀ w ∈ K, w ∉ Set.range (Sum.inl : V → V ⊕ Fin m) → Sum.elim x z w = 0 := by
        rintro (w | i) hw h
        · exact (h ⟨w, rfl⟩).elim
        · exact (hi ⟨i, hw⟩).elim
      rw [← Finset.sum_preimage Sum.inl K Sum.inl_injective.injOn _ hr]
      refine hx.clique _ fun a ha b hb hab => ?_
      rw [Finset.mem_coe, Finset.mem_preimage] at ha hb
      exact addPath_inl_inl.1 (hK ha hb (Sum.inl_injective.ne hab))
  · by_cases hi : ∃ i, .inr i ∈ c.support
    · obtain ⟨i, hi⟩ := hi
      have e := ((c.support_rotate _ hi).perm.map (Sum.elim x z)).sum_eq
      have := hc i (c.rotate _ hi) (hcy.rotate hi) (by simpa using ho)
      rw [e] at this
      simpa using this
    · let f : H ↪g addPath H s t m := ⟨⟨Sum.inl, Sum.inl_injective⟩, addPath_inl_inl⟩
      have hr : ∀ w ∈ c.support, w ∈ Set.range f := by
        rintro (w | i) hw
        · exact ⟨w, rfl⟩
        · exact (hi ⟨i, hw⟩).elim
      obtain ⟨a, rfl⟩ := hr v c.start_mem_support
      obtain ⟨q, hq⟩ := exists_map_eq f c hr a a rfl rfl
      rw [Walk.copy_rfl_rfl] at hq
      subst hq
      rw [Walk.length_map] at ho ⊢
      rw [Walk.support_map, ← List.map_tail, List.map_map]
      exact hx.cycle a q ((Walk.isCycle_map_iff_of_injective f.injective).1 hcy) ho

/-- A walk that avoids the new vertices is a walk of `H`. -/
private lemma pull {H : SimpleGraph V} {s t a b : V} {m : ℕ} {x : V → ℚ} {z : Fin m → ℚ}
    (q : (addPath H s t m).Walk (.inl a) (.inl b)) (hq : q.IsPath)
    (h : ∀ i, .inr i ∉ q.support) : ∃ r : H.Walk a b, r.IsPath ∧ r.length = q.length ∧
      (r.support.map x).sum = (q.support.map (Sum.elim x z)).sum := by
  let f : H ↪g addPath H s t m := ⟨⟨Sum.inl, Sum.inl_injective⟩, addPath_inl_inl⟩
  have hr : ∀ w ∈ q.support, w ∈ Set.range f := by
    rintro (w | i) hw
    · exact ⟨w, rfl⟩
    · exact (h i hw).elim
  obtain ⟨r, hr⟩ := exists_map_eq f q hr a b rfl rfl
  rw [Walk.copy_rfl_rfl] at hr
  subst hr
  refine ⟨r, hq.of_map, by simp, ?_⟩
  rw [Walk.support_map, List.map_map]
  rfl

/-- Remove the last vertex of a path. -/
private lemma drop_end {G : SimpleGraph V} {x : V → ℚ} {s b t : V} (hsb : s ≠ b)
    (q : G.Walk s b) (hq : q.IsPath) (h : ∀ w ∈ q.support, G.Adj b w → w = t) :
    ∃ r : G.Walk s t, r.IsPath ∧ r.length + 1 = q.length ∧ b ∉ r.support ∧
      (∀ w ∈ r.support, w ∈ q.support) ∧
      (q.support.map x).sum = (r.support.map x).sum + x b := by
  have hn : ¬ q.Nil := Walk.not_nil_of_ne hsb
  have hs := Walk.support_dropLast_concat hn
  have hl := Walk.length_dropLast_add_one hn
  have hr := hq.dropLast
  have hnd := hq.support_nodup
  rw [← hs] at hnd
  have hsub : ∀ w ∈ q.dropLast.support, w ∈ q.support := fun w hw => by
    rw [← hs]; exact List.mem_append_left _ hw
  have ht := h _ (hsub _ (Walk.end_mem_support _)) (q.adj_penultimate hn).symm
  have hb : b ∉ q.dropLast.support := fun hm =>
    (List.nodup_append.1 hnd).2.2 b hm b (by simp) rfl
  have hsum : (q.support.map x).sum = (q.dropLast.support.map x).sum + x b := by
    rw [← hs]; simp
  generalize q.dropLast = r at *
  generalize q.penultimate = w at *
  subst ht
  exact ⟨r, hr, hl, hb, hsub, hsum⟩

/-- The rows for one new vertex. -/
private lemma row_one {H : SimpleGraph V} {s t : V} (hn : ¬ H.Adj s t) (hst : s ≠ t)
    {x : V → ℚ} (hx : InHStab H x) {z : ℚ} (h0 : 0 ≤ z) (hs : x s + z ≤ 1) (ht : x t + z ≤ 1)
    (hq : ∀ q : H.Walk s t, Odd q.length →
      (q.support.map x).sum + z ≤ ((q.length : ℚ) + 1) / 2) :
    InHStab (addPath H s t 1) (Sum.elim x fun _ => z) := by
  refine inHStab_addPath hn hst hx (fun _ => ⟨h0, by linarith [hx.nonneg s]⟩) (fun _ _ => hs)
    (fun _ _ => ht) (fun i j h => by omega) fun i c hc ho => ?_
  obtain ⟨q, hp, ha, hl, hsum⟩ := cycle_at (x := Sum.elim x fun _ => z) (s := .inl s)
    (t := .inl t) (by
      rintro (w | j) h
      · rcases addPath_inr_inl.1 h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      · have := addPath_inr_inr.1 h
        omega) c hc
  obtain ⟨r, -, hrl, hrs⟩ := pull (x := x) (z := fun _ => z) q hp fun j => by
    rwa [Subsingleton.elim j i]
  have := hq r (by rw [hrl]; rw [hl] at ho; exact (Nat.odd_add.1 ho).2 (by decide))
  rw [hsum, hl, ← hrs, ← hrl, Sum.elim_inr]
  push_cast
  linarith

/-- The rows for two new vertices. -/
private lemma row_two {H : SimpleGraph V} {s t : V} (hn : ¬ H.Adj s t) (hst : s ≠ t)
    {x : V → ℚ} (hx : InHStab H x) {z : Fin 2 → ℚ} (h0 : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hs : x s + z 0 ≤ 1) (ht : x t + z 1 ≤ 1) (hz : z 0 + z 1 ≤ 1)
    (hq : ∀ q : H.Walk s t, q.IsPath → Even q.length →
      (q.support.map x).sum + (z 0 + z 1) ≤ (q.length : ℚ) / 2 + 1) :
    InHStab (addPath H s t 2) (Sum.elim x z) := by
  refine inHStab_addPath hn hst hx h0 (fun i h => ?_) (fun i h => ?_) (fun i j h => ?_)
    fun i c hc ho => ?_
  · obtain rfl : i = 0 := Fin.ext h
    exact hs
  · obtain rfl : i = 1 := Fin.ext (by simpa using h)
    exact ht
  · obtain rfl : i = 0 := Fin.ext (by have := j.2; simp; omega)
    obtain rfl : j = 1 := Fin.ext (by simpa using h.symm)
    exact hz
  have fin : ∀ r : H.Walk s t, r.IsPath → c.length = r.length + 3 →
      (c.support.tail.map (Sum.elim x z)).sum = (r.support.map x).sum + (z 0 + z 1) →
      (c.support.tail.map (Sum.elim x z)).sum ≤ ((c.length : ℚ) - 1) / 2 := by
    intro r hr hl hsum
    have := hq r hr (by rw [hl] at ho; exact (Nat.odd_add'.1 ho).1 (by decide))
    rw [hsum, hl]
    push_cast
    linarith
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · obtain ⟨q, hp, ha, hl, hsum⟩ := cycle_at (x := Sum.elim x z) (s := .inl s)
      (t := .inr 1) (by
        rintro (w | j) h
        · rcases addPath_inr_inl.1 h with ⟨rfl, _⟩ | ⟨rfl, h'⟩
          · simp
          · simp at h'
        · have := addPath_inr_inr.1 h
          exact .inr (congrArg _ (Fin.ext (by simp at this ⊢; omega)))) c hc
    obtain ⟨r, hr, hrl, hb, hsub, hrs⟩ := drop_end (x := Sum.elim x z) (t := .inl t) (by simp)
      q hp (by
        rintro (w | j) hw h
        · rcases addPath_inr_inl.1 h with ⟨rfl, h'⟩ | ⟨rfl, _⟩
          · simp at h'
          · rfl
        · obtain rfl : j = 0 := by
            have := addPath_inr_inr.1 h
            exact Fin.ext (by simp at this ⊢; omega)
          exact (ha hw).elim)
    obtain ⟨r', hr', hl', hs'⟩ := pull (x := x) (z := z) r hr fun j => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact fun h => ha (hsub _ h)
      · exact hb
    refine fin r' hr' (by omega) ?_
    rw [hsum, hrs, hs', Sum.elim_inr, Sum.elim_inr]
    ring
  · obtain ⟨q, hp, ha, hl, hsum⟩ := cycle_at (x := Sum.elim x z) (s := .inl t)
      (t := .inr 0) (by
        rintro (w | j) h
        · rcases addPath_inr_inl.1 h with ⟨rfl, h'⟩ | ⟨rfl, _⟩
          · simp at h'
          · simp
        · have := addPath_inr_inr.1 h
          exact .inr (congrArg _ (Fin.ext (by simp at this ⊢; omega)))) c hc
    obtain ⟨r, hr, hrl, hb, hsub, hrs⟩ := drop_end (x := Sum.elim x z) (t := .inl s) (by simp)
      q hp (by
        rintro (w | j) hw h
        · rcases addPath_inr_inl.1 h with ⟨rfl, _⟩ | ⟨rfl, h'⟩
          · rfl
          · simp at h'
        · obtain rfl : j = 1 := by
            have := addPath_inr_inr.1 h
            exact Fin.ext (by simp at this ⊢; omega)
          exact (ha hw).elim)
    obtain ⟨r', hr', hl', hs'⟩ := pull (x := x) (z := z) r hr fun j => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact hb
      · exact fun h => ha (hsub _ h)
    refine fin r'.reverse hr'.reverse (by rw [Walk.length_reverse]; omega) ?_
    rw [hsum, hrs, Walk.support_reverse, List.map_reverse, List.sum_reverse, hs', Sum.elim_inr,
      Sum.elim_inr]
    ring

private lemma InHStab.le_one {G : SimpleGraph V} {x : V → ℚ} (hx : InHStab G x) (v : V) :
    x v ≤ 1 := by
  simpa using hx.clique {v} (by simp)

/-- One side: if `τ` meets the bounds from all even and odd walks of `G`, the two tests realize
the marginals with joint probability exactly `τ`. -/
private lemma side {G : SimpleGraph V} {A : Set V} {x : V → ℚ} {u v : V} {τ : ℚ}
    (hx : InHStab G x) (huv : u ≠ v) (hn : ¬ G.Adj u v) (hu : u ∈ A) (hv : v ∈ A)
    (h1 : HPerfect (addPath (G.induce A) ⟨u, hu⟩ ⟨v, hv⟩ 1))
    (h2 : HPerfect (addPath (G.induce A) ⟨u, hu⟩ ⟨v, hv⟩ 2))
    (h0 : 0 ≤ τ) (hm : x u + x v - 1 ≤ τ) (hτu : τ ≤ x u) (hτv : τ ≤ x v)
    (he : ∀ p : G.Walk u v, p.IsPath → Even p.length →
      (p.support.map x).sum - (p.length : ℚ) / 2 ≤ τ)
    (ho : ∀ q : G.Walk u v, Odd q.length →
      (q.support.map x).sum + τ ≤ ((q.length : ℚ) - 1) / 2 + x u + x v) :
    ((fun a : A => x a), τ) ∈ joint (G.induce A) ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hxA : InHStab (G.induce A) (fun a : A => x a) := hx.restrict (Embedding.induce A)
  have hn' : ¬ (G.induce A).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hn
  have huv' : (⟨u, hu⟩ : A) ≠ ⟨v, hv⟩ := fun h => huv (congrArg Subtype.val h)
  have push : ∀ q : (G.induce A).Walk ⟨u, hu⟩ ⟨v, hv⟩, ∃ r : G.Walk u v,
      (q.IsPath → r.IsPath) ∧ r.length = q.length ∧
        (r.support.map x).sum = (q.support.map fun a : A => x a).sum := fun q =>
    ⟨q.map (Embedding.induce A).toHom,
      fun h => h.map (Embedding.induce (G := G) A).injective,
      Walk.length_map _ _, (congrArg (fun l => (l.map x).sum) (Walk.support_map _ q)).trans (by
        rw [List.map_map]; rfl)⟩
  have xu := hx.le_one u
  obtain ⟨σ, hσ, hσ'⟩ := upper (τ := τ) (h1 _ (row_one hn' huv' hxA
    (z := 1 - x u - x v + τ) (by linarith) (by dsimp only; linarith) (by dsimp only; linarith)
    fun q hq => by
      obtain ⟨r, -, hl, hs⟩ := push q
      have := ho r (by rwa [hl])
      rw [hs, hl] at this
      linarith))
  obtain ⟨ρ, hρ, hρ'⟩ := lower (τ := τ) (z := ![1 - x u, x u - τ]) (by simp) (h2 _
    (row_two hn' huv' hxA (z := ![1 - x u, x u - τ])
      (by
        intro i
        have := hx.nonneg u
        fin_cases i <;> constructor <;> simp <;> linarith)
      (by simp) (by simp; linarith) (by simp; linarith) fun q hq hq' => by
        obtain ⟨r, hr, hl, hs⟩ := push q
        have := he r (hr hq) (by rwa [hl])
        rw [hs, hl] at this
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith))
  exact joint_between hρ hσ hρ' hσ'

/-- **Gluing across a nonadjacent two-vertex cut.** If both sides stay h-perfect after adding a
`u`–`v` path with one new vertex, and after adding one with two, then `G` is h-perfect. -/
theorem HPerfect.of_two_cut [Finite V] {G : SimpleGraph V} {A B : Set V} {u v : V}
    (hAB : A ∪ B = Set.univ) (hK : A ∩ B = {u, v}) (huv : u ≠ v) (hn : ¬ G.Adj u v)
    (hsep : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (uA : u ∈ A) (vA : v ∈ A) (uB : u ∈ B) (vB : v ∈ B)
    (hA : ∀ m ∈ ({1, 2} : Set ℕ), HPerfect (addPath (G.induce A) ⟨u, uA⟩ ⟨v, vA⟩ m))
    (hB : ∀ m ∈ ({1, 2} : Set ℕ), HPerfect (addPath (G.induce B) ⟨u, uB⟩ ⟨v, vB⟩ m)) :
    HPerfect G := by
  intro x hx
  let _ := Fintype.ofFinite V
  -- the largest lower bound on the joint probability, over both sides at once
  let F : Set ℚ := {r | ∃ p : G.Walk u v, p.IsPath ∧ Even p.length ∧
    r = (p.support.map x).sum - (p.length : ℚ) / 2}
  have hF : F.Finite := by
    refine ((List.finite_length_le V (Fintype.card V)).image
      fun l => (l.map x).sum - ((l.length : ℚ) - 1) / 2).subset ?_
    rintro _ ⟨p, hp, -, rfl⟩
    refine ⟨p.support, ?_, by simp⟩
    have := hp.length_lt
    simp only [Set.mem_ofPred_eq, Walk.length_support]
    omega
  obtain ⟨τ, hτ, hmax⟩ := Set.exists_max_image (insert 0 (insert (x u + x v - 1) F)) id
    ((hF.insert _).insert _) ⟨0, by simp⟩
  have h0 : 0 ≤ τ := hmax 0 (by simp)
  have hm : x u + x v - 1 ≤ τ := hmax _ (by simp)
  have he : ∀ p : G.Walk u v, p.IsPath → Even p.length →
      (p.support.map x).sum - (p.length : ℚ) / 2 ≤ τ := fun p hp hp' =>
    hmax _ (.inr (.inr ⟨p, hp, hp', rfl⟩))
  have key : τ ≤ x u ∧ τ ≤ x v ∧ ∀ q : G.Walk u v, Odd q.length →
      (q.support.map x).sum + τ ≤ ((q.length : ℚ) - 1) / 2 + x u + x v := by
    have xu := hx.le_one u
    have xv := hx.le_one v
    have xu' := hx.nonneg u
    have xv' := hx.nonneg v
    rcases hτ with rfl | rfl | ⟨p, -, hp, rfl⟩
    · exact ⟨xu', xv', fun q hq => by linarith [(odd_sum_le hx q hq).2]⟩
    · exact ⟨by linarith, by linarith, fun q hq => by linarith [(odd_sum_le hx q hq).1]⟩
    · have := even_sum_le hx p hp
      exact ⟨by linarith [this.1], by linarith [this.2],
        fun q hq => by linarith [even_odd_row hx p q hp hq]⟩
  exact mem_stab_of_joint hAB hK hsep uA vA uB vB
    (side hx huv hn uA vA (hA 1 (by simp)) (hA 2 (by simp)) h0 hm key.1 key.2.1 he key.2.2)
    (side hx huv hn uB vB (hB 1 (by simp)) (hB 2 (by simp)) h0 hm key.1 key.2.1 he key.2.2)

end ErdosSwarm.Erdos530HPerfect
