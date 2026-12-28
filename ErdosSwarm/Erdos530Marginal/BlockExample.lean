import ErdosSwarm.Erdos30Limsup
import ErdosSwarm.Erdos530HPerfectPieces
import ErdosSwarm.Erdos530Marginal.CliqueTight

/-!
# Blocks on a Sidon set: many disjoint independent Sidon sets in a clique-tight graph

Erdős #530 P9ez. By P9ey, the conditional `1/√2` theorem needs its deletion hypothesis only for
leaves that contain `K` disjoint independent Sidon sets with at least `√(K/2) √M` sites in total.
This file shows that the constant `√(K/2)` is reached by a graph that needs no deletion.

Take a Sidon set `B` and the blocks `2 K s + r`, `s ∈ B`, `0 ≤ r < K`, and join two sites when they
lie in the same block. The `K` residue classes are disjoint independent Sidon sets, every
nontrivial additive relation `x + y = z + w` contains an edge, and the graph is a disjoint union of
cliques, so the clique rows are tight.

* `mem_stab_of_blocks`: the clique rows suffice for a disjoint union of cliques;
* `adj_of_add_eq_add`: every nontrivial additive relation contains an edge;
* `exists_blocks`: the example inside `[1, 2 K (n + 1)]` with `K h(n)` sites, `h(n)` the largest
  size of a Sidon subset of `[1, n]`;
* `frequently_blocks`: for infinitely many `M` this gives `√(K/2) √M - K` sites inside `[1, M]`.

**Not Lean-checked:** that the final refinement produces this graph.
-/

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530HPerfect

/-- If adjacency means lying in the same fibre of `f`, then a nonnegative point that satisfies the
clique rows is a convex combination of independent sets. -/
theorem mem_stab_of_blocks {V W : Type*} [Finite V] [LinearOrder V] {G : SimpleGraph V} {f : V → W}
    (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ f u = f v) {x : V → ℚ} (h0 : ∀ v, 0 ≤ x v)
    (h1 : ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, x v ≤ 1) : x ∈ stab G := by
  classical
  cases nonempty_fintype V
  obtain ⟨N, hN, m, hm⟩ := exists_common_den x
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have hm0 : ∀ v, 0 ≤ m v := fun v => by
    exact_mod_cast (hm v).symm ▸ mul_nonneg hN'.le (h0 v)
  have hrow : ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, m v ≤ N := fun K hK => by
    have : (N : ℚ) * ∑ v ∈ K, x v ≤ N := mul_le_of_le_one_right hN'.le (h1 K hK)
    rw [mul_sum, sum_congr rfl fun v _ => hm v] at this
    exact_mod_cast this
  -- the arcs of one block follow each other
  let s (v : V) : ℤ := ∑ w ∈ univ.filter (fun w => f w = f v ∧ w < v), m w
  have key : ∀ u v, u < v → f u = f v → s u + m u ≤ s v ∧ s v - s u + m v ≤ N := by
    intro u v huv hf
    have hu : u ∉ univ.filter (fun w => f w = f u ∧ w < u) := by simp
    have hv : v ∉ univ.filter (fun w => f w = f v ∧ w < v) := by simp
    have hsu : 0 ≤ s u := sum_nonneg fun w _ => hm0 w
    constructor
    · rw [add_comm, ← sum_insert hu]
      refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => hm0 w
      rcases mem_insert.1 hw with rfl | hw
      · simp [hf, huv]
      · obtain ⟨-, h2, h3⟩ := mem_filter.1 hw
        simp [h2.trans hf, h3.trans huv]
    · have := hrow (insert v (univ.filter fun w => f w = f v ∧ w < v)) fun a ha b hb hab => by
        refine (hG a b).2 ⟨hab, ?_⟩
        have e : ∀ c ∈ insert v (univ.filter fun w => f w = f v ∧ w < v), f c = f v := by
          intro c hc
          rcases mem_insert.1 hc with rfl | hc
          · rfl
          · exact (mem_filter.1 hc).2.1
        exact (e a ha).trans (e b hb).symm
      rw [sum_insert hv] at this
      change m v + s v ≤ N at this
      linarith
  refine mem_stab_of_arcs hN m s hm0 (fun v => ?_) hm fun u v huv => ?_
  · simpa using hrow {v} (by simp)
  · obtain ⟨hne, hf⟩ := (hG u v).1 huv
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨h1, h2⟩ := key u v h hf
      exact Or.inl ⟨s v - s u, by rw [add_sub_cancel], by linarith, h2⟩
    · obtain ⟨h1, h2⟩ := key v u h hf.symm
      exact Or.inr ⟨s u - s v, by rw [add_sub_cancel], by linarith, h2⟩

/-- Two sites are joined when they lie in the same interval of length `2 K`. -/
def blockGraph (K : ℕ) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ x / (2 * K) = y / (2 * K)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The sites `2 K s + r` for `s ∈ B`. -/
def blockClass (K : ℕ) (B : Finset ℕ) (r : ℕ) : Finset ℕ := B.image fun s => 2 * K * s + r

theorem block_div {K r : ℕ} (hr : r < K) (s : ℕ) : (2 * K * s + r) / (2 * K) = s := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

theorem mem_blockClass {K : ℕ} {B : Finset ℕ} {r x : ℕ} :
    x ∈ blockClass K B r ↔ ∃ s ∈ B, 2 * K * s + r = x := mem_image

/-- A relation between four sites is a relation between their blocks. -/
theorem block_add {K s t u v a b c d : ℕ} (ha : a < K) (hb : b < K) (hc : c < K) (hd : d < K)
    (h : 2 * K * s + a + (2 * K * t + b) = 2 * K * u + c + (2 * K * v + d)) : s + t = u + v := by
  have h' : 2 * K * (s + t) + (a + b) = 2 * K * (u + v) + (c + d) := by linarith
  have e := congrArg (· / (2 * K)) h'
  simpa only [Nat.mul_add_div (by omega : 0 < 2 * K), Nat.div_eq_of_lt (by omega : a + b < 2 * K),
    Nat.div_eq_of_lt (by omega : c + d < 2 * K), add_zero] using e

/-- Every nontrivial additive relation between sites of the blocks contains an edge. -/
theorem adj_of_add_eq_add {K : ℕ} {B : Finset ℕ} (hB : IsSidon (B : Set ℕ)) {x y z w : ℕ}
    (hx : ∃ r < K, x ∈ blockClass K B r) (hy : ∃ r < K, y ∈ blockClass K B r)
    (hz : ∃ r < K, z ∈ blockClass K B r) (hw : ∃ r < K, w ∈ blockClass K B r)
    (h : x + y = z + w) (hxz : x ≠ z) (hxw : x ≠ w) :
    (blockGraph K).Adj x z ∨ (blockGraph K).Adj x w := by
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨b, hb, hy⟩ := hy
  obtain ⟨c, hc, hz⟩ := hz
  obtain ⟨d, hd, hw⟩ := hw
  obtain ⟨s, hs, rfl⟩ := mem_blockClass.1 hx
  obtain ⟨t, ht, rfl⟩ := mem_blockClass.1 hy
  obtain ⟨u, hu, rfl⟩ := mem_blockClass.1 hz
  obtain ⟨v, hv, rfl⟩ := mem_blockClass.1 hw
  rcases hB s hs u hu t ht v hv (block_add ha hb hc hd h) with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl ⟨hxz, by rw [block_div ha, block_div hc]⟩
  · exact Or.inr ⟨hxw, by rw [block_div ha, block_div hd]⟩

theorem isSidon_blockClass {K : ℕ} {B : Finset ℕ} (hB : IsSidon (B : Set ℕ)) {r : ℕ}
    (hr : r < K) : IsSidon (blockClass K B r : Set ℕ) := by
  intro x hx y hy z hz w hw h
  obtain ⟨s, hs, rfl⟩ := mem_blockClass.1 hx
  obtain ⟨t, ht, rfl⟩ := mem_blockClass.1 hy
  obtain ⟨u, hu, rfl⟩ := mem_blockClass.1 hz
  obtain ⟨v, hv, rfl⟩ := mem_blockClass.1 hw
  rcases hB s hs t ht u hu v hv (block_add hr hr hr hr h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Inside `[1, 2 K (n + 1)]` there are `K` disjoint Sidon sets of `h(n)` sites each, independent
in the block graph, whose union contains no nontrivial additive relation without an edge, and on
their union the clique rows are tight in every box. -/
theorem exists_blocks (K n : ℕ) :
    ∃ S : Fin K → Finset ℕ,
      (∀ i, S i ⊆ Icc 1 (2 * K * (n + 1)) ∧ IsSidon (S i : Set ℕ) ∧
        (blockGraph K).IsIndepSet (S i : Set ℕ) ∧ (S i).card = _root_.Erdos30.h n) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∀ x ∈ univ.biUnion S, ∀ y ∈ univ.biUnion S, ∀ z ∈ univ.biUnion S, ∀ w ∈ univ.biUnion S,
        x + y = z + w → x ≠ z → x ≠ w → (blockGraph K).Adj x z ∨ (blockGraph K).Adj x w) ∧
      ∀ δ : ℚ, CliqueTight δ ((blockGraph K).induce (univ.biUnion S : Set ℕ)) := by
  obtain ⟨B, hBn, hB, hBc⟩ := Erdos30.exists_eq_h n
  have hU : ∀ x ∈ univ.biUnion (fun i : Fin K => blockClass K B i),
      ∃ r < K, x ∈ blockClass K B r := fun x hx => by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
    exact ⟨i, i.2, hi⟩
  refine ⟨fun i => blockClass K B i, fun i => ⟨fun x hx => ?_, isSidon_blockClass hB i.2, ?_, ?_⟩,
    fun i j hij => disjoint_left.2 fun x hx hy => ?_,
    fun x hx y hy z hz w hw => adj_of_add_eq_add hB (hU x hx) (hU y hy) (hU z hz) (hU w hw),
    fun δ x h0 _ h1 => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := mem_blockClass.1 hx
    obtain ⟨h1, h2⟩ := mem_Icc.1 (hBn hs)
    have hi := i.2
    have h3 : 2 * K * 1 ≤ 2 * K * s := Nat.mul_le_mul_left _ h1
    have h4 : 2 * K * s ≤ 2 * K * n := Nat.mul_le_mul_left _ h2
    rw [mem_Icc, mul_add]
    omega
  · intro x hx y hy hxy h
    obtain ⟨s, hs, rfl⟩ := mem_blockClass.1 hx
    obtain ⟨t, ht, rfl⟩ := mem_blockClass.1 hy
    have := h.2
    rw [block_div i.2, block_div i.2] at this
    exact hxy (by rw [this])
  · have hK : 0 < K := i.pos
    change (B.image fun s => 2 * K * s + (i : ℕ)).card = _
    rw [card_image_of_injective, hBc]
    intro s t h
    have : 2 * K * s = 2 * K * t := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · obtain ⟨s, hs, rfl⟩ := mem_blockClass.1 hx
    obtain ⟨t, ht, h⟩ := mem_blockClass.1 hy
    have e := congrArg (· % (2 * K)) h
    have hi := i.2
    have hj := j.2
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : (j : ℕ) < 2 * K),
      Nat.mod_eq_of_lt (by omega : (i : ℕ) < 2 * K)] at e
    exact hij (Fin.ext e.symm)
  · refine mem_stab_of_blocks (f := fun v => (v.1 : ℕ) / (2 * K)) (fun u v => ?_) h0 h1
    exact and_congr_left' (not_congr Subtype.ext_iff.symm)

/-- **The constant `√(K/2)` is reached without any deletion.** For infinitely many `M` the interval
`[1, M]` contains `K` disjoint Sidon sets with at least `√(K/2) √M - K` sites in total, independent
in a graph whose clique rows are tight on their union and which has an edge in every nontrivial
additive relation between their sites. -/
theorem frequently_blocks {K : ℕ} (hK : 0 < K) : ∃ᶠ M : ℕ in atTop,
    ∃ (G : SimpleGraph ℕ) (S : Fin K → Finset ℕ),
      (∀ i, S i ⊆ Icc 1 M ∧ IsSidon (S i : Set ℕ) ∧ G.IsIndepSet (S i : Set ℕ)) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      Real.sqrt (K / 2) * Real.sqrt M - K ≤ ∑ i, ((S i).card : ℝ) ∧
      (∀ x ∈ univ.biUnion S, ∀ y ∈ univ.biUnion S, ∀ z ∈ univ.biUnion S, ∀ w ∈ univ.biUnion S,
        x + y = z + w → x ≠ z → x ≠ w → G.Adj x z ∨ G.Adj x w) ∧
      ∀ δ : ℚ, CliqueTight δ (G.induce (univ.biUnion S : Set ℕ)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine frequently_atTop.2 fun a => ?_
  obtain ⟨n, han, hn⟩ := frequently_atTop.1 Erdos30.frequently_sqrt_le_h a
  obtain ⟨S, hS, hd, hadd, ht⟩ := exists_blocks K n
  refine ⟨2 * K * (n + 1), by nlinarith, blockGraph K, S,
    fun i => ⟨(hS i).1, (hS i).2.1, (hS i).2.2.1⟩, hd, ?_, hadd, ht⟩
  rw [sum_congr rfl fun i _ => by rw [(hS i).2.2.2], sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Real.sqrt_mul (by positivity)]
  have e : (K : ℝ) / 2 * ((2 * K * (n + 1) : ℕ) : ℝ) = K ^ 2 * (n + 1) := by
    push_cast
    ring
  have h1 : Real.sqrt (n + 1) ≤ Real.sqrt n + 1 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hK0.le]
  nlinarith

end ErdosSwarm.Erdos530Marginal
