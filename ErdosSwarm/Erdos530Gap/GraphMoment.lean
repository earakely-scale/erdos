import ErdosSwarm.Erdos530Gap.CoverDeletion
import ErdosSwarm.Erdos530Gap.DeletionKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The graph exponential moment (Lemma 2 of `upper-threshold/NOTES.md` §5)

For a finite graph `G` on `n` vertices and a random vertex set `S` keeping each vertex
independently with probability `q`, we prove

  `E[y ^ α(G[S])] ≤ (A² / B) ^ α(G) * (B / A) ^ n`,  `A = 1 − q + q y`,
  `B = (1 − q)² + (1 − (1 − q)²) y`,

for `0 < q < 1 < y` (`graph_exponential_moment`), as a finite Bernoulli sum.

The core is the cover form `E_p[s ^ τ(G[S])] ≤ (1 − (1 − s) p²) ^ τ(G)` for `0 < p ≤ 1`,
`0 ≤ s ≤ 1` (`cover_moment_le`). Along the curve `σ(t) = 1 − (1 − s) p² / t²`, `t ∈ [p, 1]`,
the function `g(t) = E_t[σ(t) ^ τ(G[S])]` is nondecreasing: its derivative times `t` is
`∑_T w_t(T) (∑_{v ∈ T} (σ^τ(T) − σ^τ(T − v)) + 2 τ(T) σ^(τ(T)−1) (1 − σ))`, and each bracket
is nonnegative because deleting a vertex lowers `τ` by at most one and at most `2 τ(T)`
vertices lower it (the accepted lemmas of `CoverDeletion.lean`). Then `g(p)` is the left side
and `g(1) = σ(1) ^ τ(G)` the right side. The `α`-form follows by tilting with `y ^ |S|`,
`α = |S| − τ`, `p = q y / A`, `s = 1 / y`, and `A² − (1 − 1/y)(q y)² = B`.

Lean-checked and unconditional; a supporting lemma, not a bound on `ℓ(N)`.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The vertex cover number of the induced subgraph on `S`, in `ℕ`. -/
noncomputable def coverOn (S : Finset V) : ℕ := (G.induce (S : Set V)).vertexCoverNum.toNat

omit [Fintype V] in
/-- Deleting `v` inside `G[T]` gives a subgraph of `G[T ∖ {v}]`. -/
theorem induce_compl_cover_le_coverOn_erase [DecidableEq V] {T : Finset V} {v : V}
    (hv : v ∈ T) :
    ((G.induce (T : Set V)).induce ({⟨v, hv⟩}ᶜ : Set (T : Set V))).vertexCoverNum.toNat ≤
      coverOn G (T.erase v) := by
  let f : (G.induce (T : Set V)).induce ({⟨v, hv⟩}ᶜ : Set (T : Set V)) →g
      G.induce ((T.erase v : Finset V) : Set V) :=
    { toFun := fun x => ⟨x.1.1, by
        have h1 := x.1.2
        have h2 := x.2
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at h2
        simp only [coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨h1, fun h => h2 (Subtype.ext h)⟩⟩
      map_rel' := fun h => by simpa using h }
  have hf : Function.Injective f := by
    intro x y h
    have : (f x).1 = (f y).1 := by rw [h]
    exact Subtype.ext (Subtype.ext this)
  have : Finite (T.erase v : Set V) := Finite.of_fintype _
  exact ENat.toNat_le_toNat (IsContained.vertexCoverNum_le_vertexCoverNum ⟨⟨f, hf⟩⟩)
    vertexCoverNum_ne_top_of_finite

omit [Fintype V] in
/-- Deleting a vertex of `T` lowers `τ(G[T])` by at most one. -/
theorem coverOn_le_coverOn_erase_add_one [DecidableEq V] {T : Finset V} {v : V}
    (hv : v ∈ T) : coverOn G T ≤ coverOn G (T.erase v) + 1 :=
  (vertexCoverNum_le_induce_compl_add_one (G.induce (T : Set V)) ⟨v, hv⟩).trans
    (Nat.add_le_add_right (induce_compl_cover_le_coverOn_erase G hv) 1)

omit [Fintype V] in
/-- At most `2 τ(G[T])` vertices of `T` lower `τ(G[T])` when deleted. -/
theorem card_lowering_le [DecidableEq V] (T : Finset V) :
    (T.filter fun v => coverOn G (T.erase v) < coverOn G T).card ≤ 2 * coverOn G T := by
  have h := card_cover_lowering_le (G.induce (T : Set V))
  refine le_trans ?_ h
  refine le_trans (card_le_card ?_) (card_map (Function.Embedding.subtype _)).le
  intro v hv
  rw [mem_filter] at hv
  rw [mem_map]
  refine ⟨⟨v, hv.1⟩, ?_, rfl⟩
  rw [mem_filter]
  exact ⟨mem_univ _, lt_of_le_of_lt (induce_compl_cover_le_coverOn_erase G hv.1) hv.2⟩

/-- The cover number of `G[V]` is that of `G`. -/
theorem coverOn_univ : coverOn G (univ : Finset V) = G.vertexCoverNum.toNat := by
  unfold coverOn
  rw [coe_univ, vertexCoverNum_congr (induceUnivIso G)]

omit [Fintype V] in
/-- The bracket in `t g'(t)` is nonnegative: each deletion that lowers `τ(G[T])` lowers it by
exactly one, and at most `2 τ(G[T])` deletions lower it. -/
theorem bracket_nonneg [DecidableEq V] (T : Finset V) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    0 ≤ ∑ v ∈ T, (σ ^ coverOn G T - σ ^ coverOn G (T.erase v)) +
      2 * (coverOn G T : ℝ) * σ ^ (coverOn G T - 1) * (1 - σ) := by
  set m := coverOn G T with hm
  have key : ∀ v ∈ T, (if coverOn G (T.erase v) < m then -(σ ^ (m - 1) * (1 - σ)) else 0) ≤
      σ ^ m - σ ^ coverOn G (T.erase v) := by
    intro v hv
    have hle := coverOn_le_coverOn_erase_add_one G hv
    split_ifs with hlt
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have heq : coverOn G (T.erase v) = k := by omega
      rw [heq, hk, Nat.add_sub_cancel, pow_succ]
      nlinarith
    · have := pow_le_pow_of_le_one h0 h1 (not_lt.mp hlt)
      linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard := card_lowering_le G T
  have hc : ((T.filter fun v => coverOn G (T.erase v) < m).card : ℝ) ≤ 2 * m := by
    exact_mod_cast hcard
  have hnn : 0 ≤ σ ^ (m - 1) * (1 - σ) := mul_nonneg (pow_nonneg h0 _) (by linarith)
  nlinarith

/-- Reindexing `(S, v ∉ S)` as `(T, v ∈ T)` with `T = S ∪ {v}`. -/
theorem sum_compl_reindex [DecidableEq V] (t : ℝ) (φ : Finset V → ℝ) :
    ∑ S : Finset V, ((Fintype.card V - S.card : ℕ) : ℝ) *
        (t ^ (S.card + 1) * (1 - t) ^ (Fintype.card V - S.card - 1)) * φ S =
      ∑ T : Finset V, ∑ v ∈ T,
        t ^ T.card * (1 - t) ^ (Fintype.card V - T.card) * φ (T.erase v) := by
  set n := Fintype.card V
  let h : Finset V → V → ℝ := fun T v => t ^ T.card * (1 - t) ^ (n - T.card) * φ (T.erase v)
  have hL : ∀ S : Finset V, ((n - S.card : ℕ) : ℝ) *
      (t ^ (S.card + 1) * (1 - t) ^ (n - S.card - 1)) * φ S =
        ∑ v : V, if v ∉ S then h (insert v S) v else 0 := by
    intro S
    rw [← Finset.sum_filter]
    have hfc : (univ.filter fun v => v ∉ S) = Sᶜ := by ext; simp
    rw [hfc]
    have : ∀ v ∈ Sᶜ, h (insert v S) v =
        t ^ (S.card + 1) * (1 - t) ^ (n - S.card - 1) * φ S := by
      intro v hv
      rw [mem_compl] at hv
      simp only [h, card_insert_of_notMem hv, erase_insert hv]
      congr 3
    rw [sum_congr rfl this, sum_const, card_compl, nsmul_eq_mul]
    ring
  have hR : ∀ T : Finset V, ∑ v ∈ T, h T v = ∑ v : V, if v ∈ T then h T v else 0 := by
    intro T
    rw [← Finset.sum_filter]
    congr 1
    ext; simp
  simp only [hL]
  change _ = ∑ T : Finset V, ∑ v ∈ T, h T v
  simp only [hR]
  rw [sum_comm, sum_comm (f := fun T v => if v ∈ T then h T v else 0)]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (insert v) (fun T => T.erase v) ?_ ?_ ?_ ?_ ?_
  · intro S hS; simp
  · intro T hT; simp
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    exact erase_insert hS
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    exact insert_erase hT
  · intro S hS; rfl

theorem natCast_mul_pow_pred_mul (t : ℝ) (k : ℕ) :
    (k : ℝ) * t ^ (k - 1) * t = k * t ^ k := by
  cases k with
  | zero => simp
  | succ k => simp [pow_succ]; ring

/-- The cover form of the graph exponential moment:
`E_p[s ^ τ(G[S])] ≤ (1 − (1 − s) p²) ^ τ(G)` for `0 < p ≤ 1` and `0 ≤ s ≤ 1`. -/
theorem cover_moment_le [DecidableEq V] {p s : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ S : Finset V, p ^ S.card * (1 - p) ^ (Fintype.card V - S.card) * s ^ coverOn G S ≤
      (1 - (1 - s) * p ^ 2) ^ G.vertexCoverNum.toNat := by
  set n := Fintype.card V
  set a := (1 - s) * p ^ 2 with ha
  have ha0 : 0 ≤ a := mul_nonneg (by linarith) (sq_nonneg p)
  let σ : ℝ → ℝ := fun t => 1 - a * (t ^ 2)⁻¹
  let σ' : ℝ → ℝ := fun t => -(a * (-(↑2 * t ^ (2 - 1)) / (t ^ 2) ^ 2))
  have hσ : ∀ t, t ≠ 0 → HasDerivAt σ (σ' t) t := fun t ht =>
    (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul a).const_sub 1
  have hσ' : ∀ t, t ≠ 0 → t * σ' t = 2 * (1 - σ t) := by
    intro t ht
    simp only [σ, σ']
    field_simp
    ring
  let g : ℝ → ℝ := fun t =>
    ∑ S : Finset V, t ^ S.card * (1 - t) ^ (n - S.card) * σ t ^ coverOn G S
  let D : Finset V → ℝ → ℝ := fun S t =>
    (↑S.card * t ^ (S.card - 1) * (1 - t) ^ (n - S.card) +
      t ^ S.card * (↑(n - S.card) * (1 - t) ^ (n - S.card - 1) * -1)) * σ t ^ coverOn G S +
    t ^ S.card * (1 - t) ^ (n - S.card) *
      (↑(coverOn G S) * σ t ^ (coverOn G S - 1) * σ' t)
  have hg : ∀ t, t ≠ 0 → HasDerivAt g (∑ S : Finset V, D S t) t := by
    intro t ht
    have := HasDerivAt.fun_sum (u := univ)
      (A := fun S t => t ^ S.card * (1 - t) ^ (n - S.card) * σ t ^ coverOn G S)
      (fun S _ => ((hasDerivAt_pow S.card t).mul
        (((hasDerivAt_id t).const_sub 1).pow (n - S.card))).mul ((hσ t ht).pow (coverOn G S)))
    refine this.congr_deriv (sum_congr rfl fun S _ => ?_)
    simp only [D, id, Pi.mul_apply, Pi.pow_apply]
  -- the derivative is nonnegative on `(p, 1)`
  have hσ_ge : ∀ t, p ≤ t → s ≤ σ t := by
    intro t ht
    have htp : 0 < t := lt_of_lt_of_le hp0 ht
    simp only [σ, ha]
    have : (1 - s) * p ^ 2 * (t ^ 2)⁻¹ ≤ 1 - s := by
      rw [mul_assoc]
      refine mul_le_of_le_one_right (by linarith) ?_
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_left₀ hp0.le ht 2
    linarith
  have hσ_le : ∀ t, 0 < t → σ t ≤ 1 := by
    intro t ht
    simp only [σ]
    have : 0 ≤ a * (t ^ 2)⁻¹ := mul_nonneg ha0 (by positivity)
    linarith
  have hderiv : ∀ t ∈ Set.Ioo p 1, 0 ≤ ∑ S : Finset V, D S t := by
    rintro t ⟨htp, ht1⟩
    have ht0 : 0 < t := hp0.trans htp
    have hs_t : 0 ≤ σ t := hs0.trans (hσ_ge t htp.le)
    have hs_1 : σ t ≤ 1 := hσ_le t ht0
    set x := σ t
    have e1 : ∀ S : Finset V, t * D S t =
        S.card * (t ^ S.card * (1 - t) ^ (n - S.card)) * x ^ coverOn G S -
          ((n - S.card : ℕ) : ℝ) * (t ^ (S.card + 1) * (1 - t) ^ (n - S.card - 1)) *
            x ^ coverOn G S +
          t ^ S.card * (1 - t) ^ (n - S.card) *
            (2 * (coverOn G S : ℝ) * x ^ (coverOn G S - 1) * (1 - x)) := by
      intro S
      have h1 := natCast_mul_pow_pred_mul t S.card
      have h2 := hσ' t ht0.ne'
      calc t * D S t =
          (↑S.card * t ^ (S.card - 1) * t) * (1 - t) ^ (n - S.card) * x ^ coverOn G S -
            ↑(n - S.card) * (t ^ S.card * t) * (1 - t) ^ (n - S.card - 1) * x ^ coverOn G S +
            t ^ S.card * (1 - t) ^ (n - S.card) *
              (↑(coverOn G S) * x ^ (coverOn G S - 1) * (t * σ' t)) := by
            simp only [D, x]; ring
        _ = _ := by rw [h1, h2, ← pow_succ]; ring
    have e2 : ∑ S : Finset V, t * D S t =
        ∑ T : Finset V, t ^ T.card * (1 - t) ^ (n - T.card) *
          (∑ v ∈ T, (x ^ coverOn G T - x ^ coverOn G (T.erase v)) +
            2 * (coverOn G T : ℝ) * x ^ (coverOn G T - 1) * (1 - x)) := by
      simp only [e1, sum_add_distrib, sum_sub_distrib]
      rw [sum_compl_reindex t (fun S => x ^ coverOn G S)]
      simp only [mul_add, mul_sum, mul_sub, sum_add_distrib, sum_sub_distrib]
      congr 1
      · congr 1
        refine sum_congr rfl fun T _ => ?_
        rw [sum_const, nsmul_eq_mul]
        ring
    have hnn : 0 ≤ ∑ S : Finset V, t * D S t := by
      rw [e2]
      refine sum_nonneg fun T _ => mul_nonneg (by
        have : 0 ≤ 1 - t := by linarith
        positivity) (bracket_nonneg G T hs_t hs_1)
    rw [← mul_sum] at hnn
    exact (mul_nonneg_iff_of_pos_left ht0).mp hnn
  have hmono : MonotoneOn g (Set.Icc p 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => ∑ S : Finset V, D S t)
      (convex_Icc p 1) ?_ ?_ ?_
    · intro t ht
      exact (hg t (hp0.trans_le ht.1).ne').continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg t (hp0.trans ht.1).ne').hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact hderiv t ht
  have hgp : g p = ∑ S : Finset V, p ^ S.card * (1 - p) ^ (n - S.card) * s ^ coverOn G S := by
    have : σ p = s := by
      simp only [σ, ha]
      field_simp
      ring
    simp only [g, this]
  have hg1 : g 1 = (1 - a) ^ G.vertexCoverNum.toNat := by
    simp only [g, σ, one_pow, inv_one, mul_one, sub_self, one_mul]
    rw [sum_eq_single univ]
    · rw [card_univ, Nat.sub_self, pow_zero, one_mul, coverOn_univ]
    · intro S _ hS
      have : S.card < n := (card_lt_iff_ne_univ S).mpr hS
      rw [zero_pow (by omega), zero_mul]
    · simp
  have := hmono ⟨le_rfl, hp1⟩ ⟨hp1, le_rfl⟩ hp1
  rw [hgp, hg1] at this
  exact this

/-- **Graph exponential moment** (Lemma 2 of `upper-threshold/NOTES.md` §5). For independent
retention with probability `q`, `E[y ^ α(G_q)] ≤ (A² / B) ^ α(G) * (B / A) ^ n`, with
`A = 1 − q + q y` and `B = (1 − q)² + (1 − (1 − q)²) y`. No assumption on `2 α(G)` versus `n`. -/
theorem graph_exponential_moment [DecidableEq V] {q y : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hy : 1 < y) :
    let A := 1 - q + q * y
    let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * y
    ∑ S : Finset V, q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) *
        y ^ (G.induce (S : Set V)).indepNum
      ≤ (A ^ 2 / B) ^ G.indepNum * (B / A) ^ Fintype.card V := by
  intro A B
  set n := Fintype.card V
  have hy0 : 0 < y := by linarith
  have hA : 0 < A := by
    have : 0 < q * (y - 1) := mul_pos hq0 (by linarith)
    simp only [A]; linarith
  have hB : 0 < B := by
    have h1 : 0 < (1 - q) ^ 2 := by have : 0 < 1 - q := by linarith
                                    positivity
    have h2 : 0 ≤ (1 - (1 - q) ^ 2) * y := by
      refine mul_nonneg ?_ hy0.le
      nlinarith
    simp only [B]; linarith
  set p := q * y / A with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hA]
    simp only [A]; linarith
  have h1p : 1 - p = (1 - q) / A := by
    rw [hp]; field_simp; simp only [A]; ring
  set s := y⁻¹ with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hy.le
  have hmain := cover_moment_le G hp0 hp1 hs0 hs1
  -- tilt each term
  have hterm : ∀ S : Finset V, q ^ S.card * (1 - q) ^ (n - S.card) *
      y ^ (G.induce (S : Set V)).indepNum =
        A ^ n * (p ^ S.card * (1 - p) ^ (n - S.card) * s ^ coverOn G S) := by
    intro S
    have hsum : (G.induce (S : Set V)).indepNum + coverOn G S = S.card := by
      have := indepNum_add_vertexCoverNum (G.induce (S : Set V))
      simpa [coverOn] using this
    have hk : S.card ≤ n := card_le_univ S
    have hyk : y ^ S.card = y ^ (G.induce (S : Set V)).indepNum * y ^ coverOn G S := by
      rw [← pow_add, hsum]
    have hAn : A ^ n = A ^ S.card * A ^ (n - S.card) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    have hys : y ^ coverOn G S * s ^ coverOn G S = 1 := by
      rw [← mul_pow, hs, mul_inv_cancel₀ hy0.ne', one_pow]
    rw [h1p, hp, hAn, div_pow, div_pow]
    have hA1 : A ^ S.card ≠ 0 := pow_ne_zero _ hA.ne'
    have hA2 : A ^ (n - S.card) ≠ 0 := pow_ne_zero _ hA.ne'
    field_simp
    calc q ^ S.card * (1 - q) ^ (n - S.card) * y ^ (G.induce (S : Set V)).indepNum
        = q ^ S.card * (1 - q) ^ (n - S.card) * y ^ (G.induce (S : Set V)).indepNum *
            (y ^ coverOn G S * s ^ coverOn G S) := by rw [hys, mul_one]
      _ = (q * y) ^ S.card * (1 - q) ^ (n - S.card) * s ^ coverOn G S := by
            rw [mul_pow, hyk]; ring
      _ = _ := by ring
  rw [sum_congr rfl fun S _ => hterm S, ← mul_sum]
  have hc : 1 - (1 - s) * p ^ 2 = B / A ^ 2 := by
    rw [hp, hs, eq_div_iff (pow_ne_zero 2 hA.ne')]
    field_simp
    simp only [A, B]
    ring
  have hαn : G.indepNum + G.vertexCoverNum.toNat = n := indepNum_add_vertexCoverNum G
  calc A ^ n * ∑ S : Finset V, p ^ S.card * (1 - p) ^ (n - S.card) * s ^ coverOn G S
      ≤ A ^ n * (B / A ^ 2) ^ G.vertexCoverNum.toNat := by
        rw [← hc]; exact mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (A ^ 2 / B) ^ G.indepNum * (B / A) ^ n := by
        rw [← hαn]
        simp only [pow_add, div_pow]
        field_simp
        ring_nf

end ErdosSwarm.Erdos530Gap
