import ErdosSwarm.Erdos1033Butterfly

/-!
# Erdős Problem 1033: `h(n) ≤ 2(√3 - 1) n + O(1)` for every large `n`

FC's `Erdos1033.erdos_1033.variants.erdos_laskar` (Erdős–Laskar) asks for a constant `C` such
that every large `n` has a graph on `n` vertices with more than `n²/4` edges in which every
triangle has degree sum at most `2(√3 - 1) n + C`.

We reuse the butterfly pattern of `ErdosSwarm.Erdos1033.Butterfly`, which beats the bound:

* `K14` is the 13-type butterfly pattern plus an isolated 14th type. Writing `n = 1989 m + r`
  with `r < 1989`, the type classes have sizes `w s * m` for the 13 pattern types and `r` for the
  isolated one (`cs m r`).
* The isolated class changes no degree, so the generic blow-up lemmas give
  `4 |E| = 3956216 m²` and triangle degree sums at most `2912 m`.
* `(1989 m + r)² < 3956216 m²` once `m ≥ 100000` (the excess `95 m²` beats `2·1989·r·m + r²`),
  and `2912 m ≤ 2(√3 - 1)·1989 m ≤ 2(√3 - 1) n` because `√3 > 1.7320508`.

So `C = 0` works for all `n ≥ 1989 · 100000`: `erdos_laskar`.
-/

namespace ErdosSwarm.Erdos1033.Laskar

open Finset ErdosSwarm.Erdos1033.Butterfly

/-- The butterfly pattern on the types `0–12` (as in `Butterfly.kAdj`) and an isolated type
`13`. -/
def kAdj14 (i j : Fin 14) : Prop :=
  i.val < 13 ∧ j.val < 13 ∧
  ((i.val < 2 ∧ (j.val = 2 ∨ 5 ≤ j.val ∨ j.val = i.val + 3)) ∨
  (j.val < 2 ∧ (i.val = 2 ∨ 5 ≤ i.val ∨ i.val = j.val + 3)) ∨
  (i.val = 2 ∧ (j.val = 3 ∨ j.val = 4)) ∨ (j.val = 2 ∧ (i.val = 3 ∨ i.val = 4)) ∨
  (5 ≤ i.val ∧ i.val < 9 ∧ j.val = i.val + 4) ∨ (5 ≤ j.val ∧ j.val < 9 ∧ i.val = j.val + 4))

instance : DecidableRel kAdj14 := fun i j => by unfold kAdj14; infer_instance

theorem kAdj14_symm : ∀ i j : Fin 14, kAdj14 i j → kAdj14 j i := by decide

theorem kAdj14_irrefl : ∀ i : Fin 14, ¬ kAdj14 i i := by decide

/-- The butterfly pattern with an extra isolated type. -/
def K14 : SimpleGraph (Fin 14) where
  Adj := kAdj14
  symm := ⟨kAdj14_symm⟩
  loopless := ⟨kAdj14_irrefl⟩

instance : DecidableRel K14.Adj := inferInstanceAs (DecidableRel kAdj14)

/-- Pattern weights (`0` on the isolated type). -/
def w14 (i : Fin 14) : ℕ :=
  if i.val < 2 then 423 else if i.val = 2 then 433 else if i.val < 5 then 67
  else if i.val < 13 then 72 else 0

theorem sum_w14 : ∑ i, w14 i = 1989 := by decide

theorem sum_w14_wdeg : ∑ s, w14 s * wdeg K14 w14 s = 1978108 := by decide +kernel

theorem tri_bound14 : ∀ s t u : Fin 14, K14.Adj s t → K14.Adj s u → K14.Adj t u →
    wdeg K14 w14 s + wdeg K14 w14 t + wdeg K14 w14 u ≤ 2912 := by decide +kernel

theorem adj_ne_thirteen : ∀ s t : Fin 14, K14.Adj s t → t ≠ 13 := by decide

theorem wdeg_thirteen : wdeg K14 w14 13 = 0 := by decide

/-- Class sizes for `n = 1989 m + r`: `w14 s * m` on the pattern types, `r` on type `13`. -/
def cs (m r : ℕ) (s : Fin 14) : ℕ := w14 s * m + if s = 13 then r else 0

theorem sum_cs (m r : ℕ) : ∑ s, cs m r s = 1989 * m + r := by
  simp only [cs, sum_add_distrib, ← sum_mul, sum_w14, sum_ite_eq', mem_univ, if_true]

theorem wdeg_cs (m r : ℕ) (s : Fin 14) : wdeg K14 (cs m r) s = m * wdeg K14 w14 s := by
  unfold wdeg
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : K14.Adj s t
  · rw [if_pos h, if_pos h, cs, if_neg (adj_ne_thirteen s t h), add_zero, mul_comm]
  · rw [if_neg h, if_neg h, mul_zero]

theorem cs_mul_wdeg (m r : ℕ) (s : Fin 14) :
    cs m r s * wdeg K14 (cs m r) s = m * m * (w14 s * wdeg K14 w14 s) := by
  rw [wdeg_cs, cs]
  by_cases h : s = 13
  · subst h
    rw [wdeg_thirteen]
    ring
  · rw [if_neg h]
    ring

/-- The type map on `Fin (1989 m + r)`: type classes of sizes `cs m r s`. -/
def τ (m r : ℕ) (v : Fin (1989 * m + r)) : Fin 14 :=
  sigmaType (cs m r) (Fin.cast (sum_cs m r).symm v)

theorem card_type (m r : ℕ) (s : Fin 14) : #{v | τ m r v = s} = cs m r s * 1 := by
  rw [mul_one, ← card_sigmaType (cs m r) s]
  apply card_equiv (finCongr (sum_cs m r).symm)
  intro v
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- The blow-up on `1989 m + r` vertices has `3956216 m² / 4` edges. -/
theorem four_mul_card_edgeFinset (m r : ℕ) :
    4 * #(blow K14 (τ m r)).edgeFinset = 3956216 * (m * m) := by
  have h := two_mul_card_edgeFinset_blow K14 (τ m r) (cs m r) 1 (card_type m r)
  simp_rw [cs_mul_wdeg] at h
  rw [← mul_sum, sum_w14_wdeg] at h
  omega

/-- Every triangle of the blow-up has degree sum at most `2912 m`. -/
theorem sum_degree_le (m r : ℕ) (t : Finset (Fin (1989 * m + r)))
    (ht : (blow K14 (τ m r)).IsNClique 3 t) :
    ∑ v ∈ t, (blow K14 (τ m r)).degree v ≤ 2912 * m := by
  have h := Butterfly.sum_degree_le K14 (τ m r) (cs m r) 1 (2912 * m)
    (card_type m r) (fun s t u hst hsu htu => by
      rw [wdeg_cs, wdeg_cs, wdeg_cs, ← mul_add, ← mul_add, mul_comm 2912]
      exact Nat.mul_le_mul_left m (tri_bound14 s t u hst hsu htu)) t ht
  rwa [one_mul] at h

theorem edge_count_lt (m r : ℕ) (hm : 100000 ≤ m) (hr : r < 1989) :
    (1989 * m + r) ^ 2 < 3956216 * (m * m) := by
  have hr' : r ≤ 1988 := by omega
  have h1 : r * r ≤ 1988 * 1988 := Nat.mul_le_mul hr' hr'
  have h2 : m * r ≤ m * 1988 := Nat.mul_le_mul_left m hr'
  have h3 : 100000 * m ≤ m * m := Nat.mul_le_mul_right m hm
  nlinarith

open scoped Classical in
/-- For `n ≥ 1989 · 100000` there is a graph on `n` vertices with more than `n²/4` edges in
which every triangle has degree sum at most `2(√3 - 1) n`. -/
theorem exists_graph (n : ℕ) (hn : 1989 * 100000 ≤ n) :
    ∃ G : SimpleGraph (Fin n), n ^ 2 < 4 * #G.edgeFinset ∧
      ∀ t, G.IsNClique 3 t → ∑ v ∈ t, (G.degree v : ℝ) ≤ 2 * (Real.sqrt 3 - 1) * n := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 1989 ∧ 1989 * m + r = n :=
    ⟨n / 1989, n % 1989, Nat.mod_lt _ (by norm_num), Nat.div_add_mod n 1989⟩
  have hm : 100000 ≤ m := by omega
  refine ⟨blow K14 (τ m r), ?_, fun t ht => ?_⟩
  · -- the edge count does not depend on the `Fintype` instance
    have h2 := edge_count_lt m r hm hr
    rw [← four_mul_card_edgeFinset m r] at h2
    convert h2 using 4
  · have hle : ∑ v ∈ t, ((blow K14 (τ m r)).degree v : ℝ) ≤ 2912 * (m : ℝ) := by
      exact_mod_cast sum_degree_le m r t ht
    have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have h4 : (0 : ℝ) ≤ (Real.sqrt 3 - 17320508 / 10000000) * (m : ℝ) :=
      mul_nonneg (by linarith) hm0
    have h5 : (0 : ℝ) ≤ (Real.sqrt 3 - 1) * (r : ℝ) := mul_nonneg (by linarith) hr0
    have key : 2912 * (m : ℝ) ≤ 2 * (Real.sqrt 3 - 1) * ((1989 * m + r : ℕ) : ℝ) := by
      push_cast
      nlinarith
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) (hle.trans key)
    rw [Nat.cast_inj]
    exact congrArg (fun i => @SimpleGraph.degree _ (blow K14 (τ m r)) v i) (Subsingleton.elim _ _)

/-- **Erdős #1033, `variants.erdos_laskar`**: `C = 0` works for every `n ≥ 1989 · 100000`. -/
theorem erdos_laskar : type_of% @_root_.Erdos1033.erdos_1033.variants.erdos_laskar := by
  refine ⟨0, Filter.eventually_atTop.2 ⟨1989 * 100000, fun n hn => ?_⟩⟩
  obtain ⟨G, hE, hT⟩ := exists_graph n hn
  exact ⟨G, hE, fun t ht => by rw [add_zero]; exact hT t ht⟩

end ErdosSwarm.Erdos1033.Laskar
