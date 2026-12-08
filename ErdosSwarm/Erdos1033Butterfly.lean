import FormalConjectures.ErdosProblems.«1033»

/-!
# Erdős Problem 1033: `h(n) ≥ (2(√3 - 1) - o(1)) n` fails (butterfly blow-up)

FC's `Erdos1033.erdos_1033` says the Bollobás–Erdős guess `h(n) ≥ (2(√3-1) - o(1))n` is false:
some `ε > 0` and infinitely many `n` admit a graph on `n` vertices with more than `n²/4` edges in
which every triangle has degree sum below `(2(√3 - 1) - ε) n`.

* `blow K τ`: the graph on `V` pulled back from a "type graph" `K` on `Fin k` along a type map
  `τ : V → Fin k`. If every type class `τ⁻¹ s` has `w s * m` vertices, a vertex of type `s` has
  degree `m * D s` with `D s = ∑_{t ~ s} w t` (`degree_blow`), there are
  `m² * ∑ s, w s * D s` edge ends (`two_mul_card_edgeFinset_blow`), and every triangle has
  degree sum `m * (D s + D t + D u)` for a triangle `{s, t, u}` of `K` (`sum_degree_le`).
* `K` is a weighted blow-up pattern of the butterfly (two triangles `c a b` and `c x y` sharing
  the vertex class `c`) on 13 types: `c` is split into 2 parts, `b` into 2 parts matched to
  them (density `1/2` between `c` and `b`), `a` is one part, and `x`, `y` are split into 4 parts
  each with a perfect matching between them (density `1/4`). The weights are `423` (each `c`
  part), `433` (`a`), `67` (each `b` part) and `72` (each `x` or `y` part), so the pattern has
  `1989` vertices and `1978108` edge ends, `1989² = 3956121 < 3956216 = 2 * 1978108`, and every
  triangle of `K` has weighted degree sum at most `2912` (a kernel check, `tri_bound`).
* `2912 / 1989 = 1.46405… < 2(√3 - 1) - 10⁻⁵ = 1.46409…`, so with `ε = 10⁻⁵` the `m`-fold
  blow-ups (`n = 1989 m`) refute the eventual statement: `erdos_1033`.

The weights come from a small optimization over butterfly blow-ups, as in the construction cited
by FC (a blow-up of the butterfly graph with triangle degree sums at most `1.464 n`).
-/

namespace ErdosSwarm.Erdos1033.Butterfly

open Finset

section Blow

variable {k : ℕ} (K : SimpleGraph (Fin k)) {V : Type*} [Fintype V]

/-- The graph on `V` pulled back from `K` along the type map `τ`. -/
def blow (τ : V → Fin k) : SimpleGraph V where
  Adj u v := K.Adj (τ u) (τ v)
  symm := ⟨fun _ _ h => K.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => K.loopless.irrefl _ h⟩

instance [DecidableRel K.Adj] (τ : V → Fin k) : DecidableRel (blow K τ).Adj :=
  fun u v => inferInstanceAs (Decidable (K.Adj (τ u) (τ v)))

variable [DecidableRel K.Adj]

/-- Weighted degree of a type: `D s = ∑_{t ~ s} w t`. -/
def wdeg (w : Fin k → ℕ) (s : Fin k) : ℕ := ∑ t, if K.Adj s t then w t else 0

theorem degree_blow (τ : V → Fin k) (w : Fin k → ℕ) (m : ℕ)
    (hτ : ∀ s, #{v | τ v = s} = w s * m) (v : V) :
    (blow K τ).degree v = m * wdeg K w (τ v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_eq_sum_card_fiberwise (f := τ) (t := univ) (fun _ _ => mem_univ _), wdeg, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [filter_filter]
  by_cases h : K.Adj (τ v) s
  · rw [if_pos h, mul_comm, ← hτ s]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h' => h'.2
    · intro h'
      exact ⟨by show K.Adj (τ v) (τ u); rw [h']; exact h, h'⟩
  · rw [if_neg h, mul_zero]
    apply card_eq_zero.2
    apply filter_false_of_mem
    intro u _ hu
    apply h
    have h1 : K.Adj (τ v) (τ u) := hu.1
    rwa [hu.2] at h1

theorem two_mul_card_edgeFinset_blow [DecidableEq V] (τ : V → Fin k) (w : Fin k → ℕ) (m : ℕ)
    (hτ : ∀ s, #{v | τ v = s} = w s * m) :
    2 * #(blow K τ).edgeFinset = m * m * ∑ s, w s * wdeg K w s := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [degree_blow K τ w m hτ]
  rw [← sum_fiberwise univ τ, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl (g := fun _ => m * wdeg K w s) (fun v hv => by rw [(mem_filter.1 hv).2]),
    sum_const, smul_eq_mul, hτ s]
  ring

theorem sum_degree_le [DecidableEq V] (τ : V → Fin k) (w : Fin k → ℕ) (m S : ℕ)
    (hτ : ∀ s, #{v | τ v = s} = w s * m)
    (hS : ∀ s t u, K.Adj s t → K.Adj s u → K.Adj t u →
      wdeg K w s + wdeg K w t + wdeg K w u ≤ S)
    (t : Finset V) (ht : (blow K τ).IsNClique 3 t) :
    ∑ v ∈ t, (blow K τ).degree v ≤ m * S := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  have hab' : a ≠ b := (blow K τ).ne_of_adj hab
  have hac' : a ≠ c := (blow K τ).ne_of_adj hac
  have hbc' : b ≠ c := (blow K τ).ne_of_adj hbc
  rw [sum_insert (by simp [hab', hac']), sum_insert (by simp [hbc']), sum_singleton,
    degree_blow K τ w m hτ, degree_blow K τ w m hτ, degree_blow K τ w m hτ, ← mul_add,
    ← mul_add]
  exact Nat.mul_le_mul_left m (by rw [← add_assoc]; exact hS _ _ _ hab hac hbc)

end Blow

section Sigma

variable {k : ℕ} (f : Fin k → ℕ)

/-- The type map `Fin (∑ s, f s) → Fin k` with class sizes `f s`. -/
def sigmaType (v : Fin (∑ s, f s)) : Fin k := (finSigmaFinEquiv.symm v).1

theorem card_sigmaType (s : Fin k) : #{v | sigmaType f v = s} = f s := by
  have h1 : #{v | sigmaType f v = s} = #{x : (i : Fin k) × Fin (f i) | x.1 = s} := by
    apply card_equiv (finSigmaFinEquiv.symm)
    intro v
    simp only [mem_filter, mem_univ, true_and]
    rfl
  have h2 : ({x : (i : Fin k) × Fin (f i) | x.1 = s} : Finset _) =
      (univ : Finset (Fin (f s))).map ⟨Sigma.mk s, sigma_mk_injective⟩ := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl
      exact ⟨j, rfl⟩
    · rintro ⟨j', hj'⟩
      exact (Sigma.mk.inj_iff.1 hj').1.symm
  rw [h1, h2, card_map, card_univ, Fintype.card_fin]

end Sigma

/- ### The butterfly pattern on 13 types

Types `0, 1`: the two parts of `c`; `2`: `a`; `3, 4`: the two parts of `b` (`3 + i` is matched
to `i`); `5–8`: the parts of `x`; `9–12`: the parts of `y` (`j + 4` is matched to `j`). -/

/-- Adjacency of the butterfly pattern (already symmetric). -/
def kAdj (i j : Fin 13) : Prop :=
  (i.val < 2 ∧ (j.val = 2 ∨ 5 ≤ j.val ∨ j.val = i.val + 3)) ∨
  (j.val < 2 ∧ (i.val = 2 ∨ 5 ≤ i.val ∨ i.val = j.val + 3)) ∨
  (i.val = 2 ∧ (j.val = 3 ∨ j.val = 4)) ∨ (j.val = 2 ∧ (i.val = 3 ∨ i.val = 4)) ∨
  (5 ≤ i.val ∧ i.val < 9 ∧ j.val = i.val + 4) ∨ (5 ≤ j.val ∧ j.val < 9 ∧ i.val = j.val + 4)

instance : DecidableRel kAdj := fun i j => by unfold kAdj; infer_instance

theorem kAdj_symm : ∀ i j : Fin 13, kAdj i j → kAdj j i := by decide

theorem kAdj_irrefl : ∀ i : Fin 13, ¬ kAdj i i := by decide

/-- The butterfly pattern as a graph on 13 types. -/
def K : SimpleGraph (Fin 13) where
  Adj := kAdj
  symm := ⟨kAdj_symm⟩
  loopless := ⟨kAdj_irrefl⟩

instance : DecidableRel K.Adj := inferInstanceAs (DecidableRel kAdj)

/-- The type weights: `423` per `c` part, `433` for `a`, `67` per `b` part, `72` per `x`/`y`
part. -/
def w (i : Fin 13) : ℕ :=
  if i.val < 2 then 423 else if i.val = 2 then 433 else if i.val < 5 then 67 else 72

theorem sum_w : ∑ i, w i = 1989 := by decide

theorem sum_w_wdeg : ∑ s, w s * wdeg K w s = 1978108 := by decide +kernel

/-- Every triangle of the pattern has weighted degree sum at most `2912`. -/
theorem tri_bound : ∀ s t u : Fin 13, K.Adj s t → K.Adj s u → K.Adj t u →
    wdeg K w s + wdeg K w t + wdeg K w u ≤ 2912 := by decide +kernel

/-- Class sizes of the `m`-fold blow-up. -/
def cs (m : ℕ) (s : Fin 13) : ℕ := w s * m

/-- The `m`-fold blow-up of the pattern: a graph on `∑ s, cs m s = 1989 m` vertices. -/
def G (m : ℕ) : SimpleGraph (Fin (∑ s, cs m s)) := blow K (sigmaType (cs m))

instance (m : ℕ) : DecidableRel (G m).Adj :=
  inferInstanceAs (DecidableRel (blow K (sigmaType (cs m))).Adj)

theorem card_vert (m : ℕ) : ∑ s, cs m s = 1989 * m := by
  simp only [cs]
  rw [← sum_mul, sum_w]

theorem four_mul_card_edgeFinset (m : ℕ) : 4 * #(G m).edgeFinset = 3956216 * (m * m) := by
  have h := two_mul_card_edgeFinset_blow K (sigmaType (cs m)) w m (card_sigmaType (cs m))
  rw [sum_w_wdeg] at h
  change 4 * #(blow K (sigmaType (cs m))).edgeFinset = _
  omega

theorem sum_degree_G_le (m : ℕ) (t : Finset (Fin (∑ s, cs m s))) (ht : (G m).IsNClique 3 t) :
    ∑ v ∈ t, (G m).degree v ≤ m * 2912 :=
  sum_degree_le K (sigmaType (cs m)) w m 2912 (card_sigmaType (cs m)) tri_bound t ht

/-- **Erdős #1033** (Bollobás–Erdős question answered negatively): with `ε = 10⁻⁵`, the
blow-ups `G m` on `1989 m` vertices have more than `n²/4` edges and every triangle has degree
sum at most `2912 m < (2(√3 - 1) - ε) · 1989 m`. -/
theorem erdos_1033 : type_of% @_root_.Erdos1033.erdos_1033 := by
  intro h
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (h (1 / 100000) (by norm_num))
  have hn : N0 ≤ ∑ s, cs (N0 + 1) s := by rw [card_vert]; omega
  have hE : (∑ s, cs (N0 + 1) s) ^ 2 < 4 * #(G (N0 + 1)).edgeFinset := by
    rw [four_mul_card_edgeFinset, card_vert]
    have : 0 < (N0 + 1) * (N0 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    nlinarith
  obtain ⟨t, ht, hsum⟩ := hN0 _ hn (G (N0 + 1)) hE
  have hle : ∑ v ∈ t, ((G (N0 + 1)).degree v : ℝ) ≤ ((N0 + 1 : ℕ) : ℝ) * 2912 := by
    exact_mod_cast sum_degree_G_le (N0 + 1) t ht
  have hnR : ((∑ s, cs (N0 + 1) s : ℕ) : ℝ) = 1989 * ((N0 + 1 : ℕ) : ℝ) := by
    rw [card_vert]; push_cast; ring
  rw [hnR] at hsum
  have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hm0 : (0 : ℝ) < ((N0 + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have h2 := hsum.trans hle
  have h4 := mul_lt_mul_of_pos_right hs3 hm0
  linarith

end ErdosSwarm.Erdos1033.Butterfly
