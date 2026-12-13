import ErdosSwarm.Erdos556C4
import FormalConjectures.ErdosProblems.«552»

/-!
# Erdős #552, `variants.succ_le_add_two` (Chen 1997): `R(C₄, S_{n+1}) ≤ R(C₄, S_n) + 2`

Formal Conjectures' `Erdos552.erdos_552.variants.succ_le_add_two`: for `n ≥ 1`,
`graphRamsey (cycleGraph 4) K_{1,n+1} ≤ graphRamsey (cycleGraph 4) K_{1,n} + 2`.

Write `S n` for the set of `N` such that every graph `C` on `Fin N` contains `C₄` or has a copy
of the star `K_{1,n}` in its complement, so that `R(C₄, S_n) = sInf (S n)`. A star `K_{1,k}` sits
in `H` exactly when some vertex has `H`-degree at least `k` (`star_le_iff_degree`), so `S (n + 1) ⊆ S n`.
The main step is `mem_succ`: if `m ∈ S n` with `n ≥ 1`, then `m + 2 ∈ S (n + 1)`.

Proof of `mem_succ`. Let `C` on `m + 2` vertices have no `C₄`, with all complement degrees at most
`n`. Two distinct vertices of a `C₄`-free graph have at most one common neighbour
(`Erdos556.card_common_le_one`). Call a pair `u ≠ w` *good* if no common neighbour of `u` and `w`
has complement degree exactly `n`. Deleting a good pair leaves a `C₄`-free graph on `m` vertices
whose complement degrees are all at most `n - 1`. A vertex that keeps complement degree `n` would
have to be adjacent in `C` to both `u` and `w`. That contradicts `m ∈ S n`.

So it suffices to find a good pair (`exists_good_pair`). If there is none, then every pair of
distinct vertices has exactly one common neighbour, and every vertex is such a common neighbour,
so every vertex has complement degree `n` and `C` is `d`-regular with `d = N - 1 - n`. Double
counting paths of length two (`Erdos556.sum_degree_mul_pred`) gives `N - 1 = d (d - 1)`. If
`d ≥ 3`, take a prime `p ∣ d - 1`. Over `ZMod p` the adjacency matrix satisfies `A² = J` and
`A J = J`, so `A^p = J` and `tr (A^p) = N = 1`. But `tr (A^p) = (tr A)^p = 0`
(`ZMod.trace_pow_card`), a contradiction (`not_regular_friendship`; this is the regular case of
the friendship theorem). If `d ≤ 2`, then `N = 3` and `d = 2`, which forces `n = 0`.

Status: Lean-checked proof of a research-solved Formal Conjectures statement (Chen 1997); no new
mathematics is claimed.
-/

namespace ErdosSwarm.Erdos552

open SimpleGraph Finset
open ErdosSwarm.Erdos556 (cycle4_le_of_common common card_common_le_one sum_degree_mul_pred)

/- ### Stars -/

/-- The star `K_{1,k}` is contained in `H` exactly when some vertex has `H`-degree at least `k`. -/
theorem star_le_iff_degree {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin k) ⊑ H ↔ ∃ v, k ≤ H.degree v := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨f (Sum.inl 0), ?_⟩
    rw [← card_neighborFinset_eq_degree]
    let g : Fin k ↪ W := ⟨fun i => f (Sum.inr i), fun i j h => Sum.inr_injective (f.injective h)⟩
    have hsub : univ.map g ⊆ H.neighborFinset (f (Sum.inl 0)) := by
      intro x hx
      simp only [mem_map, mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [mem_neighborFinset]
      exact f.toHom.map_adj (by simp [completeBipartiteGraph])
    simpa using card_le_card hsub
  · rintro ⟨v, hv⟩
    set s := H.neighborFinset v
    have hks : k ≤ #s := by rwa [card_neighborFinset_eq_degree]
    let g : Fin k → W := fun i => (s.equivFin.symm (Fin.castLE hks i) : W)
    have hg : Function.Injective g := by
      intro i j hij
      have := Subtype.ext hij
      simpa [Fin.castLE_inj] using s.equivFin.symm.injective this
    have hgs : ∀ i, H.Adj v (g i) := fun i =>
      (mem_neighborFinset H v _).1 (s.equivFin.symm (Fin.castLE hks i)).2
    refine ⟨⟨⟨Sum.elim (fun _ => v) g, ?_⟩, ?_⟩⟩
    · rintro (a | a) (b | b) hab <;> simp [completeBipartiteGraph] at hab ⊢
      · exact hgs b
      · exact (hgs a).symm
    · rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl (Subsingleton.elim a b)
      · exact absurd hab (hgs b).ne
      · exact absurd hab.symm (hgs a).ne
      · exact congrArg Sum.inr (hg hab)

/- ### The regular case of the friendship theorem -/

section Friendship

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- In a `d`-regular graph in which any two distinct vertices have exactly one common neighbour,
`|V| - 1 = d (d - 1)`. -/
theorem card_sub_one_eq {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hf : ∀ u w, u ≠ w → #(common G u w) = 1) (hV : 0 < Fintype.card V) :
    Fintype.card V - 1 = d * (d - 1) := by
  have h := sum_degree_mul_pred (G := G)
  simp only [hreg _, sum_const, card_univ, smul_eq_mul] at h
  rw [Finset.sum_congr rfl fun p hp => hf p.1 p.2 (mem_offDiag.1 hp).2.2, sum_const, smul_eq_mul,
    mul_one, offDiag_card, card_univ, ← Nat.mul_sub_one] at h
  exact (Nat.eq_of_mul_eq_mul_left hV h).symm

/-- There is no `d`-regular graph with `d ≥ 3` in which any two distinct vertices have exactly
one common neighbour (the regular case of the friendship theorem). -/
theorem not_regular_friendship {d : ℕ} (hd : 3 ≤ d) (hreg : G.IsRegularOfDegree d)
    (hf : ∀ u w, u ≠ w → #(common G u w) = 1) (hV : 0 < Fintype.card V) : False := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d - 1 ≠ 1 by omega)
  have := Fact.mk hp
  have hd0 : ((d - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpd
  have hd1 : (d : ZMod p) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_eq_zero] at hd0
    exact hd0
  set M := G.adjMatrix (ZMod p)
  have hJ : ∀ v w, (M * M) v w = 1 := by
    intro v w
    by_cases hvw : v = w
    · subst hvw
      rw [adjMatrix_mul_self_apply_self, hreg v, hd1]
    · rw [adjMatrix_mul_apply]
      have hcw : ({x ∈ G.neighborFinset v | G.Adj x w}) = common G v w := by
        ext x
        simp only [common, mem_filter, mem_neighborFinset, mem_univ, true_and]
        exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
      simp only [M, adjMatrix_apply]
      rw [sum_boole, hcw, hf v w hvw, Nat.cast_one]
  have hMJ : ∀ N : Matrix V V (ZMod p), (∀ v w, N v w = 1) → ∀ v w, (M * N) v w = 1 := by
    intro N hN v w
    rw [adjMatrix_mul_apply]
    simp [hN, card_neighborFinset_eq_degree, hreg v, hd1]
  have hpow : ∀ k : ℕ, ∀ v w, (M ^ (k + 2)) v w = 1 := by
    intro k
    induction k with
    | zero => simpa [sq] using hJ
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
      exact hMJ _ ih
  have hMp : ∀ v w, (M ^ p) v w = 1 := by
    have := hpow (p - 2)
    rwa [show p - 2 + 2 = p by have := hp.two_le; omega] at this
  have htr := ZMod.trace_pow_card M
  rw [trace_adjMatrix, zero_pow hp.ne_zero] at htr
  have hN : (Fintype.card V : ZMod p) = 0 := by
    rw [← htr, Matrix.trace]
    simp [hMp]
  have hcard := card_sub_one_eq hreg hf hV
  have : (Fintype.card V : ZMod p) = 1 := by
    rw [show Fintype.card V = d * (d - 1) + 1 by omega]
    push_cast [hd0]
    simp
  exact one_ne_zero (this.symm.trans hN)

end Friendship

/- ### A good pair to delete -/

section GoodPair

variable {V : Type*} [Fintype V] [DecidableEq V] (C : SimpleGraph V) [DecidableRel C.Adj]

/-- In a `C₄`-free graph on at least two vertices whose complement degrees are all at most `n`
(`n ≥ 1`), some pair of distinct vertices has no common neighbour of complement degree `n`. -/
theorem exists_good_pair {n : ℕ} (hn : 1 ≤ n) (hC4 : ¬ cycleGraph 4 ⊑ C)
    (hdeg : ∀ v, Cᶜ.degree v ≤ n) (hV : 2 ≤ Fintype.card V) :
    ∃ u w, u ≠ w ∧ ∀ x, C.Adj u x → C.Adj w x → Cᶜ.degree x < n := by
  by_contra h
  push Not at h
  have hmem : ∀ u w x, C.Adj u x → C.Adj w x → x ∈ common C u w := fun u w x hu hw => by
    simp [common, hu, hw]
  have hcomm : ∀ u w, u ≠ w → #(common C u w) = 1 := by
    intro u w huw
    obtain ⟨x, hux, hwx, -⟩ := h u w huw
    have h1 := card_common_le_one hC4 huw
    have h2 : 0 < #(common C u w) := card_pos.2 ⟨x, hmem u w x hux hwx⟩
    omega
  have hD : ∀ u w x, u ≠ w → C.Adj u x → C.Adj w x → Cᶜ.degree x = n := by
    intro u w x huw hux hwx
    obtain ⟨y, huy, hwy, hy⟩ := h u w huw
    have hxy : x = y := by
      have h1 := card_common_le_one hC4 huw
      exact Finset.card_le_one.1 h1 x (hmem u w x hux hwx) y (hmem u w y huy hwy)
    subst hxy
    exact le_antisymm (hdeg x) hy
  have hall : ∀ z, Cᶜ.degree z = n := by
    intro z
    obtain ⟨v, hvz⟩ : ∃ v, v ≠ z := by
      by_contra hc
      push Not at hc
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (hc a).trans (hc b).symm
      omega
    obtain ⟨c, hvc, hzc, -⟩ := h v z hvz
    obtain ⟨e, hze, hce, -⟩ := h z c hzc.ne
    exact hD c e z hce.ne hzc.symm hze.symm
  set d := Fintype.card V - 1 - n
  have hreg : C.IsRegularOfDegree d := by
    intro z
    have h1 := hall z
    rw [degree_compl] at h1
    have h2 := C.degree_lt_card_verts z
    omega
  have hcard := card_sub_one_eq hreg hcomm (by omega)
  by_cases hd3 : 3 ≤ d
  · exact not_regular_friendship hd3 hreg hcomm (by omega)
  · have hd' : d ≤ 2 := by omega
    interval_cases hdd : d <;> omega

end GoodPair

/- ### The recursion step -/

/-- The set whose infimum is `R(C₄, S_n)` in Formal Conjectures' `graphRamsey`. -/
def S (n : ℕ) : Set ℕ :=
  {N | ∀ C : SimpleGraph (Fin N),
    (cycleGraph 4).IsContained C ∨ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Cᶜ}

theorem graphRamsey_eq (n : ℕ) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) = sInf (S n) := rfl

/-- `S (n + 1) ⊆ S n`: a star `K_{1,n+1}` contains `K_{1,n}`. -/
theorem S_succ_subset (n : ℕ) : S (n + 1) ⊆ S n := by
  classical
  intro N hN C
  rcases hN C with h | h
  · exact Or.inl h
  · right
    obtain ⟨v, hv⟩ := (star_le_iff_degree Cᶜ (n + 1)).1 h
    exact (star_le_iff_degree Cᶜ n).2 ⟨v, by omega⟩

/-- Chen's step: if `m ∈ S n` with `n ≥ 1`, then `m + 2 ∈ S (n + 1)`. -/
theorem mem_succ {n m : ℕ} (hn : 1 ≤ n) (hm : m ∈ S n) : m + 2 ∈ S (n + 1) := by
  classical
  intro C
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hC4, hstar⟩ := hcon
  have hdeg : ∀ v, Cᶜ.degree v ≤ n := by
    intro v
    by_contra hv
    exact hstar ((star_le_iff_degree Cᶜ (n + 1)).2 ⟨v, by omega⟩)
  obtain ⟨u, w, huw, hgood⟩ := exists_good_pair C hn hC4 hdeg (by simp)
  set s : Finset (Fin (m + 2)) := univ \ {u, w}
  have hs : #s = m := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair huw]
    omega
  let e : Fin m ↪ Fin (m + 2) := (s.orderEmbOfFin hs).toEmbedding
  have he : ∀ i, e i ≠ u ∧ e i ≠ w := by
    intro i
    have := s.orderEmbOfFin_mem hs i
    simp only [s, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at this
    exact this
  rcases hm (C.comap e) with h | h
  · exact hC4 (h.trans (Embedding.comap e C).isContained)
  · obtain ⟨v, hv⟩ := (star_le_iff_degree (C.comap e)ᶜ n).1 h
    have hsub : ((C.comap e)ᶜ.neighborFinset v).map e ⊆ Cᶜ.neighborFinset (e v) := by
      intro x hx
      simp only [mem_map, mem_neighborFinset, compl_adj, SimpleGraph.comap_adj] at hx ⊢
      obtain ⟨y, ⟨hvy, hy⟩, rfl⟩ := hx
      exact ⟨fun h => hvy (e.injective h), hy⟩
    have hcardmap : n ≤ Cᶜ.degree (e v) := by
      rw [← card_neighborFinset_eq_degree]
      calc n ≤ #((C.comap e)ᶜ.neighborFinset v) := by rwa [card_neighborFinset_eq_degree]
        _ = #(((C.comap e)ᶜ.neighborFinset v).map e) := (card_map _).symm
        _ ≤ _ := card_le_card hsub
    have hext : ∀ t, (t = u ∨ t = w) → Cᶜ.Adj (e v) t → False := by
      intro t ht hadj
      have htn : t ∉ ((C.comap e)ᶜ.neighborFinset v).map e := by
        intro htm
        obtain ⟨y, -, rfl⟩ := mem_map.1 htm
        rcases ht with ht | ht
        · exact (he y).1 ht
        · exact (he y).2 ht
      have hsub' : insert t (((C.comap e)ᶜ.neighborFinset v).map e) ⊆
          Cᶜ.neighborFinset (e v) :=
        insert_subset ((mem_neighborFinset _ _ _).2 hadj) hsub
      have := card_le_card hsub'
      rw [card_insert_of_notMem htn, card_map, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree] at this
      have := hdeg (e v)
      omega
    have hu : C.Adj (e v) u := by
      by_contra hc
      exact hext u (Or.inl rfl) ((compl_adj _ _ _).2 ⟨(he v).1, hc⟩)
    have hw : C.Adj (e v) w := by
      by_contra hc
      exact hext w (Or.inr rfl) ((compl_adj _ _ _).2 ⟨(he v).2, hc⟩)
    have := hgood (e v) hu.symm hw.symm
    omega

/-- **Erdős #552, `variants.succ_le_add_two`** (Chen 1997): for `n ≥ 1`,
`R(C₄, S_{n+1}) ≤ R(C₄, S_n) + 2`. -/
theorem succ_le_add_two : type_of% @Erdos552.erdos_552.variants.succ_le_add_two := by
  intro n hn
  rw [graphRamsey_eq, graphRamsey_eq]
  by_cases hne : (S (n + 1)).Nonempty
  · obtain ⟨N, hN⟩ := hne
    have hne' : (S n).Nonempty := ⟨N, S_succ_subset n hN⟩
    exact Nat.sInf_le (mem_succ hn (Nat.sInf_mem hne'))
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Nat.sInf_empty]
    exact Nat.zero_le _

end ErdosSwarm.Erdos552
