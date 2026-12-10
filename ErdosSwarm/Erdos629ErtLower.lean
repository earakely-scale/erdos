import ErdosSwarm.Erdos629PropertyB

/-!
# Erdős Problems 629 and 901: `2^(k-1) < m(k) ≤ n(k)`

`m(k) = Hypergraph.minChromaticEdges k 3` is the least number of edges of a `k`-uniform
hypergraph with chromatic number `3`, and `n k` (FC's `Erdos629.n`) is the least number of
vertices of a bipartite graph that is not `k`-choosable.

* Erdős (1963): a `k`-uniform family with at most `2^(k-1)` edges, `k ≥ 2`, has Property B
  (`hypergraphColorable_two_of_card_le`). Count pairs (colouring `c : Fin N → Fin 2`, edge `e`
  with a colour `b`) where `c` is constant `b` on `e`. Each pair `(e, b)` has `2^(N-k)` colourings,
  so there are `2 · #H · 2^(N-k) ≤ 2^N` such pairs. If no colouring were proper, every colouring
  would be in one, and the zero colouring would be in `#H` of them, so `2^N - 1 + #H ≤ 2^N`. Then
  `#H = 1`, and one edge gives only `2^(N-k+1) < 2^N` pairs, which is a contradiction.
* Hence `2^(k-1) < m(k)` for `k ≥ 2` (`two_pow_lt_minChromaticEdges_toNat`).
* With `m(k) ≤ n(k)` (`property_b`) this is the lower half of the Erdős–Rubin–Taylor bound
  `2^(k-1) < n(k)` of FC's `erdos_629.variants.ert_bounds`, for every `k ≥ 1`
  (`two_pow_lt_n`). The case `k = 1` holds because a graph on at most one vertex is
  `1`-choosable. The upper half `n(k) < k² 2^(k+2)` is not proved here.
-/

open Finset SimpleGraph

namespace ErdosSwarm.Erdos629

open _root_.Erdos629

/-- Colourings `Fin N → Fin 2` that are constant `b` on `e`. -/
def monoOn {N : ℕ} (e : Finset (Fin N)) (b : Fin 2) : Finset (Fin N → Fin 2) :=
  Fintype.piFinset fun i => if i ∈ e then ({b} : Finset (Fin 2)) else univ

theorem mem_monoOn {N : ℕ} {e : Finset (Fin N)} {b : Fin 2} {c : Fin N → Fin 2} :
    c ∈ monoOn e b ↔ ∀ i ∈ e, c i = b := by
  simp only [monoOn, Fintype.mem_piFinset]
  refine ⟨fun h i hi => by simpa [hi] using h i, fun h i => ?_⟩
  by_cases hi : i ∈ e
  · simp [hi, h i hi]
  · simp [hi]

theorem card_monoOn {N : ℕ} (e : Finset (Fin N)) (b : Fin 2) :
    #(monoOn e b) = 2 ^ (N - #e) := by
  rw [monoOn, Fintype.card_piFinset]
  have : ∀ i, #(if i ∈ e then ({b} : Finset (Fin 2)) else univ) = if i ∈ e then 1 else 2 := by
    intro i
    split_ifs <;> simp
  simp only [this]
  rw [prod_ite, prod_const_one, prod_const, one_mul, filter_not, card_sdiff_of_subset
    (filter_subset _ _), card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter]

/-- **Erdős (1963).** A `k`-uniform family with at most `2^(k-1)` edges, `k ≥ 2`, is
2-colourable. -/
theorem hypergraphColorable_two_of_card_le {N k : ℕ} (hk : 2 ≤ k) (H : Finset (Finset (Fin N)))
    (hu : H.IsUniform k) (hcard : #H ≤ 2 ^ (k - 1)) : H.HypergraphColorable 2 := by
  classical
  by_contra hnc
  set S : Finset (Finset (Fin N) × Fin 2) := H ×ˢ univ with hS
  set g : (Fin N → Fin 2) → ℕ := fun c => #(S.filter fun p => c ∈ monoOn p.1 p.2) with hg
  -- Every colouring is constant on some edge.
  have hg1 : ∀ c, 1 ≤ g c := by
    intro c
    have : ¬ H.IsProperHypergraphColoring c := fun h => hnc ⟨c, h⟩
    simp only [Finset.IsProperHypergraphColoring, not_forall, not_exists, not_and,
      not_not] at this
    obtain ⟨e, he, hmono⟩ := this
    obtain ⟨x, hx⟩ : e.Nonempty := card_pos.1 (by rw [hu e he]; omega)
    refine card_pos.2 ⟨(e, c x), mem_filter.2 ⟨mem_product.2 ⟨he, mem_univ _⟩, ?_⟩⟩
    exact mem_monoOn.2 fun i hi => hmono i hi x hx
  -- The zero colouring is constant on every edge.
  have hg0 : #H ≤ g (fun _ => 0) := by
    have : (H.map ⟨fun e => (e, (0 : Fin 2)), fun a b h => by simpa using h⟩) ⊆
        S.filter fun p => (fun _ => (0 : Fin 2)) ∈ monoOn p.1 p.2 := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := mem_map.1 hp
      exact mem_filter.2 ⟨mem_product.2 ⟨he, mem_univ _⟩, mem_monoOn.2 fun _ _ => rfl⟩
    simpa using card_le_card this
  -- Double counting.
  have hsum : ∑ c, g c = #H * 2 * 2 ^ (N - k) := by
    have h1 : ∀ c, g c = ∑ p ∈ S, if c ∈ monoOn p.1 p.2 then 1 else 0 := fun c => by
      rw [hg, sum_boole]
      rfl
    simp only [h1]
    rw [sum_comm]
    have h2 : ∀ p ∈ S, (∑ c, if c ∈ monoOn p.1 p.2 then 1 else 0) = 2 ^ (N - k) := by
      intro p hp
      rw [sum_boole, filter_mem_eq_inter, univ_inter, card_monoOn,
        hu p.1 (mem_product.1 hp).1]
      rfl
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, hS, card_product, card_univ, Fintype.card_fin]
  have hlow : 2 ^ N + #H ≤ ∑ c, g c + 1 := by
    rw [← add_sum_erase _ _ (mem_univ (fun _ => (0 : Fin 2)))]
    have h3 : #((univ : Finset (Fin N → Fin 2)).erase fun _ => 0) • 1 ≤
        ∑ c ∈ (univ : Finset (Fin N → Fin 2)).erase fun _ => 0, g c :=
      card_nsmul_le_sum _ _ _ fun c _ => hg1 c
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul, mul_one] at h3
    have h4 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    omega
  -- `H` is nonempty, so `k ≤ N`.
  obtain ⟨e, he⟩ : H.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hnc ⟨fun _ => 0, fun e he => absurd he (notMem_empty e)⟩
  have hkN : k ≤ N := by
    rw [← hu e he]
    simpa using card_le_univ e
  have hpow : 2 ^ N = 2 ^ (k - 1) * 2 * 2 ^ (N - k) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  have hP : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha : 1 ≤ 2 ^ (N - k) := Nat.one_le_two_pow
  have hH : 1 ≤ #H := card_pos.2 ⟨e, he⟩
  rw [hsum, hpow] at hlow
  set P := 2 ^ (k - 1)
  set a := 2 ^ (N - k)
  set h := #H
  have h5 : h * 2 * a ≤ P * 2 * a := by gcongr
  nlinarith

/-- A hypergraph with chromatic number `3` and `k`-uniform, `k ≥ 2`, has more than `2^(k-1)`
edges. -/
theorem two_pow_lt_card_of_hasHypergraphChromaticNumber_three {N k : ℕ} (hk : 2 ≤ k)
    (H : Finset (Finset (Fin N))) (hu : H.IsUniform k) (hχ : H.HasHypergraphChromaticNumber 3) :
    2 ^ (k - 1) < #H := by
  by_contra h
  exact hχ.2 2 (by norm_num) (hypergraphColorable_two_of_card_le hk H hu (not_lt.1 h))

/-- `2^(k-1) < m(k)` in `ℕ∞`, for `k ≥ 2`. -/
theorem two_pow_lt_minChromaticEdges {k : ℕ} (hk : 2 ≤ k) :
    ((2 ^ (k - 1) + 1 : ℕ) : ℕ∞) ≤ Hypergraph.minChromaticEdges k 3 := by
  unfold Hypergraph.minChromaticEdges
  refine le_iInf fun N => le_iInf fun H => le_iInf fun hu => le_iInf fun hχ => ?_
  exact_mod_cast two_pow_lt_card_of_hasHypergraphChromaticNumber_three hk H hu hχ

/-- **Erdős (1963).** `2^(k-1) < m(k)` for `k ≥ 2`. -/
theorem two_pow_lt_minChromaticEdges_toNat {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (k - 1) < (Hypergraph.minChromaticEdges k 3).toNat := by
  have h := ENat.toNat_le_toNat (two_pow_lt_minChromaticEdges hk) (minChromaticEdges_ne_top hk)
  rw [ENat.toNat_natCast] at h
  omega

/-- **Erdős–Rubin–Taylor, lower half.** `2^(k-1) < n(k)` for `k ≥ 1`. -/
theorem two_pow_lt_n {k : ℕ} (hk : 1 ≤ k) : 2 ^ (k - 1) < n k := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    obtain ⟨G, -, hlt⟩ := n_mem 1
    by_contra hle
    have hle' : n 1 ≤ 1 := by simpa using hle
    apply not_isKChoosable_of_lt_listChromaticNumber hlt
    intro L hL
    have : Subsingleton (Fin (n 1)) := Fin.subsingleton_iff_le_one.2 hle'
    choose C hC using fun v => card_pos.1 (by rw [hL v]; norm_num : 0 < #(L v))
    refine ⟨Coloring.mk C fun {u v} huv => ?_, hC⟩
    rw [Subsingleton.elim u v] at huv
    exact absurd huv G.irrefl
  · exact (two_pow_lt_minChromaticEdges_toNat h).trans_le (property_b k h).1

end ErdosSwarm.Erdos629
