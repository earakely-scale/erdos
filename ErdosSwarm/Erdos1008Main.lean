import FormalConjectures.ErdosProblems.«1008»

/-!
# Erdős #1008: every graph with `m` edges has a `C₄`-free subgraph with `m^{2/3}/8` edges

Deletion method, averaged over all `k`-edge subsets instead of a random subset.
A labelled four-cycle `q : Fin 4 ↪ V` of `G` is determined by the two darts
`(q 0, q 1)` and `(q 2, q 3)`, so there are at most `(2m)²` of them. Its four edges
are distinct, so a fixed labelled four-cycle lies inside `C(m-4, k-4)` of the
`C(m, k)` subsets of `k` edges. Hence some `k`-subset `S` contains at most
`(2m)² C(k,4) / C(m,4) ≤ 4k⁴/m²` labelled four-cycles. Deleting the edge `q 0 q 1`
of each of them leaves a `C₄`-free graph with at least `k - 4k⁴/m²` edges. The
largest `k` with `8k³ ≤ m²` gives `k/2 ≥ m^{2/3}/8` edges.
-/

open SimpleGraph Finset

namespace ErdosSwarm.Erdos1008.Main

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The four edges of the closed walk `q 0, q 1, q 2, q 3, q 0`. -/
def quadEdges (q : Fin 4 → V) : Finset (Sym2 V) :=
  {s(q 0, q 1), s(q 1, q 2), s(q 2, q 3), s(q 3, q 0)}

/-- Labelled four-cycles all of whose edges lie in `E`. -/
def quads (E : Finset (Sym2 V)) : Finset (Fin 4 → V) :=
  univ.filter fun q => Function.Injective q ∧ quadEdges q ⊆ E

omit [Fintype V] in
theorem card_quadEdges {q : Fin 4 → V} (hq : Function.Injective q) : #(quadEdges q) = 4 := by
  have h01 : q 0 ≠ q 1 := hq.ne (by decide)
  have h02 : q 0 ≠ q 2 := hq.ne (by decide)
  have h03 : q 0 ≠ q 3 := hq.ne (by decide)
  have h12 : q 1 ≠ q 2 := hq.ne (by decide)
  have h13 : q 1 ≠ q 3 := hq.ne (by decide)
  have h23 : q 2 ≠ q 3 := hq.ne (by decide)
  unfold quadEdges
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  all_goals simp only [mem_insert, mem_singleton, Sym2.eq_iff]; grind

/-- A labelled four-cycle of `G` is determined by two darts, so there are at most `(2m)²`. -/
theorem card_quads_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(quads G.edgeFinset) ≤ (2 * #G.edgeFinset) ^ 2 := by
  let D : Finset (V × V) := (univ : Finset G.Dart).map ⟨Dart.toProd, Dart.toProd_injective⟩
  have hD : #D = 2 * #G.edgeFinset := by
    simp [D, card_univ, G.dart_card_eq_twice_card_edges]
  have hmem {a b : V} (h : s(a, b) ∈ G.edgeFinset) : (a, b) ∈ D :=
    mem_map.mpr ⟨⟨(a, b), (G.mem_edgeFinset.mp h)⟩, mem_univ _, rfl⟩
  calc #(quads G.edgeFinset) ≤ #(D ×ˢ D) := by
        refine card_le_card_of_injOn (fun q => ((q 0, q 1), (q 2, q 3))) ?_ ?_
        · intro q hq
          have hE := (mem_filter.mp hq).2.2
          simp only [quadEdges, insert_subset_iff, singleton_subset_iff] at hE
          exact mem_product.mpr ⟨hmem hE.1, hmem hE.2.2.1⟩
        · intro q _ r _ hqr
          simp only [Prod.mk.injEq] at hqr
          funext i
          fin_cases i
          · exact hqr.1.1
          · exact hqr.1.2
          · exact hqr.2.1
          · exact hqr.2.2
    _ = (2 * #G.edgeFinset) ^ 2 := by rw [card_product, hD, sq]

/-- A fixed labelled four-cycle lies in `C(m-4, k-4)` of the `k`-subsets, written
without subtraction as `#(…) · C(m,4) = C(m,k) · C(k,4)`. -/
theorem card_superset_mul_choose (E : Finset (Sym2 V)) (k : ℕ) {q : Fin 4 → V}
    (hq : q ∈ quads E) :
    #((E.powersetCard k).filter (quadEdges q ⊆ ·)) * (#E).choose 4 =
      (#E).choose k * k.choose 4 := by
  obtain ⟨hinj, hsub⟩ := (mem_filter.mp hq).2
  have hcard := card_quadEdges hinj
  by_cases hk : 4 ≤ k
  · rw [card_filter_powersetCard_subset _ _ _ hsub (hcard ▸ hk), hcard, Nat.choose_mul hk,
      Nat.mul_comm]
  · rw [not_le] at hk
    have hempty : (E.powersetCard k).filter (quadEdges q ⊆ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro S hS hqS
      have := card_le_card hqS
      rw [hcard, (mem_powersetCard.mp hS).2] at this
      omega
    rw [hempty, Nat.choose_eq_zero_of_lt hk]
    simp

/-- Some `k`-subset contains few labelled four-cycles. -/
theorem exists_subset_few_quads (E : Finset (Sym2 V)) {k : ℕ} (hk : k ≤ #E) :
    ∃ S ∈ E.powersetCard k,
      #((quads E).filter (quadEdges · ⊆ S)) * (#E).choose 4 ≤ #(quads E) * k.choose 4 := by
  have hne : (E.powersetCard k).Nonempty := powersetCard_nonempty.mpr hk
  apply exists_le_of_sum_le hne
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := E.powersetCard k) (t := quads E) (r := fun S q => quadEdges q ⊆ S)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
  rw [← sum_mul, hdc, sum_mul, sum_congr rfl fun q hq => card_superset_mul_choose E k hq,
    sum_const, sum_const, card_powersetCard, smul_eq_mul, smul_eq_mul]
  apply le_of_eq
  ring

/-- The combinatorial core: for every `k ≤ m` there is a `C₄`-free `H ≤ G` and a
number `t` of deleted edges with `k ≤ e(H) + t` and `t · C(m,4) ≤ (2m)² · C(k,4)`;
for `k < 4` nothing is deleted. -/
theorem exists_free_add_deleted (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ #G.edgeFinset) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ ∃ t : ℕ, k ≤ H.edgeSet.ncard + t ∧
      t * (#G.edgeFinset).choose 4 ≤ (2 * #G.edgeFinset) ^ 2 * k.choose 4 ∧ (k < 4 → t = 0) := by
  obtain ⟨S, hS, hfew⟩ := exists_subset_few_quads G.edgeFinset hk
  obtain ⟨hSE, hSk⟩ := mem_powersetCard.mp hS
  set QS := (quads G.edgeFinset).filter (quadEdges · ⊆ S) with hQS
  let D : Finset (Sym2 V) := QS.image fun q => s(q 0, q 1)
  let H : SimpleGraph V := fromEdgeSet ((S \ D : Finset (Sym2 V)) : Set (Sym2 V))
  have hHG : H ≤ G := by
    intro a b hab
    rw [fromEdgeSet_adj] at hab
    have : s(a, b) ∈ S := (mem_sdiff.mp (mem_coe.mp hab.1)).1
    exact G.mem_edgeFinset.mp (hSE this)
  have hedges : H.edgeSet = ((S \ D : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left]
    rw [Set.disjoint_left]
    intro e he hdiag
    have heS : e ∈ G.edgeFinset := hSE (mem_sdiff.mp (mem_coe.mp he)).1
    exact G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp heS) hdiag
  refine ⟨H, hHG, ?_, #QS, ?_, ?_, ?_⟩
  · rintro ⟨f⟩
    let q : Fin 4 → V := fun i => f i
    have hinj : Function.Injective q := f.injective
    have hadj (i j : Fin 4) (hij : (cycleGraph 4).Adj i j) : s(q i, q j) ∈ S \ D := by
      have h := f.toHom.map_adj hij
      rw [fromEdgeSet_adj] at h
      exact mem_coe.mp h.1
    have h01 := hadj 0 1 (by decide)
    have h12 := hadj 1 2 (by decide)
    have h23 := hadj 2 3 (by decide)
    have h30 := hadj 3 0 (by decide)
    have hqS : quadEdges q ⊆ S := by
      simp only [quadEdges, insert_subset_iff, singleton_subset_iff]
      exact ⟨(mem_sdiff.mp h01).1, (mem_sdiff.mp h12).1, (mem_sdiff.mp h23).1,
        (mem_sdiff.mp h30).1⟩
    have hq : q ∈ QS := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hinj, hqS.trans hSE⟩, hqS⟩
    exact (mem_sdiff.mp h01).2 (mem_image.mpr ⟨q, hq, rfl⟩)
  · rw [hedges, Set.ncard_coe_finset]
    have h1 := le_card_sdiff D S
    have h2 : #D ≤ #QS := card_image_le
    omega
  · exact hfew.trans (Nat.mul_le_mul_right _ (card_quads_le G))
  · intro hk4
    rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq hqS
    have := card_le_card hqS
    rw [card_quadEdges (mem_filter.mp hq).2.1, hSk] at this
    omega

/-- `k(k-1)⋯(k-j+1) · m^j ≤ m(m-1)⋯(m-j+1) · k^j` for `k ≤ m`. -/
theorem descFactorial_mul_pow_le {k m : ℕ} (hkm : k ≤ m) (j : ℕ) :
    k.descFactorial j * m ^ j ≤ m.descFactorial j * k ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h : (k - j) * m ≤ (m - j) * k := by
      rcases le_or_gt j k with hjk | hjk
      · have hjm : j ≤ m := hjk.trans hkm
        zify [hjk, hjm]
        nlinarith
      · rw [Nat.sub_eq_zero_of_le hjk.le, zero_mul]
        exact Nat.zero_le _
    calc (k - j) * k.descFactorial j * (m ^ j * m)
        = (k.descFactorial j * m ^ j) * ((k - j) * m) := by ring
      _ ≤ (m.descFactorial j * k ^ j) * ((m - j) * k) := Nat.mul_le_mul ih h
      _ = (m - j) * m.descFactorial j * (k ^ j * k) := by ring

/-- `C(k,4) / C(m,4) ≤ (k/m)⁴` for `k ≤ m`, written without division. -/
theorem choose_four_mul_pow_le {k m : ℕ} (hkm : k ≤ m) :
    k.choose 4 * m ^ 4 ≤ m.choose 4 * k ^ 4 := by
  have h := descFactorial_mul_pow_le hkm 4
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos 4)

/-- If `8k³ ≤ m²` then the deletion count `t ≤ (2m)² C(k,4)/C(m,4) ≤ 4k⁴/m²` is at most `k/2`. -/
theorem two_mul_le_of_mul_choose_le {k m t : ℕ} (hk4 : 4 ≤ k) (hkm : k ≤ m)
    (h8 : 8 * k ^ 3 ≤ m ^ 2) (ht : t * m.choose 4 ≤ (2 * m) ^ 2 * k.choose 4) : 2 * t ≤ k := by
  have hm : 0 < m := by omega
  have hC : 0 < m.choose 4 := Nat.choose_pos (hk4.trans hkm)
  have h1 := choose_four_mul_pow_le hkm
  have h2 : t * m ^ 2 ≤ 4 * k ^ 4 := by
    have : (t * m ^ 2) * (m.choose 4 * m ^ 2) ≤ (4 * k ^ 4) * (m.choose 4 * m ^ 2) := by
      calc (t * m ^ 2) * (m.choose 4 * m ^ 2) = (t * m.choose 4) * m ^ 4 := by ring
        _ ≤ ((2 * m) ^ 2 * k.choose 4) * m ^ 4 := Nat.mul_le_mul_right _ ht
        _ = 4 * m ^ 2 * (k.choose 4 * m ^ 4) := by ring
        _ ≤ 4 * m ^ 2 * (m.choose 4 * k ^ 4) := Nat.mul_le_mul_left _ h1
        _ = (4 * k ^ 4) * (m.choose 4 * m ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have h3 : (2 * t) * m ^ 2 ≤ k * m ^ 2 := by
    calc (2 * t) * m ^ 2 = 2 * (t * m ^ 2) := by ring
      _ ≤ 2 * (4 * k ^ 4) := Nat.mul_le_mul_left _ h2
      _ = k * (8 * k ^ 3) := by ring
      _ ≤ k * m ^ 2 := Nat.mul_le_mul_left _ h8
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

/-- Integer form: a graph with `m ≥ 1` edges has a `C₄`-free subgraph with at least `k/2`
edges, for some `k ≥ 1` with `m² < 8(k+1)³`. -/
theorem exists_free_two_mul_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 1 ≤ #G.edgeFinset) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ ∃ k : ℕ, 1 ≤ k ∧
      (#G.edgeFinset) ^ 2 < 8 * (k + 1) ^ 3 ∧ k ≤ 2 * H.edgeSet.ncard := by
  set m := #G.edgeFinset with hmdef
  let P : ℕ → Prop := fun k => 8 * k ^ 3 ≤ m ^ 2
  set k₀ := Nat.findGreatest P m with hk₀
  have hspec : 8 * k₀ ^ 3 ≤ m ^ 2 := Nat.findGreatest_spec (P := P) (Nat.zero_le m) (by simp [P])
  have hk₀m : k₀ < m := by
    rcases (Nat.findGreatest_le (P := P) m).lt_or_eq with h | h
    · exact h
    · exfalso
      have h' : k₀ = m := h
      rw [h'] at hspec
      nlinarith
  have hgreat : ¬ 8 * (k₀ + 1) ^ 3 ≤ m ^ 2 :=
    Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self k₀) (by omega)
  set k := max k₀ 1 with hk
  have hkm : k ≤ m := max_le hk₀m.le hm
  obtain ⟨H, hHG, hfree, t, hkt, ht, ht0⟩ := exists_free_add_deleted G hkm
  have h2t : 2 * t ≤ k := by
    by_cases hk4 : k < 4
    · rw [ht0 hk4]; omega
    · have hkk : k = k₀ := by omega
      exact two_mul_le_of_mul_choose_le (by omega) hkm (hkk ▸ hspec) ht
  refine ⟨H, hHG, hfree, k, le_max_right _ _, ?_, by omega⟩
  have : (k₀ + 1) ^ 3 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  omega

/-- Every finite graph with `m` edges has a `C₄`-free subgraph with at least `m^{2/3}/8` edges. -/
theorem exists_free_rpow_le {W : Type*} [Fintype W] (G : SimpleGraph W) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
      (1 / 8 : ℝ) * (G.edgeSet.ncard : ℝ) ^ (2 / 3 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  classical
  have hmG : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rcases Nat.eq_zero_or_pos #G.edgeFinset with h0 | hpos
  · obtain ⟨H, hHG, hfree, -⟩ := exists_free_add_deleted G (Nat.zero_le #G.edgeFinset)
    refine ⟨H, hHG, hfree, ?_⟩
    rw [hmG, h0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact Nat.cast_nonneg _
  obtain ⟨H, hHG, hfree, k, hk1, hlt, hkH⟩ := exists_free_two_mul_ge G hpos
  refine ⟨H, hHG, hfree, ?_⟩
  rw [hmG]
  set m := #G.edgeFinset
  set x : ℝ := (m : ℝ) ^ (2 / 3 : ℝ) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx3 : x ^ 3 = (m : ℝ) ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlt' : (m : ℝ) ^ 2 < (4 * k : ℝ) ^ 3 := by
    have h1 : m ^ 2 < (4 * k) ^ 3 := by
      have : (k + 1) ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have : 8 * (2 * k) ^ 3 = (4 * k) ^ 3 := by ring
      omega
    exact_mod_cast h1
  have hxk : x ≤ 4 * k := by
    by_contra hcon
    push Not at hcon
    have : (4 * k : ℝ) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
    linarith
  have hkH' : (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast hkH
  linarith

/-- The main FC statement, with `c = 1/8`. -/
theorem erdos_1008 : ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
      c * (G.edgeSet.ncard : ℝ) ^ (2 / 3 : ℝ) ≤ (H.edgeSet.ncard : ℝ) :=
  ⟨1 / 8, by norm_num, fun _ _ G => exists_free_rpow_le G⟩

end ErdosSwarm.Erdos1008.Main
