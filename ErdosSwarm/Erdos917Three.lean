import ErdosSwarm.Erdos917Dirac

/-!
# Erdős Problem 917: joins of odd cycles

Joins of critical graphs are critical. If `G` is not `a`-colourable but becomes `a`-colourable
after deleting any vertex or edge, and `H` likewise with `b`, then their join `G ⊞ H`
is not `(a + b + 1)`-colourable but becomes so after any deletion (`crit_join`). The odd cycle is
such a graph with `a = 2` (`crit_cycle`). So the join of `j` copies of `C_m`, `m` odd, is
`3j`-critical with `jm + C(j, 2) m²` edges. This is FC `erdos_917.variants.erdos_three_dvd`
(`three_dvd`).
-/

open SimpleGraph

namespace ErdosSwarm.Erdos917Three

open ErdosSwarm.Erdos917Dirac

variable {V W : Type*}

/-- `G` is not `a`-colourable, but deleting any vertex or any edge makes it `a`-colourable. These
are the hypotheses of `isKCritical_of`. -/
def Crit (G : SimpleGraph V) (a : ℕ) : Prop :=
  ¬ G.Colorable a ∧ (∀ v, (G.induce {v}ᶜ).Colorable a) ∧
    ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Colorable a

/-- The join of `G` and `H`: their disjoint union plus all edges between the two sides. -/
def join (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ completeBipartiteGraph V W

variable {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

@[simp] theorem join_inl_inl {x y : V} : (join G H).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  simp [join]
@[simp] theorem join_inr_inr {x y : W} : (join G H).Adj (.inr x) (.inr y) ↔ H.Adj x y := by
  simp [join]
@[simp] theorem join_inl_inr {x : V} {y : W} : (join G H).Adj (.inl x) (.inr y) := by simp [join]
@[simp] theorem join_inr_inl {x : W} {y : V} : (join G H).Adj (.inr x) (.inl y) := by simp [join]

theorem colorable_of_nat (G : SimpleGraph V) {n : ℕ} (c : V → ℕ) (hb : ∀ x, c x < n)
    (h : ∀ x y, G.Adj x y → c x ≠ c y) : G.Colorable n :=
  ⟨Coloring.mk (fun x => ⟨c x, hb x⟩) (fun {x y} hxy heq => h x y hxy (congrArg Fin.val heq))⟩

theorem colorable_induce_of_nat (G : SimpleGraph V) (v : V) {n : ℕ} (c : V → ℕ)
    (hb : ∀ x, x ≠ v → c x < n) (h : ∀ x y, G.Adj x y → x ≠ v → y ≠ v → c x ≠ c y) :
    (G.induce {v}ᶜ).Colorable n :=
  ⟨Coloring.mk (fun x => ⟨c x.1, hb x.1 x.2⟩) (fun {x y} hxy heq =>
    h _ _ (by simpa using hxy) x.2 y.2 (congrArg Fin.val heq))⟩

theorem colorable_deleteEdges_of_nat (G : SimpleGraph V) (e : Sym2 V) {n : ℕ} (c : V → ℕ)
    (hb : ∀ x, c x < n) (h : ∀ x y, G.Adj x y → s(x, y) ≠ e → c x ≠ c y) :
    (G.deleteEdges {e}).Colorable n :=
  ⟨Coloring.mk (fun x => ⟨c x, hb x⟩) (fun {x y} hxy heq => by
    rw [deleteEdges_adj] at hxy
    exact h _ _ hxy.1 (by simpa using hxy.2) (congrArg Fin.val heq))⟩

/-- A colouring with `n` colours, shifted to the colours `base, …, base + n - 1`. -/
theorem exists_nat_of_colorable (h : G.Colorable n) (base : ℕ) :
    ∃ c : V → ℕ, (∀ x, base ≤ c x ∧ c x < base + n) ∧ ∀ x y, G.Adj x y → c x ≠ c y := by
  obtain ⟨C⟩ := h
  refine ⟨fun x => base + (C x).val, fun x => ⟨Nat.le_add_right _ _, ?_⟩,
    fun x y hxy heq => C.valid hxy (Fin.ext (Nat.add_left_cancel heq))⟩
  have := (C x).isLt
  show base + (C x).val < base + n
  omega

/-- A colouring of `G - v` with colours `base, …, base + n - 1`, giving `v` the colour `p`. -/
theorem exists_nat_of_induce {v : V} (h : (G.induce {v}ᶜ).Colorable n) (base p : ℕ) :
    ∃ c : V → ℕ, c v = p ∧ (∀ x, x ≠ v → base ≤ c x ∧ c x < base + n) ∧
      ∀ x y, G.Adj x y → x ≠ v → y ≠ v → c x ≠ c y := by
  classical
  obtain ⟨C⟩ := h
  refine ⟨fun x => if hx : x = v then p else base + (C ⟨x, hx⟩).val, by simp, fun x hx => ?_,
    fun x y hxy hx hy heq => ?_⟩
  · simp only [hx, dite_false]
    have := (C ⟨x, hx⟩).isLt
    omega
  · simp only [hx, hy, dite_false] at heq
    exact C.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) (by simpa using hxy) (Fin.ext (by omega))

theorem exists_nat_of_deleteEdges {e : Sym2 V} (h : (G.deleteEdges {e}).Colorable n) :
    ∃ c : V → ℕ, (∀ x, c x < n) ∧ ∀ x y, G.Adj x y → s(x, y) ≠ e → c x ≠ c y := by
  obtain ⟨C⟩ := h
  exact ⟨fun x => (C x).val, fun x => (C x).isLt, fun x y hxy he heq =>
    C.valid (deleteEdges_adj.mpr ⟨hxy, by simpa using he⟩) (Fin.ext heq)⟩

/-- A colouring of a graph that is not `a`-colourable uses at least `a + 1` colours. -/
theorem le_card_image [Fintype V] {a : ℕ} (hG : ¬ G.Colorable a) {α : Type*} [DecidableEq α]
    (c : V → α) (hc : ∀ i j, G.Adj i j → c i ≠ c j) : a + 1 ≤ (Finset.univ.image c).card := by
  by_contra hlt
  apply hG
  let C : G.Coloring (Finset.univ.image c) :=
    Coloring.mk (fun i => ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i)⟩)
      (fun {i j} h heq => hc i j h (congrArg Subtype.val heq))
  have := C.colorable
  rw [Fintype.card_coe] at this
  exact this.mono (by omega)

theorem sym2_inl_ne {x y z u : V}
    (h : s((Sum.inl z : V ⊕ W), Sum.inl u) ≠ s(Sum.inl x, Sum.inl y)) : s(z, u) ≠ s(x, y) := by
  intro h'
  apply h
  rw [Sym2.eq_iff] at h' ⊢
  simpa using h'

theorem sym2_inr_ne {x y z u : W}
    (h : s((Sum.inr z : V ⊕ W), Sum.inr u) ≠ s(Sum.inr x, Sum.inr y)) : s(z, u) ≠ s(x, y) := by
  intro h'
  apply h
  rw [Sym2.eq_iff] at h' ⊢
  simpa using h'

/-- The join of two critical graphs is critical. -/
theorem crit_join [Fintype V] [Fintype W] [Nonempty V] [Nonempty W] {a b : ℕ}
    (hG : Crit G a) (hH : Crit H b) : Crit (join G H) (a + b + 1) := by
  classical
  have hGc : G.Colorable (a + 1) :=
    ErdosSwarm.Erdos944.colorable_succ_of_induce_compl G (Classical.arbitrary V) (hG.2.1 _)
  have hHc : H.Colorable (b + 1) :=
    ErdosSwarm.Erdos944.colorable_succ_of_induce_compl H (Classical.arbitrary W) (hH.2.1 _)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c⟩
    have hL := le_card_image hG.1 (fun i => c (.inl i))
      (fun i j h => c.valid (join_inl_inl.mpr h))
    have hR := le_card_image hH.1 (fun i => c (.inr i))
      (fun i j h => c.valid (join_inr_inr.mpr h))
    have hdisj : Disjoint (Finset.univ.image (fun i => c (.inl i)))
        (Finset.univ.image (fun i => c (.inr i))) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx'
      exact c.valid (join_inl_inr (G := G) (H := H) (x := i) (y := j)) hj.symm
    have := Finset.card_union_of_disjoint hdisj
    have hle := Finset.card_le_univ (Finset.univ.image (fun i => c (.inl i)) ∪
      Finset.univ.image (fun i => c (.inr i)))
    simp only [Fintype.card_fin] at hle
    omega
  · rintro (v | w)
    · obtain ⟨c, -, hcb, hc⟩ := exists_nat_of_induce (hG.2.1 v) 0 0
      obtain ⟨d, hdb, hd⟩ := exists_nat_of_colorable hHc a
      refine colorable_induce_of_nat _ _ (Sum.elim c d) ?_ ?_
      · rintro (x | y) hx
        · have := hcb x (by simpa using hx); simp only [Sum.elim_inl]; omega
        · have := hdb y; simp only [Sum.elim_inr]; omega
      · rintro (x | x) (y | y) hxy hx hy
        · exact hc x y (join_inl_inl.mp hxy) (by simpa using hx) (by simpa using hy)
        · have := hcb x (by simpa using hx); have := hdb y
          simp only [Sum.elim_inl, Sum.elim_inr]; omega
        · have := hcb y (by simpa using hy); have := hdb x
          simp only [Sum.elim_inl, Sum.elim_inr]; omega
        · exact hd x y (join_inr_inr.mp hxy)
    · obtain ⟨c, hcb, hc⟩ := exists_nat_of_colorable hGc 0
      obtain ⟨d, -, hdb, hd⟩ := exists_nat_of_induce (hH.2.1 w) (a + 1) 0
      refine colorable_induce_of_nat _ _ (Sum.elim c d) ?_ ?_
      · rintro (x | y) hy
        · have := hcb x; simp only [Sum.elim_inl]; omega
        · have := hdb y (by simpa using hy); simp only [Sum.elim_inr]; omega
      · rintro (x | x) (y | y) hxy hx hy
        · exact hc x y (join_inl_inl.mp hxy)
        · have := hcb x; have := hdb y (by simpa using hy)
          simp only [Sum.elim_inl, Sum.elim_inr]; omega
        · have := hcb y; have := hdb x (by simpa using hx)
          simp only [Sum.elim_inl, Sum.elim_inr]; omega
        · exact hd x y (join_inr_inr.mp hxy) (by simpa using hx) (by simpa using hy)
  · intro e he
    induction e using Sym2.ind with
    | _ p q =>
      rw [mem_edgeSet] at he
      rcases p with x | x <;> rcases q with y | y
      · obtain ⟨c, hcb, hc⟩ := exists_nat_of_deleteEdges (hG.2.2 s(x, y) (join_inl_inl.mp he))
        obtain ⟨d, hdb, hd⟩ := exists_nat_of_colorable hHc a
        refine colorable_deleteEdges_of_nat _ _ (Sum.elim c d) ?_ ?_
        · rintro (z | z)
          · have := hcb z; simp only [Sum.elim_inl]; omega
          · have := hdb z; simp only [Sum.elim_inr]; omega
        · rintro (z | z) (u | u) hzu hne
          · exact hc z u (join_inl_inl.mp hzu) (sym2_inl_ne hne)
          · have := hcb z; have := hdb u; simp only [Sum.elim_inl, Sum.elim_inr]; omega
          · have := hcb u; have := hdb z; simp only [Sum.elim_inl, Sum.elim_inr]; omega
          · exact hd z u (join_inr_inr.mp hzu)
      · obtain ⟨c, hcx, hcb, hc⟩ := exists_nat_of_induce (hG.2.1 x) 0 a
        obtain ⟨d, hdy, hdb, hd⟩ := exists_nat_of_induce (hH.2.1 y) (a + 1) a
        have hc' : ∀ z, c z ≤ a ∧ (c z = a → z = x) := fun z => by
          by_cases hz : z = x
          · subst hz; exact ⟨hcx.le, fun _ => rfl⟩
          · have := hcb z hz; exact ⟨by omega, fun h => absurd h (by omega)⟩
        have hd' : ∀ u, a ≤ d u ∧ d u < a + b + 1 ∧ (d u = a → u = y) := fun u => by
          by_cases hu : u = y
          · subst hu; exact ⟨hdy.ge, by omega, fun _ => rfl⟩
          · have := hdb u hu; exact ⟨by omega, by omega, fun h => absurd h (by omega)⟩
        refine colorable_deleteEdges_of_nat _ _ (Sum.elim c d) ?_ ?_
        · rintro (z | z)
          · have := hc' z; simp only [Sum.elim_inl]; omega
          · have := hd' z; simp only [Sum.elim_inr]; omega
        · rintro (z | z) (u | u) hzu hne
          · have hzu := join_inl_inl.mp hzu
            simp only [Sum.elim_inl]
            by_cases hz : z = x
            · subst hz
              have := hcb u (fun h => G.ne_of_adj hzu h.symm); omega
            · by_cases hu : u = x
              · subst hu; have := hcb z hz; omega
              · exact hc z u hzu hz hu
          · simp only [Sum.elim_inl, Sum.elim_inr]
            intro heq
            have h1 := hc' z; have h2 := hd' u
            obtain rfl := h1.2 (by omega)
            obtain rfl := h2.2.2 (by omega)
            exact hne rfl
          · simp only [Sum.elim_inl, Sum.elim_inr]
            intro heq
            have h1 := hc' u; have h2 := hd' z
            obtain rfl := h1.2 (by omega)
            obtain rfl := h2.2.2 (by omega)
            exact hne Sym2.eq_swap
          · have hzu := join_inr_inr.mp hzu
            simp only [Sum.elim_inr]
            by_cases hz : z = y
            · subst hz
              have := hdb u (fun h => H.ne_of_adj hzu h.symm); omega
            · by_cases hu : u = y
              · subst hu; have := hdb z hz; omega
              · exact hd z u hzu hz hu
      · obtain ⟨c, hcy, hcb, hc⟩ := exists_nat_of_induce (hG.2.1 y) 0 a
        obtain ⟨d, hdx, hdb, hd⟩ := exists_nat_of_induce (hH.2.1 x) (a + 1) a
        have hc' : ∀ z, c z ≤ a ∧ (c z = a → z = y) := fun z => by
          by_cases hz : z = y
          · subst hz; exact ⟨hcy.le, fun _ => rfl⟩
          · have := hcb z hz; exact ⟨by omega, fun h => absurd h (by omega)⟩
        have hd' : ∀ u, a ≤ d u ∧ d u < a + b + 1 ∧ (d u = a → u = x) := fun u => by
          by_cases hu : u = x
          · subst hu; exact ⟨hdx.ge, by omega, fun _ => rfl⟩
          · have := hdb u hu; exact ⟨by omega, by omega, fun h => absurd h (by omega)⟩
        refine colorable_deleteEdges_of_nat _ _ (Sum.elim c d) ?_ ?_
        · rintro (z | z)
          · have := hc' z; simp only [Sum.elim_inl]; omega
          · have := hd' z; simp only [Sum.elim_inr]; omega
        · rintro (z | z) (u | u) hzu hne
          · have hzu := join_inl_inl.mp hzu
            simp only [Sum.elim_inl]
            by_cases hz : z = y
            · subst hz
              have := hcb u (fun h => G.ne_of_adj hzu h.symm); omega
            · by_cases hu : u = y
              · subst hu; have := hcb z hz; omega
              · exact hc z u hzu hz hu
          · simp only [Sum.elim_inl, Sum.elim_inr]
            intro heq
            have h1 := hc' z; have h2 := hd' u
            obtain rfl := h1.2 (by omega)
            obtain rfl := h2.2.2 (by omega)
            exact hne Sym2.eq_swap
          · simp only [Sum.elim_inl, Sum.elim_inr]
            intro heq
            have h1 := hc' u; have h2 := hd' z
            obtain rfl := h1.2 (by omega)
            obtain rfl := h2.2.2 (by omega)
            exact hne rfl
          · have hzu := join_inr_inr.mp hzu
            simp only [Sum.elim_inr]
            by_cases hz : z = x
            · subst hz
              have := hdb u (fun h => H.ne_of_adj hzu h.symm); omega
            · by_cases hu : u = x
              · subst hu; have := hdb z hz; omega
              · exact hd z u hzu hz hu
      · obtain ⟨c, hcb, hc⟩ := exists_nat_of_colorable hGc 0
        obtain ⟨d, hdb, hd⟩ := exists_nat_of_deleteEdges (hH.2.2 s(x, y) (join_inr_inr.mp he))
        refine colorable_deleteEdges_of_nat _ _ (Sum.elim c (fun u => a + 1 + d u)) ?_ ?_
        · rintro (z | z)
          · have := hcb z; simp only [Sum.elim_inl]; omega
          · have := hdb z; simp only [Sum.elim_inr]; omega
        · rintro (z | z) (u | u) hzu hne
          · exact hc z u (join_inl_inl.mp hzu)
          · have := hcb z; simp only [Sum.elim_inl, Sum.elim_inr]; omega
          · have := hcb u; simp only [Sum.elim_inl, Sum.elim_inr]; omega
          · have := hd z u (join_inr_inr.mp hzu) (sym2_inr_ne hne)
            simp only [Sum.elim_inr]; omega

/-- The odd cycle `C_{2k+3}` is not `2`-colourable, but becomes so after deleting a vertex or an
edge: cut it into a path and colour alternately. -/
theorem crit_cycle (k : ℕ) : Crit (cycleGraph (2 * k + 3)) 2 := by
  refine ⟨cycle_not_two k, fun v => ?_, fun e he => ?_⟩
  · refine colorable_induce_of_nat _ v (fun i => cut (2 * k + 3) v.val i)
      (fun x _ => cut_lt _ _ _) ?_
    intro x y hxy hx hy
    have hx' : x.val ≠ v.val := fun h => hx (Fin.ext h)
    have hy' : y.val ≠ v.val := fun h => hy (Fin.ext h)
    exact cut_ne v.isLt hxy (by tauto)
  · induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at he
      obtain ⟨t, ht, hab⟩ := exists_head he
      refine colorable_deleteEdges_of_nat _ _ (fun i => cut (2 * k + 3) t i)
        (fun x => cut_lt _ _ _) ?_
      intro x y hxy hne
      apply cut_ne ht hxy
      intro hh
      apply hne
      rcases head_unique hab (i := x) (j := y) hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap

theorem ncard_edgeSet_cycle (k : ℕ) : (cycleGraph (2 * k + 3)).edgeSet.ncard = 2 * k + 3 := by
  classical
  have hdeg : ∀ i : Fin (2 * k + 3), (cycleGraph (2 * k + 3)).degree i = 2 := by
    intro i
    have := cycleGraph_degree_three_le (n := 2 * k) (v := i)
    rw [← card_neighborFinset_eq_degree] at this ⊢
    convert this
  have hsum := sum_degrees_eq_twice_card_edges (cycleGraph (2 * k + 3))
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- The join has the edges of both sides and all `|V| · |W|` edges between them. -/
theorem ncard_edgeSet_join [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (join G H).edgeSet.ncard =
      G.edgeSet.ncard + H.edgeSet.ncard + Fintype.card V * Fintype.card W := by
  classical
  have hdegG : ∀ v, (join G H).degree (.inl v) = G.degree v + Fintype.card W := by
    intro v
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
      Fintype.sum_sum_type, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
      Finset.card_filter]
    simp only [join_inl_inl, join_inl_inr, if_true, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
  have hdegH : ∀ w, (join G H).degree (.inr w) = H.degree w + Fintype.card V := by
    intro w
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
      Fintype.sum_sum_type, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
      Finset.card_filter]
    simp only [join_inr_inr, join_inr_inl, if_true, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
    ring
  have hsum := sum_degrees_eq_twice_card_edges (join G H)
  have hG := sum_degrees_eq_twice_card_edges G
  have hH := sum_degrees_eq_twice_card_edges H
  rw [Fintype.sum_sum_type] at hsum
  simp only [hdegG, hdegH, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  rw [← coe_edgeFinset, ← coe_edgeFinset, ← coe_edgeFinset, Set.ncard_coe_finset,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  nlinarith

/-- The join of `j + 1` copies of `C_{2k+3}` exists with the expected size, criticality and
number of edges. -/
theorem exists_join_cycles (k : ℕ) : ∀ j : ℕ, ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T)
    (G : SimpleGraph T), Fintype.card T = (2 * k + 3) * (j + 1) ∧ Crit G (3 * j + 2) ∧
      G.edgeSet.ncard = (j + 1) * (2 * k + 3) + (j + 1).choose 2 * (2 * k + 3) ^ 2
  | 0 => ⟨Fin (2 * k + 3), inferInstance, ⟨⟨0, by omega⟩⟩, cycleGraph _, by simp, crit_cycle k,
      by rw [ncard_edgeSet_cycle]; simp⟩
  | j + 1 => by
    obtain ⟨T, _, _, G, hcard, hcrit, hedge⟩ := exists_join_cycles k j
    refine ⟨Fin (2 * k + 3) ⊕ T, inferInstance, inferInstance, join (cycleGraph _) G, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_fin, hcard]
      ring
    · have := crit_join (crit_cycle k) hcrit
      rwa [show 2 + (3 * j + 2) + 1 = 3 * (j + 1) + 2 by ring] at this
    · rw [ncard_edgeSet_join, ncard_edgeSet_cycle, hedge, Fintype.card_fin, hcard,
        Nat.choose_succ_succ (j + 1) 1, Nat.choose_one_right]
      ring

/-- Erdős's observation: for `3 ∣ k` and odd `m ≥ 3`, the join of `k / 3` copies of `C_m` is
`k`-critical, so `f_k(mk/3) ≥ ½ (1 - 1/(k/3)) (mk/3)² + mk/3`. -/
theorem three_dvd (k : ℕ) (hk : 3 ≤ k) (h3 : 3 ∣ k) (m : ℕ) (hm : Odd m) (hm3 : 3 ≤ m) :
    Erdos917.conjecturedValue k (m * (k / 3)) + ((m * (k / 3) : ℕ) : ℝ) ≤
      (Erdos917.f k (m * (k / 3)) : ℝ) := by
  obtain ⟨i, rfl⟩ := h3
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨r, rfl⟩ := hm
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hk3 : 3 * (j + 1) / 3 = j + 1 := by omega
  have hm' : 2 * (s + 1) + 1 = 2 * s + 3 := by ring
  rw [hk3, hm']
  obtain ⟨T, _, _, G, hcard, hcrit, hedge⟩ := exists_join_cycles s j
  have hG : Erdos917.IsKCritical G (3 * (j + 1)) := by
    have := isKCritical_of G (3 * j + 2) hcrit.1 hcrit.2.1 hcrit.2.2
    rwa [show 3 * j + 2 + 1 = 3 * (j + 1) by ring] at this
  let e : T ≃ Fin ((2 * s + 3) * (j + 1)) := Fintype.equivFinOfCardEq hcard
  let φ : G ≃g G.map e.toEmbedding := Iso.map e _
  have h1 := Erdos917.edgeSet_ncard_le_f (isKCritical_of_iso φ hG)
  have h2 : (G.map e.toEmbedding).edgeSet.ncard = G.edgeSet.ncard := by
    classical
    rw [← coe_edgeFinset, ← coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact φ.card_edgeFinset_eq.symm
  rw [h2, hedge] at h1
  have h1' : (((j + 1) * (2 * s + 3) + (j + 1).choose 2 * (2 * s + 3) ^ 2 : ℕ) : ℝ) ≤
      (Erdos917.f (3 * (j + 1)) ((2 * s + 3) * (j + 1)) : ℝ) := by exact_mod_cast h1
  refine le_trans (le_of_eq ?_) h1'
  unfold Erdos917.conjecturedValue
  rw [hk3]
  push_cast
  rw [Nat.cast_choose_two]
  field_simp
  push_cast
  ring

end ErdosSwarm.Erdos917Three
