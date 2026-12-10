import FormalConjectures.ErdosProblems.«917»
import ErdosSwarm.Erdos944Criterion

/-!
# Erdős Problem 917: Dirac's 6-critical graphs

Dirac's graph `dirac m` on `Fin m ⊕ Fin m` is two copies of the cycle `C_m` with all `m²` edges
between the copies. For odd `m = 2k + 3` it is `6`-critical in the FC sense (`IsKCritical`):

* it is not `5`-colourable, since each odd cycle needs three colours and the two copies share
  no colour (`dirac_not_five`);
* deleting any vertex leaves a path on one side, coloured with two colours, beside an odd cycle
  coloured with three (`dirac_induce_inl`, `dirac_induce_inr`);
* deleting a cycle edge turns that copy into a path, and deleting a cross edge `(i, j)` lets `i`
  and `j` share the colour `2` while each copy is cut into a path at that vertex (`dirac_delete`).

It has `m · (m + 2)` edges (`dirac_card_edges`: every vertex has degree `m + 2`). With
`m = 2n + 1` this gives FC `erdos_917.variants.dirac`, `f₆(4n + 2) ≥ 4n² + 8n + 3` (`f_six_ge`).
-/

open SimpleGraph

namespace ErdosSwarm.Erdos917Dirac

theorem fin_sub_val_eq_one {m : ℕ} (u v : Fin m) :
    (u - v).val = 1 ↔ u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val + 1 = m ∧ 1 < m) := by
  rcases m with _ | m
  · exact u.elim0
  rw [Fin.val_sub]
  have hu := u.isLt
  have hv := v.isLt
  by_cases h : v.val ≤ u.val
  · rw [show m + 1 - v.val + u.val = (u.val - v.val) + (m + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem cycle_adj_iff {m : ℕ} (u v : Fin m) :
    (cycleGraph m).Adj u v ↔ u.val = v.val + 1 ∨ v.val = u.val + 1 ∨
      (u.val = 0 ∧ v.val + 1 = m ∧ 1 < m) ∨ (v.val = 0 ∧ u.val + 1 = m ∧ 1 < m) := by
  rw [cycleGraph_adj', fin_sub_val_eq_one, fin_sub_val_eq_one]
  omega

/-- The 2-colouring of `C_m` cut at the edge entering `t`. -/
def cut (m t : ℕ) (i : Fin m) : ℕ :=
  (if t ≤ i.val then i.val - t else i.val + m - t) % 2

/-- The predecessor of `t` around the cycle. -/
def pred (m t : ℕ) : ℕ := if t = 0 then m - 1 else t - 1

theorem cut_ne {k t : ℕ} (ht : t < 2 * k + 3) {i j : Fin (2 * k + 3)}
    (hij : (cycleGraph (2 * k + 3)).Adj i j)
    (hcut : ¬ ((i.val = t ∧ j.val = pred (2 * k + 3) t) ∨
      (j.val = t ∧ i.val = pred (2 * k + 3) t))) :
    cut (2 * k + 3) t i ≠ cut (2 * k + 3) t j := by
  rw [cycle_adj_iff] at hij
  have hi := i.isLt
  have hj := j.isLt
  unfold cut pred at *
  split_ifs at * <;> omega


theorem cut_lt (m t : ℕ) (i : Fin m) : cut m t i < 2 := Nat.mod_lt _ (by norm_num)

/-- Dirac's graph: two copies of `C_m` with all edges between the copies. -/
def dirac (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) :=
  (cycleGraph m ⊕g cycleGraph m) ⊔ completeBipartiteGraph (Fin m) (Fin m)

variable {m : ℕ}

@[simp] theorem dirac_inl_inl {i j : Fin m} :
    (dirac m).Adj (.inl i) (.inl j) ↔ (cycleGraph m).Adj i j := by simp [dirac]
@[simp] theorem dirac_inr_inr {i j : Fin m} :
    (dirac m).Adj (.inr i) (.inr j) ↔ (cycleGraph m).Adj i j := by simp [dirac]
@[simp] theorem dirac_inl_inr {i j : Fin m} : (dirac m).Adj (.inl i) (.inr j) := by simp [dirac]
@[simp] theorem dirac_inr_inl {i j : Fin m} : (dirac m).Adj (.inr i) (.inl j) := by simp [dirac]

theorem cycle_not_two (k : ℕ) : ¬ (cycleGraph (2 * k + 3)).Colorable 2 := by
  intro h
  have h3 := chromaticNumber_cycleGraph_of_odd (2 * k + 3) (by omega) ⟨k + 1, by ring⟩
  have := h.chromaticNumber_le
  rw [h3] at this
  norm_num at this

/-- Any colouring uses at least three colours on an odd cycle. -/
theorem three_le_card_image (k : ℕ) {α : Type*} [DecidableEq α] (c : Fin (2 * k + 3) → α)
    (hc : ∀ i j, (cycleGraph (2 * k + 3)).Adj i j → c i ≠ c j) :
    3 ≤ (Finset.univ.image c).card := by
  by_contra hlt
  apply cycle_not_two k
  let C : (cycleGraph (2 * k + 3)).Coloring (Finset.univ.image c) :=
    Coloring.mk (fun i => ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i)⟩)
      (fun {i j} h heq => hc i j h (congrArg Subtype.val heq))
  have := C.colorable
  rw [Fintype.card_coe] at this
  exact this.mono (by omega)

theorem dirac_not_five (k : ℕ) : ¬ (dirac (2 * k + 3)).Colorable 5 := by
  rintro ⟨c⟩
  classical
  have hL := three_le_card_image k (fun i => c (.inl i))
    (fun i j h => c.valid (dirac_inl_inl.mpr h))
  have hR := three_le_card_image k (fun i => c (.inr i))
    (fun i j h => c.valid (dirac_inr_inr.mpr h))
  have hdisj : Disjoint (Finset.univ.image (fun i => c (.inl i)))
      (Finset.univ.image (fun i => c (.inr i))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx'
    exact c.valid (dirac_inl_inr (i := i) (j := j)) hj.symm
  have := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_univ (Finset.univ.image (fun i => c (.inl i)) ∪
    Finset.univ.image (fun i => c (.inr i)))
  simp only [Fintype.card_fin] at hle
  omega


theorem colorable_induce_of {V : Type*} (G : SimpleGraph V) (v : V) {n : ℕ} (c : V → Fin n)
    (h : ∀ x y, G.Adj x y → x ≠ v → y ≠ v → c x ≠ c y) : (G.induce {v}ᶜ).Colorable n :=
  ⟨Coloring.mk (fun x => c x.1) (fun {x y} hxy => h _ _ (by simpa using hxy) x.2 y.2)⟩

theorem colorable_deleteEdges_of {V : Type*} (G : SimpleGraph V) (e : Sym2 V) {n : ℕ}
    (c : V → Fin n) (h : ∀ x y, G.Adj x y → s(x, y) ≠ e → c x ≠ c y) :
    (G.deleteEdges {e}).Colorable n :=
  ⟨Coloring.mk c (fun {x y} hxy => by
    rw [deleteEdges_adj] at hxy
    exact h _ _ hxy.1 (by simpa using hxy.2))⟩

/-- Two colours `0, 1` on the cycle, cut at the edge entering `t`. -/
def two (m t : ℕ) (i : Fin m) : Fin 5 := ⟨cut m t i, by have := cut_lt m t i; omega⟩

/-- Three colours on the cycle: `t` alone gets `2`, the rest `0, 1`. -/
def three (m t : ℕ) (i : Fin m) : Fin 5 :=
  if i.val = t then 2 else two m t i

theorem two_lt (m t : ℕ) (i : Fin m) : (two m t i).val < 2 := cut_lt m t i

theorem three_ne {k t : ℕ} (ht : t < 2 * k + 3) {i j : Fin (2 * k + 3)}
    (hij : (cycleGraph (2 * k + 3)).Adj i j) : three _ t i ≠ three _ t j := by
  have h1 := two_lt (2 * k + 3) t i
  have h2 := two_lt (2 * k + 3) t j
  have hne : i.val ≠ j.val := fun h => (cycleGraph _).ne_of_adj hij (Fin.ext h)
  unfold three
  split_ifs with hi hj hj
  · omega
  · intro h; rw [← h] at h2; simp at h2
  · intro h; rw [h] at h1; simp at h1
  · intro h
    apply cut_ne ht hij
    · unfold pred; omega
    · exact congrArg Fin.val h

theorem three_le (m t : ℕ) (i : Fin m) : (three m t i).val ≤ 2 := by
  unfold three; split_ifs
  · simp
  · have := two_lt m t i; omega

theorem three_eq_two {m t : ℕ} {i : Fin m} (h : (three m t i).val = 2) : i.val = t := by
  unfold three at h; split_ifs at h with hi
  · exact hi
  · have := two_lt m t i; omega

/-- The colour `a + x` in `Fin 5`, for `x ≤ 2` and `a ≤ 2`. -/
def shift (a : ℕ) (x : Fin 5) : Fin 5 := ⟨(a + x.val) % 5, Nat.mod_lt _ (by norm_num)⟩

/-- `t` is the head of the edge `{a, b}` of the cycle. -/
def IsHead (m t : ℕ) (a b : ℕ) : Prop := (a = t ∧ b = pred m t) ∨ (b = t ∧ a = pred m t)

theorem exists_head {k : ℕ} {a b : Fin (2 * k + 3)} (h : (cycleGraph (2 * k + 3)).Adj a b) :
    ∃ t < 2 * k + 3, IsHead (2 * k + 3) t a.val b.val := by
  rw [cycle_adj_iff] at h
  have ha := a.isLt
  have hb := b.isLt
  unfold IsHead pred
  rcases h with h | h | h | h
  · exact ⟨a.val, ha, by split_ifs <;> omega⟩
  · exact ⟨b.val, hb, by split_ifs <;> omega⟩
  · exact ⟨0, by omega, by split_ifs <;> omega⟩
  · exact ⟨0, by omega, by split_ifs <;> omega⟩

theorem head_unique {m t : ℕ} {i j a b : Fin m} (hab : IsHead m t a.val b.val)
    (hij : IsHead m t i.val j.val) : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have : (i.val = a.val ∧ j.val = b.val) ∨ (i.val = b.val ∧ j.val = a.val) := by
    unfold IsHead pred at *; split_ifs at * <;> omega
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
  · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩

theorem two_ne_of_head {k t : ℕ} (ht : t < 2 * k + 3) {i j : Fin (2 * k + 3)}
    (hij : (cycleGraph (2 * k + 3)).Adj i j) (h : ¬ IsHead (2 * k + 3) t i.val j.val) :
    two _ t i ≠ two _ t j := by
  intro heq
  exact cut_ne ht hij (by unfold IsHead at h; tauto) (congrArg Fin.val heq)

theorem two_ne_of_ne {k t : ℕ} (ht : t < 2 * k + 3) {i j : Fin (2 * k + 3)}
    (hij : (cycleGraph (2 * k + 3)).Adj i j) (hi : i.val ≠ t) (hj : j.val ≠ t) :
    two _ t i ≠ two _ t j :=
  two_ne_of_head ht hij (by unfold IsHead; tauto)

/-- Colours `2, 3, 4` on the cycle. -/
def high (m : ℕ) (i : Fin m) : Fin 5 := ⟨2 + (three m 0 i).val, by have := three_le m 0 i; omega⟩

theorem high_ne {k : ℕ} {i j : Fin (2 * k + 3)} (hij : (cycleGraph (2 * k + 3)).Adj i j) :
    high _ i ≠ high _ j := by
  intro h
  apply three_ne (t := 0) (by omega) hij
  have := congrArg Fin.val h
  simp only [high] at this
  exact Fin.ext (by omega)

theorem two_ne_high (m t : ℕ) (i j : Fin m) : two m t i ≠ high m j := by
  intro h
  have := congrArg Fin.val h
  have := two_lt m t i
  simp only [high] at *
  omega

theorem dirac_induce_inl (k : ℕ) (v : Fin (2 * k + 3)) :
    ((dirac (2 * k + 3)).induce {.inl v}ᶜ).Colorable 5 := by
  refine colorable_induce_of _ _ (Sum.elim (two _ v.val) (high _)) ?_
  rintro (i | i) (j | j) hxy hx hy
  · have hi : i.val ≠ v.val := fun h => hx (by rw [Fin.ext h])
    have hj : j.val ≠ v.val := fun h => hy (by rw [Fin.ext h])
    exact two_ne_of_ne v.isLt (dirac_inl_inl.mp hxy) hi hj
  · exact two_ne_high _ _ _ _
  · exact (two_ne_high _ _ _ _).symm
  · exact high_ne (dirac_inr_inr.mp hxy)

theorem dirac_induce_inr (k : ℕ) (v : Fin (2 * k + 3)) :
    ((dirac (2 * k + 3)).induce {.inr v}ᶜ).Colorable 5 := by
  refine colorable_induce_of _ _ (Sum.elim (high _) (two _ v.val)) ?_
  rintro (i | i) (j | j) hxy hx hy
  · exact high_ne (dirac_inl_inl.mp hxy)
  · exact (two_ne_high _ _ _ _).symm
  · exact two_ne_high _ _ _ _
  · have hi : i.val ≠ v.val := fun h => hx (by rw [Fin.ext h])
    have hj : j.val ≠ v.val := fun h => hy (by rw [Fin.ext h])
    exact two_ne_of_ne v.isLt (dirac_inr_inr.mp hxy) hi hj


theorem dirac_delete_inl_inl (k : ℕ) {a b : Fin (2 * k + 3)}
    (hab : (cycleGraph (2 * k + 3)).Adj a b) :
    ((dirac (2 * k + 3)).deleteEdges {s(.inl a, .inl b)}).Colorable 5 := by
  obtain ⟨t, ht, hhead⟩ := exists_head hab
  refine colorable_deleteEdges_of _ _ (Sum.elim (two _ t) (high _)) ?_
  rintro (i | i) (j | j) hxy hne
  · refine two_ne_of_head ht (dirac_inl_inl.mp hxy) (fun hh => hne ?_)
    rcases head_unique hhead hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  · exact two_ne_high _ _ _ _
  · exact (two_ne_high _ _ _ _).symm
  · exact high_ne (dirac_inr_inr.mp hxy)

theorem dirac_delete_inr_inr (k : ℕ) {a b : Fin (2 * k + 3)}
    (hab : (cycleGraph (2 * k + 3)).Adj a b) :
    ((dirac (2 * k + 3)).deleteEdges {s(.inr a, .inr b)}).Colorable 5 := by
  obtain ⟨t, ht, hhead⟩ := exists_head hab
  refine colorable_deleteEdges_of _ _ (Sum.elim (high _) (two _ t)) ?_
  rintro (i | i) (j | j) hxy hne
  · exact high_ne (dirac_inl_inl.mp hxy)
  · exact (two_ne_high _ _ _ _).symm
  · exact two_ne_high _ _ _ _
  · refine two_ne_of_head ht (dirac_inr_inr.mp hxy) (fun hh => hne ?_)
    rcases head_unique hhead hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

/-- Colours on the second cycle when the cross edge at `w` is deleted: `w` gets `2`, the rest
`3, 4`. -/
def top (m w : ℕ) (i : Fin m) : Fin 5 :=
  if i.val = w then 2 else ⟨3 + (two m w i).val, by have := two_lt m w i; omega⟩

theorem top_ne {k w : ℕ} (hw : w < 2 * k + 3) {i j : Fin (2 * k + 3)}
    (hij : (cycleGraph (2 * k + 3)).Adj i j) : top _ w i ≠ top _ w j := by
  have hne : i.val ≠ j.val := fun h => (cycleGraph _).ne_of_adj hij (Fin.ext h)
  unfold top
  split_ifs with hi hj hj
  · omega
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Nat.add_left_cancel_iff] at h'
    exact two_ne_of_ne hw hij hi hj (Fin.ext h')

theorem three_ne_top {m u w : ℕ} {i j : Fin m} (h : ¬ (i.val = u ∧ j.val = w)) :
    three m u i ≠ top m w j := by
  intro heq
  have h3 := three_le m u i
  have hv := congrArg Fin.val heq
  unfold top at hv
  split_ifs at hv with hj
  · exact h ⟨three_eq_two hv, hj⟩
  · simp only at hv; omega

theorem dirac_delete_inl_inr (k : ℕ) (u w : Fin (2 * k + 3)) :
    ((dirac (2 * k + 3)).deleteEdges {s(.inl u, .inr w)}).Colorable 5 := by
  refine colorable_deleteEdges_of _ _ (Sum.elim (three _ u.val) (top _ w.val)) ?_
  rintro (i | i) (j | j) hxy hne
  · exact three_ne u.isLt (dirac_inl_inl.mp hxy)
  · refine three_ne_top (fun ⟨h1, h2⟩ => hne ?_)
    rw [Fin.ext h1, Fin.ext h2]
  · refine (three_ne_top (fun ⟨h1, h2⟩ => hne ?_)).symm
    rw [Fin.ext h1, Fin.ext h2, Sym2.eq_swap]
  · exact top_ne w.isLt (dirac_inr_inr.mp hxy)

theorem dirac_delete (k : ℕ) (e : Sym2 (Fin (2 * k + 3) ⊕ Fin (2 * k + 3)))
    (he : e ∈ (dirac (2 * k + 3)).edgeSet) :
    ((dirac (2 * k + 3)).deleteEdges {e}).Colorable 5 := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet] at he
    rcases x with a | a <;> rcases y with b | b
    · exact dirac_delete_inl_inl k (dirac_inl_inl.mp he)
    · exact dirac_delete_inl_inr k a b
    · rw [Sym2.eq_swap]; exact dirac_delete_inl_inr k b a
    · exact dirac_delete_inr_inr k (dirac_inr_inr.mp he)


/-- A graph that is not `k`-colourable, but becomes `k`-colourable after deleting any vertex or
any edge, is `(k + 1)`-critical in the sense of Erdős #917. -/
theorem isKCritical_of {V : Type*} [Nonempty V] (G : SimpleGraph V) (k : ℕ)
    (hnot : ¬ G.Colorable k) (hv : ∀ v, (G.induce {v}ᶜ).Colorable k)
    (he : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Colorable k) :
    Erdos917.IsKCritical G (k + 1) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hχ : G.chromaticNumber = (k + 1 : ℕ) := by
    rw [Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable]
    exact ⟨ErdosSwarm.Erdos944.colorable_succ_of_induce_compl G v₀ (hv v₀), hnot⟩
  have hlt : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self k
  refine ⟨⟨hχ, fun v => ?_⟩, fun e hmem => ?_⟩
  · show ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber
      < (⊤ : G.Subgraph).coe.chromaticNumber
    rw [chromaticNumber_congr Subgraph.topIso, hχ]
    exact lt_of_le_of_lt
      ((hv v).of_hom (ErdosSwarm.Erdos944.deleteVertsHom G v)).chromaticNumber_le hlt
  · show (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber
    rw [hχ]
    exact lt_of_le_of_lt (he e hmem).chromaticNumber_le hlt

private theorem isCriticalVertex_iff_induce_compl' {V : Type*} (G : SimpleGraph V) (v : V) :
    (⊤ : G.Subgraph).IsCriticalVertex v ↔
      (G.induce {v}ᶜ).chromaticNumber < G.chromaticNumber := by
  simp only [Subgraph.IsCriticalVertex, Subgraph.IsCriticalVerts,
    chromaticNumber_congr Subgraph.topIso, Subgraph.deleteVerts, ← induce_eq_coe_induce_top,
    Subgraph.verts_top]
  rw [Set.compl_eq_univ_sdiff]
  rfl

/-- `IsKCritical` is invariant under graph isomorphism. -/
theorem isKCritical_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (φ : G ≃g H) (h : Erdos917.IsKCritical G k) : Erdos917.IsKCritical H k := by
  obtain ⟨⟨hchrom, hvertex⟩, hedges⟩ := h
  have hχ := chromaticNumber_congr φ
  refine ⟨⟨hχ.symm.trans hchrom, fun w => ?_⟩, fun e he => ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    have away : Set.BijOn φ ({v}ᶜ : Set V) ({φ v}ᶜ : Set W) :=
      (Set.bijOn_singleton.mpr rfl).compl φ.bijective
    rw [isCriticalVertex_iff_induce_compl', ← chromaticNumber_congr (φ.induce away), ← hχ]
    exact (isCriticalVertex_iff_induce_compl' G v).mp (hvertex v)
  · have he' : Sym2.map φ.symm e ∈ G.edgeSet := by
      induction e using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk, mem_edgeSet]
        exact φ.symm.map_adj_iff.mpr he
    let f : H.deleteEdges {e} →g G.deleteEdges {Sym2.map φ.symm e} :=
      { toFun := φ.symm
        map_rel' := by
          intro x y hxy
          obtain ⟨hadj, hkeep⟩ := deleteEdges_adj.mp hxy
          refine deleteEdges_adj.mpr ⟨φ.symm.map_adj_iff.mpr hadj, fun hmem => hkeep ?_⟩
          rw [Set.mem_singleton_iff] at hmem ⊢
          rw [← Sym2.map_mk] at hmem
          exact Sym2.map.injective φ.symm.injective hmem }
    show (H.deleteEdges {e}).chromaticNumber < H.chromaticNumber
    calc (H.deleteEdges {e}).chromaticNumber ≤ (G.deleteEdges {Sym2.map φ.symm e}).chromaticNumber :=
          chromaticNumber_mono_of_hom f
      _ < G.chromaticNumber := hedges _ he'
      _ = H.chromaticNumber := hχ

theorem dirac_card_edges (k : ℕ) :
    (dirac (2 * k + 3)).edgeSet.ncard = (2 * k + 3) * (2 * k + 5) := by
  classical
  have hcyc : ∀ i : Fin (2 * k + 3),
      (∑ j, if (cycleGraph (2 * k + 3)).Adj i j then 1 else 0) = 2 := by
    intro i
    have := cycleGraph_degree_three_le (n := 2 * k) (v := i)
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter] at this
    convert this
  have hdeg : ∀ x, (dirac (2 * k + 3)).degree x = 2 * k + 5 := by
    intro x
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
      Fintype.sum_sum_type]
    rcases x with i | i
    · simp only [dirac_inl_inl, dirac_inl_inr, if_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, hcyc]
      omega
    · simp only [dirac_inr_inr, dirac_inr_inl, if_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, hcyc]
  have hsum := sum_degrees_eq_twice_card_edges (dirac (2 * k + 3))
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  rw [← hsum]
  ring

/-- Dirac's graph on two copies of an odd cycle `C_{2k+3}` is `6`-critical. -/
theorem dirac_isKCritical (k : ℕ) : Erdos917.IsKCritical (dirac (2 * k + 3)) 6 :=
  isKCritical_of _ 5 (dirac_not_five k)
    (fun v => by rcases v with v | v; exacts [dirac_induce_inl k v, dirac_induce_inr k v])
    (dirac_delete k)

/-- Dirac's bound `f₆(4n+2) ≥ 4n² + 8n + 3`: two disjoint copies of `C_{2n+1}` joined by all
edges between them form a `6`-critical graph. -/
theorem f_six_ge (n : ℕ) (hn : 1 ≤ n) : 4 * n ^ 2 + 8 * n + 3 ≤ Erdos917.f 6 (4 * n + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hcrit := dirac_isKCritical k
  let e : (Fin (2 * k + 3) ⊕ Fin (2 * k + 3)) ≃ Fin (4 * (k + 1) + 2) :=
    finSumFinEquiv.trans (finCongr (by ring))
  let φ : dirac (2 * k + 3) ≃g (dirac (2 * k + 3)).map e.toEmbedding := Iso.map e _
  have h1 := Erdos917.edgeSet_ncard_le_f (isKCritical_of_iso φ hcrit)
  have h2 : ((dirac (2 * k + 3)).map e.toEmbedding).edgeSet.ncard =
      (dirac (2 * k + 3)).edgeSet.ncard := by
    classical
    rw [← coe_edgeFinset, ← coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact φ.card_edgeFinset_eq.symm
  rw [h2, dirac_card_edges] at h1
  calc 4 * (k + 1) ^ 2 + 8 * (k + 1) + 3 = (2 * k + 3) * (2 * k + 5) := by ring
    _ ≤ _ := h1

end ErdosSwarm.Erdos917Dirac
