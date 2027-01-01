import ErdosSwarm.Erdos20Trace

/-!
# Intersecting families of four-sets

Choose a member A with the most neighbors sharing three points.
Their omitted points in A are distinct, and single hits at those
points are scarce. A double trace can occur at most three times,
and repetitions force a saving on each complementary single hit.
-/

namespace ErdosSwarm.Erdos20.FreeThree

open Finset
open _root_.Erdos20 (f)

variable {α : Type} [DecidableEq α] {T : Finset (Finset α)} {A K : Finset α}

/-- Members sharing exactly j points with A. -/
def layer (T : Finset (Finset α)) (A : Finset α) (j : ℕ) :=
  T.filter fun B => (A ∩ B).card = j

private theorem layer_sum (T : Finset (Finset α)) (A : Finset α) (j : ℕ) :
    ∑ K ∈ A.powersetCard j, (traceClass T A K).card = (layer T A j).card := by
  unfold traceClass layer
  rw [sum_card_fiberwise_eq_card_filter T _ (fun B => A ∩ B)]
  simp only [mem_powersetCard, inter_subset_left, true_and]

private theorem count_layers (h : FreeThree T 4)
    (hi : ∀ P ∈ T, ∀ Q ∈ T, ¬ Disjoint P Q) (ha : A ∈ T) :
    T.card ≤ 1 + (layer T A 1).card + (layer T A 2).card + (layer T A 3).card := by
  have sub : T ⊆ {A} ∪ layer T A 1 ∪ layer T A 2 ∪ layer T A 3 := by
    intro B hb
    have l := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hi _ ha _ hb))
    have u := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
    rw [h.size _ ha] at u
    by_cases e : (A ∩ B).card = 4
    · have same : A = B :=
        (eq_of_subset_of_card_le inter_subset_left (by rw [h.size _ ha, e])).symm.trans
          (eq_of_subset_of_card_le inter_subset_right (by rw [h.size _ hb, e]))
      simp [same]
    simp only [layer, mem_union, mem_singleton, mem_filter, hb, true_and]
    omega
  have c := card_le_card sub
  have c₁ := card_union_le {A} (layer T A 1)
  have c₂ := card_union_le ({A} ∪ layer T A 1) (layer T A 2)
  have c₃ := card_union_le ({A} ∪ layer T A 1 ∪ layer T A 2) (layer T A 3)
  rw [card_singleton] at c₁
  omega

private theorem one_sum (T : Finset (Finset α)) (A : Finset α) :
    ∑ x ∈ A, (traceClass T A {x}).card = (layer T A 1).card := by
  rw [← layer_sum]
  apply sum_bij (fun x _ => {x})
  · exact fun x hx => mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hx, card_singleton _⟩
  · simp
  · intro K hk
    obtain ⟨sub,e⟩ := mem_powersetCard.mp hk
    obtain ⟨x,rfl⟩ := card_eq_one.mp e
    exact ⟨x,singleton_subset_iff.mp sub,rfl⟩
  · intros; rfl

private theorem three_sum (T : Finset (Finset α)) (A : Finset α) (hc : A.card = 4) :
    ∑ x ∈ A, (traceClass T A (A.erase x)).card = (layer T A 3).card := by
  rw [← layer_sum]
  apply sum_bij (fun x _ => A.erase x)
  · exact fun x hx => mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hx, hc]⟩
  · intro x hx y _ e
    by_contra xy
    exact notMem_erase _ _ (e.symm ▸ (mem_erase.mpr ⟨xy,hx⟩ : x ∈ A.erase y))
  · intro K hk
    obtain ⟨sub,c⟩ := mem_powersetCard.mp hk
    obtain ⟨x,e⟩ := card_eq_one.mp (show (A \ K).card = 1 by rw [card_sdiff_of_subset sub,hc,c])
    have hx := mem_sdiff.mp (show x ∈ A \ K by rw [e]; simp)
    refine ⟨x,hx.1,?_⟩
    ext z
    have d : z ∈ A \ K ↔ z ∈ ({x} : Finset α) := by rw [e]
    simp only [mem_sdiff,mem_singleton,mem_erase] at d ⊢
    have := @sub z
    grind
  · intros; rfl

/-- A member differing by one point forces a common pair in the
single-hit class at the deleted point. -/
private theorem single_saving (h : FreeThree T 4)
    (hi : ∀ P ∈ T, ∀ Q ∈ T, ¬ Disjoint P Q) (ha : A ∈ T) {x : α} (hx : x ∈ A)
    (hb : (traceClass T A (A.erase x)).Nonempty) :
    (traceClass T A {x}).card ≤ 6 := by
  obtain ⟨B,hb⟩ := hb
  obtain ⟨bt,be⟩ := mem_filter.mp hb
  have c := card_sdiff_add_card_inter B A
  rw [inter_comm, be, card_erase_of_mem hx, h.size _ ha, h.size _ bt] at c
  obtain ⟨y,ey⟩ := card_eq_one.mp (show (B \ A).card = 1 by omega)
  have hy := mem_sdiff.mp (show y ∈ B \ A by rw [ey]; simp)
  apply h.pair_bound (filter_subset _ _) (show x ≠ y from fun e => hy.2 (e ▸ hx))
  intro D hd
  obtain ⟨dt,de⟩ := mem_filter.mp hd
  obtain ⟨z,zb,zd⟩ := not_disjoint_iff.mp (hi _ bt _ dt)
  have za : z ∉ A := by
    intro hz
    have u := mem_erase.mp (show z ∈ A.erase x from be ▸ mem_inter.mpr ⟨hz,zb⟩)
    exact u.1 (mem_singleton.mp (de ▸ mem_inter.mpr ⟨hz,zd⟩))
  have zy : z = y := mem_singleton.mp (ey ▸ mem_sdiff.mpr ⟨zb,za⟩)
  exact ⟨(mem_inter.mp (show x ∈ A ∩ D by rw [de]; simp)).2,zy ▸ zd⟩

private theorem singles (h : FreeThree T 4)
    (hi : ∀ P ∈ T, ∀ Q ∈ T, ¬ Disjoint P Q) (ha : A ∈ T)
    {s : ℕ} (hs : 6 ≤ s) (hc : ∀ x ∈ A, (traceClass T A {x}).card ≤ s) :
    (layer T A 1).card + (s-6) * (layer T A 3).card ≤ 4*s := by
  rw [← one_sum, ← three_sum T A (h.size _ ha), mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _x ∈ A, s := by
      apply sum_le_sum
      intro x hx
      rcases (traceClass T A (A.erase x)).eq_empty_or_nonempty with e | ne
      · simpa [e] using hc x hx
      have small := h.single_saving hi ha hx ne
      have sz : (A.erase x).card = 3 := by rw [card_erase_of_mem hx, h.size _ ha]
      have b := h.twice_trace_le ha (show (A.erase x).card < 4 by omega)
      rw [sz, show 4 - 3 = (1 : ℕ) by rfl, f_one (by decide : 2 ≤ 3)] at b
      have le := Nat.mul_le_mul_left (s-6) (show (traceClass T A (A.erase x)).card ≤ 1 by omega)
      omega
    _ = _ := by rw [sum_const,smul_eq_mul,h.size _ ha]

/-- A double trace gives a clique for the relation of sharing three points. -/
private theorem double_bound (h : FreeThree T 4) (ha : A ∈ T) (hk : K.card = 2)
    (hm : ∀ B ∈ T, (layer T B 3).card ≤ (layer T A 3).card) :
    (traceClass T A K).card ≤ min 3 ((layer T A 3).card + 1) := by
  apply le_min
  · have b := h.twice_trace_le ha (show K.card < 4 by omega)
    rw [hk, show 4 - 2 = (2 : ℕ) by rfl, f_two_three] at b
    omega
  rcases (traceClass T A K).eq_empty_or_nonempty with e | ⟨B,hb⟩
  · simp [e]
  have bt := (mem_filter.mp hb).1
  have sub : (traceClass T A K).erase B ⊆ layer T B 3 := by
    intro C hc
    obtain ⟨ne,ct⟩ := mem_erase.mp hc
    obtain ⟨x,xb,xc⟩ := not_disjoint_iff.mp (h.trace_meet ha (by omega) hb ct)
    have sb : K ⊆ B := (mem_filter.mp hb).2 ▸ inter_subset_right (s₁ := A)
    have sc : K ⊆ C := (mem_filter.mp ct).2 ▸ inter_subset_right (s₁ := A)
    have lo := card_le_card (show insert x K ⊆ B ∩ C from
      insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp xb).1, (mem_sdiff.mp xc).1⟩) (subset_inter sb sc))
    rw [card_insert_of_notMem (mem_sdiff.mp xb).2, hk] at lo
    refine mem_filter.mpr ⟨(mem_filter.mp ct).1, ?_⟩
    by_contra bad
    have e : 4 ≤ (B ∩ C).card := by omega
    exact ne ((eq_of_subset_of_card_le inter_subset_right
        ((h.size C (mem_filter.mp ct).1).le.trans e)).symm.trans
      (eq_of_subset_of_card_le inter_subset_left ((h.size B bt).le.trans e)))
  have u := (card_le_card sub).trans (hm B bt)
  rw [card_erase_of_mem hb] at u
  omega

private theorem few_doubles (h : FreeThree T 4)
    (hi : ∀ P ∈ T, ∀ Q ∈ T, ¬ Disjoint P Q) (ha : A ∈ T) {m : ℕ}
    (bound : ∀ K ∈ A.powersetCard 2, (traceClass T A K).card ≤ m)
    {x : α} (hx : x ∈ A) (hl : 8 < (traceClass T A {x}).card) :
    (layer T A 2).card ≤ 3*m+3 := by
  let D := A.powersetCard 2
  let E := (A.erase x).powersetCard 2
  have sub : E ⊆ D := fun K hk => mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp hk).1.trans (erase_subset _ _),(mem_powersetCard.mp hk).2⟩
  have dc : D.card = 6 := by unfold D; rw [card_powersetCard, h.size A ha]; decide
  have ec : E.card = 3 := by
    unfold E
    rw [card_powersetCard, card_erase_of_mem hx, h.size A ha]
    decide
  have diff : (D \ E).card = 3 := by rw [card_sdiff_of_subset sub, dc, ec]
  rw [← layer_sum, ← sum_sdiff sub]
  apply Nat.add_le_add
  · exact (sum_le_sum (s := D \ E) (fun K hk => bound K (mem_sdiff.mp hk).1)).trans_eq
      (by rw [sum_const, smul_eq_mul, diff])
  · have small : ∀ K ∈ E, (traceClass T A K).card ≤ 1 := by
      intro K hk
      obtain ⟨s,c⟩ := mem_powersetCard.mp hk
      by_contra! bad
      exact hl.not_ge (h.single_le_eight hi ha hx c (fun e => notMem_erase x A (s e)) bad)
    exact (sum_le_sum small).trans_eq (by rw [sum_const, smul_eq_mul, ec, mul_one])

/-- The two bounds at maximum three-point degree t. -/
theorem four_arithmetic (t : ℕ) :
    let m := min 3 (t+1)
    1+t+32+6*m ≤ 49+2*t ∧ 1+t+40+3*m+3 ≤ 47+4*t := by
  dsimp
  omega

theorem intersecting_four_le (h : FreeThree T 4)
    (hi : ∀ P ∈ T, ∀ Q ∈ T, ¬ Disjoint P Q) (h₃ : f 3 3 ≤ 21) : T.card ≤ 49 := by
  rcases T.eq_empty_or_nonempty with e | ne
  · simp [e]
  obtain ⟨A,ha,hm⟩ := exists_max_image T (fun B => (layer T B 3).card) ne
  let t := (layer T A 3).card
  let m := min 3 (t+1)
  have total := h.count_layers hi ha
  have db : ∀ K ∈ A.powersetCard 2, (traceClass T A K).card ≤ m :=
    fun _ hk => h.double_bound ha (mem_powersetCard.mp hk).2 hm
  obtain ⟨c,d⟩ := four_arithmetic t
  by_cases hs : ∀ x ∈ A, (traceClass T A {x}).card ≤ 8
  · have s := h.singles hi ha (by decide) hs
    have b := sum_le_sum db
    rw [layer_sum, sum_const, smul_eq_mul, card_powersetCard, h.size _ ha,
      show Nat.choose 4 2 = 6 by decide] at b
    omega
  push Not at hs
  obtain ⟨x,hx,hl⟩ := hs
  have b := h.few_doubles hi ha db hx hl
  have s := h.singles (s := 10) hi ha (by decide) (fun y _ => by
    have := h.twice_trace_le ha (show ({y} : Finset α).card < 4 by simp)
    rw [card_singleton, show 4 - 1 = (3 : ℕ) by rfl] at this
    omega)
  omega

end ErdosSwarm.Erdos20.FreeThree
