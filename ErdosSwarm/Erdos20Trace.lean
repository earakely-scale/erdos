import ErdosSwarm.Erdos20Intersecting
import ErdosSwarm.Erdos20LowerF

/-!
# Traces on a fixed petal

In a family without a three-petal sunflower, members with the same proper
trace on a fixed member still intersect after that trace is deleted.
In rank four, two members with the same two-point trace constrain
each of the complementary single hits in an intersecting family.
-/

namespace ErdosSwarm.Erdos20.FreeThree

open Finset
open _root_.Erdos20 (f)

variable {α : Type} [DecidableEq α] {T S : Finset (Finset α)}
  {A B C K : Finset α} {n : ℕ}

/-- Members with prescribed trace K on A. -/
def traceClass (T : Finset (Finset α)) (A K : Finset α) :=
  T.filter fun B => A ∩ B = K

/-- Remove the same core from every member of a subfamily. -/
private theorem drop_core (h : FreeThree T n) (hs : S ⊆ T) (hk : ∀ B ∈ S, K ⊆ B) :
    (S.image (· \ K)).card = S.card ∧ FreeThree (S.image (· \ K)) (n - K.card) := by
  have back {B : Finset α} (hb : B ∈ S) : B \ K ∪ K = B :=
    sdiff_union_of_subset (hk B hb)
  have lift {B C : Finset α} (hb : B ∈ S) (hc : C ∈ S) :
      (B \ K) ∩ (C \ K) ∪ K = B ∩ C := by
    rw [inter_union_distrib_right, back hb, back hc]
  refine ⟨card_image_of_injOn ?_, ⟨?_, ?_⟩⟩
  · intro B hb C hc eq
    change B \ K = C \ K at eq
    exact (back hb).symm.trans ((congrArg (· ∪ K) eq).trans (back hc))
  · intro P hp
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hp
    rw [card_sdiff_of_subset (hk _ hb), h.size _ (hs hb)]
  · intro P hp Q hq R hr pq pr qr u v
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hp
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hq
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hr
    refine h.avoid B (hs hb) C (hs hc) D (hs hd) (by rintro rfl; exact pq rfl)
      (by rintro rfl; exact pr rfl) (by rintro rfl; exact qr rfl) ?_ ?_
    · rw [← lift hb hc, ← lift hb hd, u]
    · rw [← lift hb hc, ← lift hc hd, v]

theorem core_bound (h : FreeThree T n) (hs : S ⊆ T) (hk : ∀ B ∈ S, K ⊆ B)
    (hlt : K.card < n) : S.card ≤ f (n - K.card) 3 - 1 := by
  obtain ⟨e, g⟩ := h.drop_core hs hk
  exact e ▸ g.card_le (by omega)

theorem trace_meet (h : FreeThree T n) (ha : A ∈ T) (hlt : K.card < n)
    (hb : B ∈ traceClass T A K) (hc : C ∈ traceClass T A K) :
    ¬ Disjoint (B \ K) (C \ K) := by
  obtain ⟨bt, eb⟩ := mem_filter.mp hb
  obtain ⟨ct, ec⟩ := mem_filter.mp hc
  have ne {D : Finset α} (e : A ∩ D = K) : A ≠ D := by
    rintro rfl
    rw [inter_self] at e
    exact hlt.ne (e ▸ h.size _ ha)
  intro hd
  have eq : B ∩ C = K := by
    ext x
    have d : x ∈ B \ K → x ∈ C \ K → False := fun p q => disjoint_left.mp hd p q
    simp only [mem_sdiff] at d
    have b := show x ∈ A ∩ B ↔ x ∈ K by rw [eb]
    have c := show x ∈ A ∩ C ↔ x ∈ K by rw [ec]
    simp only [mem_inter] at b c ⊢
    tauto
  refine h.avoid A ha B bt C ct (ne eb) (ne ec) ?_ (eb.trans ec.symm) (eb.trans eq.symm)
  rintro rfl
  rw [inter_self] at eq
  exact hlt.ne (eq ▸ h.size _ bt)

theorem twice_trace_le (h : FreeThree T n) (ha : A ∈ T) (hlt : K.card < n) :
    2 * (traceClass T A K).card ≤ f (n - K.card) 3 - 1 := by
  have sub (B) (hb : B ∈ traceClass T A K) : K ⊆ B :=
    (mem_filter.mp hb).2 ▸ inter_subset_right (s₁ := A)
  obtain ⟨e, g⟩ := h.drop_core (S := traceClass T A K) (filter_subset _ _) sub
  rw [← e]
  apply g.twice_card_le (by omega)
  intro P hp Q hq
  obtain ⟨B, hb, rfl⟩ := mem_image.mp hp
  obtain ⟨C, hc, rfl⟩ := mem_image.mp hq
  exact h.trace_meet ha hlt hb hc

/-- A pair is contained in at most six members of a free four-uniform family. -/
theorem pair_bound (h : FreeThree T 4) (hs : S ⊆ T) {x y : α} (xy : x ≠ y)
    (hp : ∀ B ∈ S, x ∈ B ∧ y ∈ B) : S.card ≤ 6 := by
  have size : ({x,y} : Finset α).card = 2 := by simp [xy]
  have c := h.core_bound (K := {x,y}) hs (fun B hb =>
    insert_subset (hp B hb).1 (singleton_subset_iff.mpr (hp B hb).2)) (by omega)
  rw [size, show 4 - 2 = (2 : ℕ) by rfl, f_two_three] at c
  exact c

private theorem outside_pair (h : FreeThree T 4) (hb : B ∈ traceClass T A K)
    (hk : K.card = 2) {y : α} (hy : y ∈ B \ K) :
    ∃ u, y ≠ u ∧ B \ K = {y,u} := by
  have sub : K ⊆ B := (mem_filter.mp hb).2 ▸ inter_subset_right (s₁ := A)
  have size : (B \ K).card = 2 := by
    rw [card_sdiff_of_subset sub, hk, h.size _ (mem_filter.mp hb).1]
  obtain ⟨u, e⟩ := card_eq_one.mp (show ((B \ K).erase y).card = 1 by
    rw [card_erase_of_mem hy, size])
  have d := notMem_erase y (B \ K)
  rw [e, mem_singleton] at d
  exact ⟨u,d,by rw [← e, insert_erase hy]⟩

/-- If a double trace avoiding x occurs twice, a single hit at x
must contain the outside point shared by the two witnesses or both
of their other outside points. -/
theorem single_le_eight (h : FreeThree T 4)
    (hi : ∀ P ∈ T, ∀ Q ∈ T, ¬ Disjoint P Q)
    (ha : A ∈ T) {x : α} (hx : x ∈ A) (hk : K.card = 2) (hn : x ∉ K)
    (hbig : 2 ≤ (traceClass T A K).card) : (traceClass T A {x}).card ≤ 8 := by
  obtain ⟨P, hp, Q, hq, pq⟩ := one_lt_card.mp hbig
  obtain ⟨y, yp, yq⟩ := not_disjoint_iff.mp (h.trace_meet ha (by omega) hp hq)
  obtain ⟨u, yu, ep⟩ := h.outside_pair hp hk yp
  obtain ⟨v, yv, eq⟩ := h.outside_pair hq hk yq
  have out {R : Finset α} (hr : R ∈ traceClass T A K) {z : α} (hz : z ∈ R \ K) :
      z ∉ A := fun hm => (mem_sdiff.mp hz).2
        ((mem_filter.mp hr).2 ▸ mem_inter.mpr ⟨hm, (mem_sdiff.mp hz).1⟩)
  have xy : x ≠ y := fun e => out hp yp (e ▸ hx)
  have xu : x ≠ u := fun e => out hp (z := u) (by rw [ep]; simp) (e ▸ hx)
  have xv : x ≠ v := fun e => out hq (z := v) (by rw [eq]; simp) (e ▸ hx)
  have uv : u ≠ v := by
    rintro rfl
    have sp : K ⊆ P := (mem_filter.mp hp).2 ▸ inter_subset_right (s₁ := A)
    have sq : K ⊆ Q := (mem_filter.mp hq).2 ▸ inter_subset_right (s₁ := A)
    apply pq
    rw [← sdiff_union_of_subset sp, ← sdiff_union_of_subset sq, ep, eq]
  let F := traceClass T A {x}
  have mem {D : Finset α} (hd : D ∈ F) : D ∈ T ∧ x ∈ D :=
    ⟨(mem_filter.mp hd).1, (mem_inter.mp (show x ∈ A ∩ D by
      rw [(mem_filter.mp hd).2]; simp)).2⟩
  have force {D R : Finset α} (hd : D ∈ F) (ny : y ∉ D)
      (hr : R ∈ traceClass T A K) {w : α} (e : R \ K = {y,w}) : w ∈ D := by
    obtain ⟨z, zd, zr⟩ := not_disjoint_iff.mp (hi _ (mem hd).1 _ (mem_filter.mp hr).1)
    have zn : z ∉ K := by
      intro zk
      have za : z ∈ A := (mem_inter.mp (show z ∈ A ∩ R by rw [(mem_filter.mp hr).2]; exact zk)).1
      have zx : z = x := mem_singleton.mp ((mem_filter.mp hd).2 ▸ mem_inter.mpr ⟨za,zd⟩)
      exact hn (zx ▸ zk)
    have zo := mem_sdiff.mpr ⟨zr,zn⟩
    rw [e, mem_insert, mem_singleton] at zo
    rcases zo with rfl | rfl
    · contradiction
    · exact zd
  have s : F ⊆ T := filter_subset _ _
  have c₁ := h.pair_bound ((filter_subset (fun D => y ∈ D) F).trans s) xy
    (fun _ hd => ⟨(mem (mem_filter.mp hd).1).2, (mem_filter.mp hd).2⟩)
  have size : ({x,u,v} : Finset α).card = 3 := by simp [xu,xv,uv]
  have c₂ := h.core_bound (K := {x,u,v}) ((filter_subset (fun D => y ∉ D) F).trans s)
    (fun D hd => by
      obtain ⟨d,ny⟩ := mem_filter.mp hd
      exact insert_subset (mem d).2 (insert_subset (force d ny hp ep)
        (singleton_subset_iff.mpr (force d ny hq eq)))) (by omega)
  rw [size, show 4 - 3 = (1 : ℕ) by rfl, f_one (by decide : 2 ≤ 3)] at c₂
  have total := card_filter_add_card_filter_not (s := F) (fun D => y ∈ D)
  change F.card ≤ 8
  omega

end ErdosSwarm.Erdos20.FreeThree
