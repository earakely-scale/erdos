import ErdosSwarm.Erdos20TripleExact

/-!
# Equality in the twenty-triple bound

A degree-six point x has two disjoint link triangles. A vertex of
either triangle cannot also have degree six, since that would complete
its support to a triple missing too many members. This saves one
incidence on a triple avoiding the other triangle and x.
-/

namespace ErdosSwarm.Erdos20.Triples

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
  {B U V : Finset α} {x y : α}

/-- Two incident edges in the link of a degree-six point close to a triangle. -/
private theorem close_pair (h : Free T) (hd : (through T y).card = 6)
    {b c : α} (yx : y ≠ x) (yb : y ≠ b) (yc : y ≠ c) (bc : b ≠ c)
    (p : ({y,x,b} : Finset α) ∈ T) (q : ({y,x,c} : Finset α) ∈ T) :
    ({y,b,c} : Finset α) ∈ T := by
  obtain ⟨P,Q,_,_,dis,e⟩ := h.link_six hd
  have edge {a : α} (ya : y ≠ a) (ha : ({y,x,a} : Finset α) ∈ T) :
      {x,a} ⊆ P ∨ {x,a} ⊆ Q := by
    have mem : {x,a} ∈ (through T y).image (·.erase y) :=
      mem_image.mpr ⟨_,mem_filter.mpr ⟨ha,by simp⟩,erase_insert (by simp [ya,yx])⟩
    rw [e,mem_union] at mem
    exact mem.imp (fun m => (mem_powersetCard.mp m).1) (fun m => (mem_powersetCard.mp m).1)
  have u := edge yb p
  have v := edge yc q
  simp only [insert_subset_iff,singleton_subset_iff] at u v
  have w : ({b,c} : Finset α) ⊆ P ∨ ({b,c} : Finset α) ⊆ Q := by
    have : x ∈ P → x ∈ Q → False := fun p q => disjoint_left.mp dis p q
    simp only [insert_subset_iff,singleton_subset_iff]
    tauto
  have z : ({b,c} : Finset α) ∈ (through T y).image (·.erase y) := by
    rw [e,mem_union,mem_powersetCard,mem_powersetCard]
    simpa [bc] using w
  obtain ⟨D,hd',ed⟩ := mem_image.mp z
  rw [← ed,insert_erase (mem_filter.mp hd').2]
  exact (mem_filter.mp hd').1

private theorem Triangle.close (v : Triangle T x V) (h : Free T)
    (hy : y ∈ V) (hd : (through T y).card = 6) : V ∈ T := by
  obtain ⟨a,b,c,rfl,xa,xb,xc,ab,ac,bc,p,q,r⟩ := v
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact close_pair h hd xa.symm ab ac bc (by rwa [insert_comm]) (by rwa [insert_comm])
  · rw [insert_comm]
    exact close_pair h hd xb.symm ab.symm bc ac
      (by rwa [insert_comm, pair_comm]) (by rwa [insert_comm])
  · rw [pair_comm b y,insert_comm]
    exact close_pair h hd xc.symm ac.symm bc.symm ab
      (by rwa [insert_comm, pair_comm]) (by rwa [insert_comm, pair_comm])

private theorem touch_twelve (h : Free T) (hb : B ∈ T) (hy : y ∈ B)
    (d : (through T y).card ≤ 5) : (touch T B).card ≤ 12 := by
  obtain ⟨b,c,bc,e⟩ := card_eq_two.mp (show (B.erase y).card = 2 by
    rw [card_erase_of_mem hy,h.size _ hb])
  have ne := notMem_erase y B
  rw [e,mem_insert,mem_singleton,not_or] at ne
  have eb : B = {y,b,c} := by rw [← e,insert_erase hy]
  subst B
  have i := triple_incidence T hb ne.1 ne.2 bc
  have db := h.through_le b
  have dc := h.through_le c
  have sy := h.single_le hb y
  have sb := h.single_le hb b
  have sc := h.single_le hb c
  omega

theorem Free.degree_five_twenty (h : Free T) (ht : 20 ≤ T.card) (x : α) :
    (through T x).card ≤ 5 := by
  by_contra! bad
  have deg := h.through_le x
  obtain ⟨U,V,u,v,uv⟩ := h.two_triangles (show (through T x).card = 6 by omega)
  have cap {D : Finset α} (hd : D ∈ T) (hx : x ∉ D) (hu : Disjoint U D) :
      (miss T D).card ≤ 7 ∧ ¬ Disjoint V D := by
    have m := miss_add_touch T D
    have l := h.touch_le hd
    have f := h.mono (show miss T D ⊆ T from filter_subset _ _)
    have i := h.intersecting hd
    have g := u.restrict hx hu
    by_cases hv : Disjoint V D
    · have := two_triangles_small f i g (v.restrict hx hv) uv
      omega
    · have := v.loss hv
      have := g.card_le f i
      exact ⟨by omega,hv⟩
  obtain ⟨B,hb,hx,hu⟩ := u.uncovered_twenty h ht
  obtain ⟨small,hit⟩ := cap hb hx hu
  obtain ⟨y,yv,yb⟩ := not_disjoint_iff.mp hit
  have dy : (through T y).card = 6 := by
    have := h.through_le y
    by_contra ne
    have := touch_twelve h hb yb (by omega)
    have := miss_add_touch T B
    omega
  have vt := v.close h yv dy
  obtain ⟨a,b,c,rfl,xa,xb,xc,ab,ac,bc,p,q,r⟩ := v
  have s := (u.restrict (B := {a,b,c}) (by simp [xa,xb,xc]) uv).card_le
    (h.mono (filter_subset _ _)) (h.intersecting vt)
  have loss : (through (miss T {a,b,c}) x).card + 3 ≤ (through T x).card := by
    let F := through (miss T {a,b,c}) x
    have sub : F ⊆ through T x := fun _ hm =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩
    let L : Finset (Finset α) := {{x,a,b},{x,a,c},{x,b,c}}
    have ls : L ⊆ through T x := by simp [L,insert_subset_iff,singleton_subset_iff,through,p,q,r]
    have ld : Disjoint L F := by
      simp [L,F,through,miss,disjoint_insert_left,disjoint_singleton_left,disjoint_insert_right]
    have lc : L.card = 3 := by
      have ne₁ : ({x,a,b} : Finset α) ≠ {x,a,c} := fun h =>
        (show b ∉ ({x,a,c} : Finset α) by simp [xb.symm,ab.symm,bc]) (h ▸ (by simp))
      have ne₂ : ({x,a,b} : Finset α) ≠ {x,b,c} := fun h =>
        (show a ∉ ({x,b,c} : Finset α) by simp [xa.symm,ab,ac]) (h ▸ (by simp))
      have ne₃ : ({x,a,c} : Finset α) ≠ {x,b,c} := fun h =>
        (show a ∉ ({x,b,c} : Finset α) by simp [xa.symm,ab,ac]) (h ▸ (by simp))
      simp [L,ne₁,ne₂,ne₃]
    have k := card_le_card (union_subset sub ls)
    rw [card_union_of_disjoint ld.symm,lc] at k
    exact k
  have := h.touch_le vt
  have := miss_add_touch T {a,b,c}
  omega

theorem Free.no_triangle_twenty (h : Free T) (ht : 20 ≤ T.card) (x : α) (U : Finset α) :
    ¬ Triangle T x U := by
  intro u
  obtain ⟨B,hb,hx,hu⟩ := u.uncovered_twenty h ht
  have m := miss_add_touch T B
  have l := h.touch_le_five hb (h.degree_five_twenty ht)
  have f := h.mono (show miss T B ⊆ T from filter_subset _ _)
  have c := (u.restrict hx hu).card_le f (h.intersecting hb)
  have d := card_le_card (show through (miss T B) x ⊆ through T x from
    fun _ hm => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩)
  have := h.degree_five_twenty ht x
  omega

theorem Free.single_two_twenty (h : Free T) (ht : 20 ≤ T.card) (hb : B ∈ T) (x : α) :
    (single T B x).card ≤ 2 := by
  by_contra! bad
  obtain ⟨U,u,-⟩ := h.single_triangle hb bad
  exact h.no_triangle_twenty ht x U u

theorem Free.touch_ten (h : Free T) (ht : 20 ≤ T.card) (hb : B ∈ T) :
    (touch T B).card = 10 := by
  have hn := h.no_triangle_twenty ht
  have t := h.touch_le_no_triangle hb hn
  have e := miss_add_touch T B
  obtain ⟨C,hc⟩ := card_pos.mp (show 0 < (miss T B).card by omega)
  have sub : miss T B ⊆ touch T C := fun D hd =>
    mem_filter.mpr ⟨(mem_filter.mp hd).1,h.intersecting hb D hd C hc⟩
  have := (card_le_card sub).trans (h.touch_le_no_triangle (mem_filter.mp hc).1 hn)
  omega

end ErdosSwarm.Erdos20.Triples
