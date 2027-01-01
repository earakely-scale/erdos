import ErdosSwarm.Erdos20LinkRecurrence

/-!
# Three-petal sunflowers in families of triples

For a fixed triple A and a point x of A, the members meeting A only in x
give pairwise intersecting pairs on deleting x. Each point occurs in at most
two such pairs. Thus there are at most three, with equality only for a triangle.
-/

namespace ErdosSwarm.Erdos20.Triples

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
  {A B C D U V : Finset α} {x y z : α}

/-- Uniformity and the exclusion of three distinct sets with equal intersections. -/
structure Free (T : Finset (Finset α)) : Prop where
  size : ∀ A ∈ T, A.card = 3
  avoid : ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, A ≠ B → A ≠ C → B ≠ C →
    A ∩ B = A ∩ C → A ∩ B ≠ B ∩ C

def through (T : Finset (Finset α)) (x : α) := T.filter (x ∈ ·)

def single (T : Finset (Finset α)) (A : Finset α) (x : α) :=
  T.filter fun B => B ∩ A = {x}

def extra (T : Finset (Finset α)) (A : Finset α) (x y : α) :=
  (T.erase A).filter fun B => x ∈ B ∧ y ∈ B

def touch (T : Finset (Finset α)) (A : Finset α) :=
  T.filter fun B => ¬ Disjoint B A

/-- A triangle on U in the link of x. -/
def Triangle (T : Finset (Finset α)) (x : α) (U : Finset α) : Prop :=
  ∃ a b c : α, U = {a, b, c} ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    {x, a, b} ∈ T ∧ {x, a, c} ∈ T ∧ {x, b, c} ∈ T

theorem Free.mono (h : Free T) {S : Finset (Finset α)} (hs : S ⊆ T) : Free S :=
  ⟨fun A ha => h.size A (hs ha), fun A ha B hb C hc =>
    h.avoid A (hs ha) B (hs hb) C (hs hc)⟩

private theorem triple_eq (h : Free T) (ha : A ∈ T)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    A = {x, y, z} :=
  (eq_of_subset_of_card_le (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
    (by simp [h.size A ha, hxy, hxz, hyz])).symm

private theorem common_pair (h : Free T) (ha : A ∈ T) (hb : B ∈ T) (hne : A ≠ B)
    (hxy : x ≠ y) (hxa : x ∈ A) (hya : y ∈ A) (hxb : x ∈ B) (hyb : y ∈ B) :
    A ∩ B = {x, y} := by
  ext z
  simp only [mem_inter, mem_insert, mem_singleton]
  refine ⟨fun ⟨hza, hzb⟩ => ?_, by grind⟩
  by_contra! hz
  exact hne ((triple_eq h ha hxa hya hza hxy (Ne.symm hz.1) (Ne.symm hz.2)).trans
    (triple_eq h hb hxb hyb hzb hxy (Ne.symm hz.1) (Ne.symm hz.2)).symm)

/-- At most one more member can contain any given pair of A. -/
theorem Free.extra_le (h : Free T) (ha : A ∈ T) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    (extra T A x y).card ≤ 1 := by
  apply card_le_one.mpr
  intro B hb C hc
  simp only [extra, mem_filter, mem_erase] at hb hc
  by_contra hbc
  have e := common_pair h ha hb.1.2 hb.1.1.symm hxy hx hy hb.2.1 hb.2.2
  apply h.avoid A ha B hb.1.2 C hc.1.2 hb.1.1.symm hc.1.1.symm hbc
  · exact e.trans (common_pair h ha hc.1.2 hc.1.1.symm hxy hx hy hc.2.1 hc.2.2).symm
  · exact e.trans (common_pair h hb.1.2 hc.1.2 hbc hxy hb.2.1 hb.2.2 hc.2.1 hc.2.2).symm

private theorem split_triple (h : Free T) (ha : A ∈ T) (hx : x ∈ A) :
    ∃ y z, A = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨y, z, hyz, he⟩ := card_eq_two.mp (show (A.erase x).card = 2 by
    rw [card_erase_of_mem hx, h.size A ha])
  have hne := notMem_erase x A
  rw [he, mem_insert, mem_singleton] at hne
  exact ⟨y, z, by rw [← he, insert_erase hx], by tauto, by tauto, hyz⟩

private theorem split_count (h : Free T) (ha : A ∈ T) (hx : x ∈ A)
    {S U' : Finset (Finset α)} (hs : S ⊆ through T x)
    (hf : ∀ B ∈ S, B ≠ A → B ∩ A = {x} → B ∈ U') :
    S.card ≤ U'.card + 3 := by
  obtain ⟨y, z, rfl, hxy, hxz, -⟩ := split_triple h ha hx
  let E := extra T {x, y, z} x y
  let F := extra T {x, y, z} x z
  have sub : S ⊆ U' ∪ {({x, y, z} : Finset α)} ∪ E ∪ F := by
    intro B hb
    obtain ⟨hbt, hxb⟩ := mem_filter.mp (hs hb)
    by_cases he : B = {x, y, z}
    · simp [he]
    by_cases hy : y ∈ B
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_erase.mpr ⟨he, hbt⟩, hxb, hy⟩))
    by_cases hz : z ∈ B
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨he, hbt⟩, hxb, hz⟩)
    apply mem_union_left
    apply mem_union_left
    apply mem_union_left
    apply hf B hb he
    ext t
    simp only [mem_inter, mem_insert, mem_singleton]
    grind
  have e : E.card ≤ 1 := h.extra_le ha hx (by simp) hxy
  have f : F.card ≤ 1 := h.extra_le ha hx (by simp) hxz
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have c := card_union_le (U' ∪ {({x, y, z} : Finset α)}) E
  have d := card_union_le U' {({x, y, z} : Finset α)}
  rw [card_singleton] at d
  omega

private theorem single_mem (hb : B ∈ single T A x) : B ∈ T ∧ x ∈ B ∧ B ∩ A = {x} := by
  obtain ⟨ht, e⟩ := mem_filter.mp hb
  exact ⟨ht, (mem_inter.mp (show x ∈ B ∩ A by rw [e]; simp)).1, e⟩

private theorem single_cross (h : Free T) (ha : A ∈ T) (hb : B ∈ single T A x)
    (hc : C ∈ single T A x) (hne : B ≠ C) : ∃ y, x ≠ y ∧ y ∈ B ∧ y ∈ C := by
  obtain ⟨ht, hx, he⟩ := single_mem hb
  obtain ⟨ht', hx', he'⟩ := single_mem hc
  have hn {D : Finset α} (hd : D ∩ A = {x}) : A ≠ D := by
    rintro rfl
    rw [inter_self] at hd
    have hh := h.size A ha
    rw [hd, card_singleton] at hh
    contradiction
  have neq : B ∩ C ≠ {x} := by
    intro eq
    rw [inter_comm] at he he'
    exact h.avoid _ ha _ ht _ ht' (hn (by rwa [inter_comm])) (hn (by rwa [inter_comm]))
      hne (he.trans he'.symm) (he.trans eq.symm)
  by_contra! bad
  exact neq (eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hx, hx'⟩, fun y hy =>
    by_contra fun hne' => bad y (Ne.symm hne') (mem_inter.mp hy).1 (mem_inter.mp hy).2⟩)

theorem Free.single_le (h : Free T) (ha : A ∈ T) (x : α) : (single T A x).card ≤ 3 := by
  rcases (single T A x).eq_empty_or_nonempty with e | ⟨B, hb⟩
  · simp [e]
  obtain ⟨ht, hx, -⟩ := single_mem hb
  have hs : single T A x ⊆ through T x := by
    intro C hc
    exact mem_filter.mpr ⟨(single_mem hc).1, (single_mem hc).2.1⟩
  refine (split_count (U' := ∅) h ht hx hs ?_).trans (by simp)
  intro C hc hne he
  obtain ⟨y, hy, hyc, hyb⟩ := single_cross h ha hc hb hne
  have hmem := mem_inter.mpr ⟨hyc, hyb⟩
  rw [he, mem_singleton] at hmem
  exact (hy hmem.symm).elim

theorem Free.through_le_single (h : Free T) (ha : A ∈ T) (hx : x ∈ A) :
    (through T x).card ≤ (single T A x).card + 3 :=
  split_count h ha hx (Subset.refl _) fun _ hb _ he =>
    mem_filter.mpr ⟨(mem_filter.mp hb).1, he⟩

theorem Free.through_le (h : Free T) (x : α) : (through T x).card ≤ 6 := by
  rcases (through T x).eq_empty_or_nonempty with e | ⟨A, ha⟩
  · simp [e]
  obtain ⟨ht, hx⟩ := mem_filter.mp ha
  exact (h.through_le_single ht hx).trans (Nat.add_le_add_right (h.single_le ht x) 3)

private theorem cross_ne (h : Free T) (ha : A ∈ T) (hb : B ∈ T) (hc : C ∈ T)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) (hxa : x ∈ A) (hxb : x ∈ B) (hxc : x ∈ C)
    (hy : x ≠ y) (hya : y ∈ A) (hyb : y ∈ B) (hzc : z ∈ C) : y ≠ z := by
  rintro rfl
  have le := h.extra_le ha hxa hya hy
  exact hbc (card_le_one.mp le B (mem_filter.mpr ⟨mem_erase.mpr ⟨hab.symm, hb⟩, hxb, hyb⟩)
    C (mem_filter.mpr ⟨mem_erase.mpr ⟨hac.symm, hc⟩, hxc, hzc⟩))

/-- Equality in the single-point count gives a triangle avoiding A. -/
theorem Free.single_triangle (h : Free T) (ha : A ∈ T) (hs : 3 ≤ (single T A x).card) :
    ∃ U, Triangle T x U ∧ Disjoint U A := by
  obtain ⟨B, hb, C, hc, D, hd, hbc, hbd, hcd⟩ := two_lt_card.mp hs
  obtain ⟨a, hxa, hab, hac⟩ := single_cross h ha hb hc hbc
  obtain ⟨b, hxb, hbb, hbd'⟩ := single_cross h ha hb hd hbd
  obtain ⟨c, hxc, hcc, hcd'⟩ := single_cross h ha hc hd hcd
  obtain ⟨bt, bx, be⟩ := single_mem hb
  obtain ⟨ct, cx, ce⟩ := single_mem hc
  obtain ⟨dt, dx, -⟩ := single_mem hd
  have ab := cross_ne h bt ct dt hbc hbd hcd bx cx dx hxa hab hac hbd'
  have ac := cross_ne h bt ct dt hbc hbd hcd bx cx dx hxa hab hac hcd'
  have bc := cross_ne h bt dt ct hbd hbc hcd.symm bx dx cx hxb hbb hbd' hcc
  refine ⟨{a, b, c}, ⟨a, b, c, rfl, hxa, hxb, hxc, ab, ac, bc, ?_, ?_, ?_⟩, ?_⟩
  · rwa [← triple_eq h bt bx hab hbb hxa hxb ab]
  · rwa [← triple_eq h ct cx hac hcc hxa hxc ac]
  · rwa [← triple_eq h dt dx hbd' hcd' hxb hxc bc]
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    have off {P : Finset α} {t : α} (hp : P ∩ A = {x}) (ht : t ∈ P)
        (hne : x ≠ t) : t ∉ A := fun hm =>
      hne (mem_singleton.mp (hp ▸ mem_inter.mpr ⟨ht, hm⟩)).symm
    exact ⟨off be hab hxa, off be hbb hxb, off ce hcc hxc⟩

/-- Every point of the triangle occurs on two different members through x. -/
theorem Triangle.two (t : Triangle T x U) (hy : y ∈ U) :
    ∃ P ∈ T, ∃ Q ∈ T, P ≠ Q ∧ x ∈ P ∧ x ∈ Q ∧ y ∈ P ∧ y ∈ Q ∧
      P ⊆ insert x U ∧ Q ⊆ insert x U := by
  obtain ⟨a, b, c, rfl, xa, xb, xc, ab, ac, bc, p, q, r⟩ := t
  simp only [mem_insert, mem_singleton] at hy
  have mb : b ∈ ({x, a, b} : Finset α) := by simp
  have ma : a ∈ ({x, a, b} : Finset α) := by simp
  have ma' : a ∈ ({x, a, c} : Finset α) := by simp
  rcases hy with rfl | rfl | rfl
  · refine ⟨_, p, _, q, ?_⟩
    grind
  · refine ⟨_, p, _, r, ?_⟩
    grind
  · refine ⟨_, q, _, r, ?_⟩
    grind

/-- At degree six both components of the link must be triangles.
Their six distinct triples exhaust the degree. -/
theorem Free.two_triangles (h : Free T) (hd : (through T x).card = 6) :
    ∃ U V, Triangle T x U ∧ Triangle T x V ∧ Disjoint U V := by
  have tri {P : Finset α} (hp : P ∈ T) (hx : x ∈ P) :
      ∃ U, Triangle T x U ∧ Disjoint U P :=
    h.single_triangle hp (by have := h.through_le_single hp hx; omega)
  obtain ⟨P, hp⟩ := card_pos.mp (show 0 < (through T x).card by omega)
  obtain ⟨pt, px⟩ := mem_filter.mp hp
  obtain ⟨U, tu, -⟩ := tri pt px
  refine ⟨U, ?_⟩
  obtain ⟨a, b, c, rfl, xa, xb, xc, ab, ac, bc, p, q, r⟩ := tu
  obtain ⟨V, tv, hv⟩ := tri p (by simp)
  refine ⟨V, ⟨a, b, c, rfl, xa, xb, xc, ab, ac, bc, p, q, r⟩, tv, ?_⟩
  have off := disjoint_left.mp hv
  have na : a ∉ V := fun hm => off hm (by simp)
  have nb : b ∉ V := fun hm => off hm (by simp)
  simp only [disjoint_insert_left, disjoint_singleton_left]
  refine ⟨na, nb, fun hc => ?_⟩
  obtain ⟨D, hd', _, _, _, hx, _, hy, _, sub, _⟩ := tv.two hc
  have neq : D ≠ {x, a, c} := by
    rintro rfl
    exact na (by simpa [xa.symm] using sub (show a ∈ ({x, a, c} : Finset α) by simp))
  have neq' : D ≠ {x, b, c} := by
    rintro rfl
    exact nb (by simpa [xb.symm] using sub (show b ∈ ({x, b, c} : Finset α) by simp))
  have qr : ({x, a, c} : Finset α) ≠ {x, b, c} := by
    intro he
    have hm : a ∈ ({x, a, c} : Finset α) := by simp
    rw [he] at hm
    simp [xa.symm, ab, ac] at hm
  exact cross_ne h q r hd' qr neq.symm neq'.symm
    (by simp) (by simp) hx xc (by simp) (by simp) hy rfl

/-- All three edges of a triangle appear in the link. -/
private theorem Triangle.pairs (t : Triangle T x U) :
    U.powersetCard 2 ⊆ (through T x).image (·.erase x) := by
  obtain ⟨a, b, c, rfl, xa, xb, xc, ab, ac, bc, p, q, r⟩ := t
  have pair {u v : α} (hp : ({x, u, v} : Finset α) ∈ T) (xu : x ≠ u) (xv : x ≠ v) :
      {u, v} ∈ (through T x).image (·.erase x) :=
    mem_image.mpr ⟨_, mem_filter.mpr ⟨hp, by simp⟩, erase_insert (by simp [xu, xv])⟩
  have pab := pair p xa xb
  have pac := pair q xa xc
  have pbc := pair r xb xc
  intro A ha
  obtain ⟨sub, size⟩ := mem_powersetCard.mp ha
  obtain ⟨u, v, uv, rfl⟩ := card_eq_two.mp size
  have hu := sub (show u ∈ ({u, v} : Finset α) by simp)
  have hv := sub (show v ∈ ({u, v} : Finset α) by simp)
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact (uv rfl).elim | assumption | rw [pair_comm]; assumption

/-- The complete link at degree six, as pairs on the two disjoint supports. -/
theorem Free.link_six (h : Free T) (hd : (through T x).card = 6) :
    ∃ U V : Finset α, U.card = 3 ∧ V.card = 3 ∧ Disjoint U V ∧
      (through T x).image (·.erase x) = U.powersetCard 2 ∪ V.powersetCard 2 := by
  obtain ⟨U, V, u, v, d⟩ := h.two_triangles hd
  have size {W : Finset α} (t : Triangle T x W) : W.card = 3 := by
    obtain ⟨a, b, c, rfl, _, _, _, ab, ac, bc, -⟩ := t
    simp [ab, ac, bc]
  have dp : Disjoint (U.powersetCard 2) (V.powersetCard 2) := by
    refine disjoint_left.mpr fun A ha hb => ?_
    obtain ⟨sub, n⟩ := mem_powersetCard.mp ha
    obtain ⟨a, ma⟩ := card_pos.mp (show 0 < A.card by omega)
    exact disjoint_left.mp d (sub ma) ((mem_powersetCard.mp hb).1 ma)
  refine ⟨U, V, size u, size v, d, (eq_of_subset_of_card_le (union_subset u.pairs v.pairs) ?_).symm⟩
  rw [card_union_of_disjoint dp, card_powersetCard, card_powersetCard, size u, size v]
  exact card_image_le.trans (by rw [hd]; decide)

-- Weight each meeting member twice. Incidences already do so for a double
-- overlap. The singletons supply the missing unit, and A has weight three.
theorem triple_incidence (T : Finset (Finset α)) {a b c : α} (ha : ({a, b, c} : Finset α) ∈ T)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    2 * (touch T {a, b, c}).card + 1 ≤
      (through T a).card + (through T b).card + (through T c).card +
      (single T {a, b, c} a).card + (single T {a, b, c} b).card + (single T {a, b, c} c).card := by
  let G : Finset α := {a, b, c}
  have one : 1 = ∑ B ∈ T, if B = G then (1 : ℕ) else 0 := by simp [G, ha]
  conv_lhs => rhs; rw [one]
  simp only [touch, through, single, card_filter, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro B _
  by_cases eq : B = G
  · subst B
    simp [G, ab, ac, bc]
    omega
  simp only [if_neg eq, disjoint_insert_right, disjoint_singleton_right]
  by_cases u : a ∈ B <;> by_cases v : b ∈ B <;> by_cases w : c ∈ B <;>
    simp [u, v, w, inter_singleton_of_mem, inter_singleton_of_notMem] <;> omega

/-- General neighborhood estimate using a degree bound d and single bound s.
The neighborhood includes A. -/
theorem Free.touch_bound (h : Free T) (ha : A ∈ T) {d s : ℕ}
    (hd : ∀ x ∈ A, (through T x).card ≤ d)
    (hs : ∀ x ∈ A, (single T A x).card ≤ s) :
    2 * (touch T A).card + 1 ≤ 3 * d + 3 * s := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp (h.size A ha)
  have i := triple_incidence T ha ab ac bc
  have da := hd a (by simp)
  have db := hd b (by simp)
  have dc := hd c (by simp)
  have sa := hs a (by simp)
  have sb := hs b (by simp)
  have sc := hs c (by simp)
  omega

theorem Free.touch_le (h : Free T) (ha : A ∈ T) : (touch T A).card ≤ 13 := by
  have := h.touch_bound ha (fun x _ => h.through_le x) (fun x _ => h.single_le ha x)
  omega

theorem Free.touch_le_five (h : Free T) (ha : A ∈ T) (hd : ∀ x, (through T x).card ≤ 5) :
    (touch T A).card ≤ 11 := by
  have := h.touch_bound ha (fun x _ => hd x) (fun x _ => h.single_le ha x)
  omega

theorem Free.touch_le_no_triangle (h : Free T) (ha : A ∈ T)
    (hn : ∀ x U, ¬ Triangle T x U) : (touch T A).card ≤ 10 := by
  have hs : ∀ x ∈ A, (single T A x).card ≤ 2 := by
    intro x _
    by_contra! he
    obtain ⟨U, hu, -⟩ := h.single_triangle ha he
    exact hn x U hu
  have hd : ∀ x ∈ A, (through T x).card ≤ 5 := fun x hx =>
    (h.through_le_single ha hx).trans (Nat.add_le_add_right (hs x hx) 3)
  have := h.touch_bound ha hd hs
  omega

end ErdosSwarm.Erdos20.Triples
