import ErdosSwarm.Erdos530CycleCross
import ErdosSwarm.Erdos530FRows
import ErdosSwarm.Erdos530HPerfect
import ErdosSwarm.Erdos530OddK4Cert

/-!
# Erdős #530 BOUND P9dd: odd-face `K₄` subdivisions with all paths `≥ 2` are not h-perfect

Paper: `experiments/erdos530/upper-terminal-hperfect/EP3C.md`, with the point `x` of `EP3.md` §1.
`sub ℓ`, `pt ℓ` and `wt ℓ` are the subdivision, the point and the weights of `Erdos530OddK4Cert`,
which shows `w(S) < w·x` for every stable set `S`. Here we check that the point satisfies all the
rows of `Erdos530HPerfect.InHStab`.

**Lean-checked here**, for all path lengths `ℓ p ≥ 2`:

* `skeleton_sub`: label each vertex by the branch vertex on its side of its path's light edge. The
  edges inside the classes form a forest, and any two classes are joined by at most one edge.
* `not_triangle`: `sub ℓ` has no triangle, so its clique rows are edge rows.
* `inHStab_pt`: if the four faces are odd, the point satisfies nonnegativity, every clique row and
  every odd-cycle row. The odd cycles are not classified: every cycle has at least three edges
  between classes (`Erdos530CycleCross`), and each of those is a light edge.
* `not_hPerfect_sub`: if the four faces are odd, `sub ℓ` is not h-perfect.
* `not_hPerfect_of_sub_embedding`: nor is any graph with `sub ℓ` as an induced subgraph.

**Not Lean-checked:** paths of length `1` (EP3C treats them on paper), and the link from `HasOddK4`
to an induced copy of some `sub ℓ`. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530OddK4NotHPerfect
open SimpleGraph Erdos530CycleCross Erdos530HPerfect Erdos530OddK4Cert

/-- The end of its path on whose side of the light edge a vertex lies. -/
def lab (ℓ : Fin 6 → ℕ) : V ℓ → Fin 4 :=
  Sum.elim id fun q => if q.2.val + 1 ≤ lt (sg ℓ (src q.1)) then src q.1 else tgt q.1

/-- The distance to the branch vertex of the same class. -/
def dep (ℓ : Fin 6 → ℕ) : V ℓ → ℕ :=
  Sum.elim (fun _ => 0) fun q =>
    if q.2.val + 1 ≤ lt (sg ℓ (src q.1)) then q.2.val + 1 else ℓ q.1 - (q.2.val + 1)

/-- The next vertex towards the branch vertex of the same class. -/
def par (ℓ : Fin 6 → ℕ) : V ℓ → V ℓ :=
  Sum.elim .inl fun q =>
    if q.2.val + 1 ≤ lt (sg ℓ (src q.1)) then pv ℓ q.1 q.2.val else pv ℓ q.1 (q.2.val + 2)

variable {ℓ : Fin 6 → ℕ}

/-- An inner position of a path is an inner vertex. -/
lemma pv_eq_inr (p : Fin 6) (i : ℕ) (h0 : 0 < i) (hi : i < ℓ p) :
    pv ℓ p i = .inr ⟨p, ⟨i - 1, by omega⟩⟩ := by
  have := pv_inner ℓ p ⟨i - 1, by omega⟩
  simpa only [Nat.sub_add_cancel h0] using this

lemma lab_pv (h2 : ∀ p, 2 ≤ ℓ p) (p : Fin 6) (i : ℕ) (hi : i ≤ ℓ p) :
    lab ℓ (pv ℓ p i) = if i ≤ lt (sg ℓ (src p)) then src p else tgt p := by
  have hl := lt_lt (sg ℓ (src p)) (h2 p)
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [pv_zero, if_pos (Nat.zero_le _)]; rfl
  rcases hi.eq_or_lt with rfl | hi
  · rw [pv_last _ _ (by omega), if_neg (by omega)]; rfl
  · rw [pv_eq_inr p i h0 hi]
    simp only [lab, Sum.elim_inr, Nat.sub_add_cancel h0]

lemma dep_pv (h2 : ∀ p, 2 ≤ ℓ p) (p : Fin 6) (i : ℕ) (hi : i ≤ ℓ p) :
    dep ℓ (pv ℓ p i) = if i ≤ lt (sg ℓ (src p)) then i else ℓ p - i := by
  have hl := lt_lt (sg ℓ (src p)) (h2 p)
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [pv_zero, if_pos (Nat.zero_le _)]; rfl
  rcases hi.eq_or_lt with rfl | hi
  · rw [pv_last _ _ (by omega), if_neg (by omega), Nat.sub_self]; rfl
  · rw [pv_eq_inr p i h0 hi]
    simp only [dep, Sum.elim_inr, Nat.sub_add_cancel h0]

lemma par_pv (p : Fin 6) (i : ℕ) (h0 : 0 < i) (hi : i < ℓ p) :
    par ℓ (pv ℓ p i) = if i ≤ lt (sg ℓ (src p)) then pv ℓ p (i - 1) else pv ℓ p (i + 1) := by
  rw [pv_eq_inr p i h0 hi]
  have : i - 1 + 2 = i + 1 := by omega
  simp only [par, Sum.elim_inr, Nat.sub_add_cancel h0, this]

lemma src_ne_tgt : ∀ p, src p ≠ tgt p := by decide

/-- The edges of `sub ℓ` join consecutive vertices of a path. -/
lemma adj_cases {u v : V ℓ} (h : (sub ℓ).Adj u v) :
    ∃ p, ∃ i < ℓ p, (u = pv ℓ p i ∧ v = pv ℓ p (i + 1)) ∨ (v = pv ℓ p i ∧ u = pv ℓ p (i + 1)) := by
  rcases ((fromRel_adj _ _ _).1 h).2 with ⟨p, i, hi, h⟩ | ⟨p, i, hi, h⟩
  · exact ⟨p, i, hi, .inl h⟩
  · exact ⟨p, i, hi, .inr h⟩

/-- An edge of a path is inside a class unless it is the light edge. -/
lemma lab_edge (h2 : ∀ p, 2 ≤ ℓ p) (p : Fin 6) (i : ℕ) (hi : i < ℓ p) :
    lab ℓ (pv ℓ p i) = lab ℓ (pv ℓ p (i + 1)) ↔ i ≠ lt (sg ℓ (src p)) := by
  rw [lab_pv h2 p i hi.le, lab_pv h2 p (i + 1) hi]
  have := src_ne_tgt p
  split_ifs <;> simp [this] <;> omega

/-- An edge inside a class joins a vertex to its parent. -/
lemma same_class (h2 : ∀ p, 2 ≤ ℓ p) {u v : V ℓ} (h : (sub ℓ).Adj u v) (hl : lab ℓ u = lab ℓ v) :
    (dep ℓ u = dep ℓ v + 1 ∧ v = par ℓ u) ∨ (dep ℓ v = dep ℓ u + 1 ∧ u = par ℓ v) := by
  have key : ∀ p, ∀ i < ℓ p, i ≠ lt (sg ℓ (src p)) →
      (dep ℓ (pv ℓ p i) = dep ℓ (pv ℓ p (i + 1)) + 1 ∧ pv ℓ p (i + 1) = par ℓ (pv ℓ p i)) ∨
      (dep ℓ (pv ℓ p (i + 1)) = dep ℓ (pv ℓ p i) + 1 ∧ pv ℓ p i = par ℓ (pv ℓ p (i + 1))) := by
    intro p i hi hne
    have hlt := lt_lt (sg ℓ (src p)) (h2 p)
    rw [dep_pv h2 p i hi.le, dep_pv h2 p (i + 1) hi]
    rcases lt_or_gt_of_ne hne with h | h
    · right
      rw [par_pv p (i + 1) (by omega) (by omega), if_pos (by omega), if_pos (by omega),
        if_pos (by omega), Nat.add_sub_cancel]
      exact ⟨rfl, rfl⟩
    · left
      rw [par_pv p i (by omega) hi, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact ⟨by omega, rfl⟩
  obtain ⟨p, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := adj_cases h
  · exact key p i hi ((lab_edge h2 p i hi).1 hl)
  · exact (key p i hi ((lab_edge h2 p i hi).1 hl.symm)).symm

/-- An edge between two classes is the light edge of a path. -/
lemma cross_cases (h2 : ∀ p, 2 ≤ ℓ p) {u v : V ℓ} (h : (sub ℓ).Adj u v) (hl : lab ℓ u ≠ lab ℓ v) :
    ∃ p, (u = pv ℓ p (lt (sg ℓ (src p))) ∧ v = pv ℓ p (lt (sg ℓ (src p)) + 1) ∧
        lab ℓ u = src p ∧ lab ℓ v = tgt p) ∨
      (v = pv ℓ p (lt (sg ℓ (src p))) ∧ u = pv ℓ p (lt (sg ℓ (src p)) + 1) ∧
        lab ℓ v = src p ∧ lab ℓ u = tgt p) := by
  have key : ∀ p, lab ℓ (pv ℓ p (lt (sg ℓ (src p)))) = src p ∧
      lab ℓ (pv ℓ p (lt (sg ℓ (src p)) + 1)) = tgt p := by
    intro p
    have := lt_lt (sg ℓ (src p)) (h2 p)
    rw [lab_pv h2 p _ this.le, lab_pv h2 p _ this, if_pos le_rfl, if_neg (by omega)]
    exact ⟨rfl, rfl⟩
  obtain ⟨p, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := adj_cases h
  · obtain rfl := not_not.1 (mt (lab_edge h2 p i hi).2 hl)
    exact ⟨p, .inl ⟨rfl, rfl, key p⟩⟩
  · obtain rfl := not_not.1 (mt (lab_edge h2 p i hi).2 hl.symm)
    exact ⟨p, .inr ⟨rfl, rfl, key p⟩⟩

/-- The labelling by the sides of the light edges is a skeleton of `sub ℓ`. -/
theorem skeleton_sub (ℓ : Fin 6 → ℕ) (h2 : ∀ p, 2 ≤ ℓ p) : Skeleton (sub ℓ) (lab ℓ) where
  forest := by
    classical
    -- order by the distance to the branch vertex, ties broken by an enumeration
    let e := Fintype.equivFin (V ℓ)
    let r : V ℓ → ℕ := fun v => dep ℓ v * Fintype.card (V ℓ) + (e v).val
    have hdiv : ∀ v, r v / Fintype.card (V ℓ) = dep ℓ v := fun v => by
      have := (e v).isLt
      change (dep ℓ v * _ + (e v).val) / _ = _
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this, add_zero]
    have hinj : Function.Injective r := fun u v h => by
      have hd : dep ℓ u = dep ℓ v := by rw [← hdiv u, ← hdiv v, h]
      have h' : dep ℓ u * _ + (e u).val = dep ℓ v * _ + (e v).val := h
      rw [hd] at h'
      exact e.injective (Fin.ext (Nat.add_left_cancel h'))
    have hmono : ∀ u v, r u < r v → dep ℓ u ≤ dep ℓ v := fun u v h => by
      rw [← hdiv u, ← hdiv v]; exact Nat.div_le_div_right h.le
    have key : ∀ c d, ((sub ℓ).deleteEdges {e | ∃ a b, e = s(a, b) ∧ lab ℓ a ≠ lab ℓ b}).Adj c d →
        r d < r c → d = par ℓ c := by
      intro c d h hr
      rw [deleteEdges_adj] at h
      have hl : lab ℓ c = lab ℓ d := by_contra fun hne => h.2 ⟨c, d, rfl, hne⟩
      have := hmono _ _ hr
      rcases same_class h2 h.1 hl with ⟨_, h⟩ | ⟨_, _⟩
      · exact h
      · omega
    exact Erdos530FRows.isAcyclic_of_rank r hinj fun a b c ha hb hac hbc =>
      (key c a ha hac).trans (key c b hb hbc).symm
  single := by
    have inj : ∀ p q, src p = src q → tgt p = tgt q → p = q := by decide
    have opp : ∀ p q, src p = tgt q → tgt p ≠ src q := by decide
    intro a b a' b' h h' hne ha hb
    obtain ⟨p, ⟨h1, h2', h3, h4⟩ | ⟨h1, h2', h3, h4⟩⟩ := cross_cases h2 h hne
    · obtain ⟨q, ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩⟩ := cross_cases h2 h' (ha ▸ hb ▸ hne)
      · obtain rfl := inj p q (by rw [← h3, ha, g3]) (by rw [← h4, hb, g4])
        exact ⟨h1.trans g1.symm, h2'.trans g2.symm⟩
      · exact absurd (by rw [← h4, hb, g3]) (opp p q (by rw [← h3, ha, g4]))
    · obtain ⟨q, ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩⟩ := cross_cases h2 h' (ha ▸ hb ▸ hne)
      · exact absurd (by rw [← h4, ha, g3]) (opp p q (by rw [← h3, hb, g4]))
      · obtain rfl := inj p q (by rw [← h3, hb, g3]) (by rw [← h4, ha, g4])
        exact ⟨h2'.trans g2.symm, h1.trans g1.symm⟩

/-- An edge between two classes has `x`-sum at most `2/3`. -/
theorem cross_row (ℓ : Fin 6 → ℕ) (h2 : ∀ p, 2 ≤ ℓ p) (hodd : ∀ t, Odd (faceLen ℓ t))
    (u v : V ℓ) (h : (sub ℓ).Adj u v) (hne : lab ℓ u ≠ lab ℓ v) : pt ℓ u + pt ℓ v ≤ 2 / 3 := by
  obtain ⟨p, hp⟩ := cross_cases h2 h hne
  have key := pt_edge h2 hodd p _ (lt_lt (sg ℓ (src p)) (h2 p))
  rw [if_pos rfl] at key
  rcases hp with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> linarith

/-- An edge between two classes has an inner vertex as an end. -/
lemma cross_inner (h2 : ∀ p, 2 ≤ ℓ p) {u v : V ℓ} (h : (sub ℓ).Adj u v)
    (hl : lab ℓ u ≠ lab ℓ v) : (∃ q, u = .inr q) ∨ ∃ q, v = .inr q := by
  have key : ∀ p, (∃ q, pv ℓ p (lt (sg ℓ (src p))) = .inr q) ∨
      ∃ q, pv ℓ p (lt (sg ℓ (src p)) + 1) = .inr q := by
    intro p
    have := h2 p
    cases sg ℓ (src p)
    · exact .inr ⟨_, pv_eq_inr p 1 one_pos (by omega)⟩
    · exact .inl ⟨_, pv_eq_inr p 1 one_pos (by omega)⟩
  obtain ⟨p, ⟨h1, h1', -⟩ | ⟨h1, h1', -⟩⟩ := cross_cases h2 h hl
  · rw [h1, h1']; exact key p
  · rw [h1, h1']; exact (key p).symm

/-- An inner vertex has a neighbour in at most one other class. -/
lemma lab_of_cross (h2 : ∀ p, 2 ≤ ℓ p) (q : Σ p : Fin 6, Fin (ℓ p - 1)) {v : V ℓ}
    (h : (sub ℓ).Adj (.inr q) v) (hl : lab ℓ (.inr q) ≠ lab ℓ v) :
    lab ℓ v = if lab ℓ (.inr q) = src q.1 then tgt q.1 else src q.1 := by
  have key : ∀ p i, (.inr q : V ℓ) = pv ℓ p i → q.1 = p := by
    intro p i h
    unfold pv at h
    split_ifs at h
    rw [Sum.inr.inj h]
  obtain ⟨p, ⟨h1, -, h3, h4⟩ | ⟨-, h1, h3, h4⟩⟩ := cross_cases h2 h hl
  · rw [h3, h4, key p _ h1, if_pos rfl]
  · rw [h3, h4, key p _ h1, if_neg (src_ne_tgt p).symm]

/-- `sub ℓ` has no triangle. -/
theorem not_triangle (h2 : ∀ p, 2 ≤ ℓ p) (a b c : V ℓ) (hab : (sub ℓ).Adj a b)
    (hac : (sub ℓ).Adj a c) (hbc : (sub ℓ).Adj b c) : False := by
  have hs := (skeleton_sub ℓ h2).single
  by_cases ab : lab ℓ a = lab ℓ b
  · by_cases ac : lab ℓ a = lab ℓ c
    · -- inside a class adjacent vertices have distances of different parity
      have := same_class h2 hab ab
      have := same_class h2 hac ac
      have := same_class h2 hbc (ab.symm.trans ac)
      omega
    · exact hab.ne (hs a c b c hac hbc ac ab rfl).1
  by_cases ac : lab ℓ a = lab ℓ c
  · exact hac.ne (hs a b c b hab hbc.symm ab ac rfl).1
  by_cases bc : lab ℓ b = lab ℓ c
  · exact hbc.ne (hs b a c a hab.symm hac.symm (Ne.symm ab) bc rfl).1
  rcases cross_inner h2 hab ab with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact bc ((lab_of_cross h2 q hab ab).trans (lab_of_cross h2 q hac ac).symm)
  · exact ac ((lab_of_cross h2 q hab.symm (Ne.symm ab)).trans (lab_of_cross h2 q hbc bc).symm)

/-- Cliques of `sub ℓ` have at most two vertices. -/
theorem clique_card (ℓ : Fin 6 → ℕ) (h2 : ∀ p, 2 ≤ ℓ p) (K : Finset (V ℓ))
    (hK : (sub ℓ).IsClique (K : Set (V ℓ))) : K.card ≤ 2 := by
  by_contra hc
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 hc)
  exact not_triangle h2 a b c (hK ha hb hab) (hK ha hc hac) (hK hb hc hbc)

/-- The point satisfies every row: nonnegativity, the clique rows and the odd-cycle rows. -/
theorem inHStab_pt (ℓ : Fin 6 → ℕ) (h2 : ∀ p, 2 ≤ ℓ p) (hodd : ∀ t, Odd (faceLen ℓ t)) :
    InHStab (sub ℓ) (pt ℓ) where
  nonneg v := by unfold pt; split_ifs <;> norm_num
  clique K hK := by
    classical
    have hc := clique_card ℓ h2 K hK
    interval_cases h : K.card
    · simp [Finset.card_eq_zero.1 h]
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      rw [Finset.sum_singleton, pt]
      split_ifs <;> norm_num
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
      rw [Finset.sum_pair hab]
      exact edge_row h2 hodd a b (hK (by simp) (by simp) hab)
  cycle _ c hc _ := cycle_row (skeleton_sub ℓ h2) (pt ℓ) (edge_row h2 hodd)
    (cross_row ℓ h2 hodd) c hc

/-- **An odd-face subdivision of `K₄` with all paths of length at least `2` is not h-perfect.** -/
theorem not_hPerfect_sub (ℓ : Fin 6 → ℕ) (h2 : ∀ p, 2 ≤ ℓ p) (hodd : ∀ t, Odd (faceLen ℓ t)) :
    ¬ HPerfect (sub ℓ) :=
  not_hPerfect_of_cert (inHStab_pt ℓ h2 hodd) (fun v => (wt ℓ v : ℚ)) fun S hS =>
    wt_lt h2 hodd S fun _ hu _ hv h => hS hu hv h.ne h

/-- **A graph with such a subdivision as an induced subgraph is not h-perfect.** -/
theorem not_hPerfect_of_sub_embedding {W : Type*} {G : SimpleGraph W} (ℓ : Fin 6 → ℕ)
    (h2 : ∀ p, 2 ≤ ℓ p) (hodd : ∀ t, Odd (faceLen ℓ t)) (f : sub ℓ ↪g G) : ¬ HPerfect G :=
  fun h => not_hPerfect_sub ℓ h2 hodd (h.of_embedding f)

/-- All paths of length `3`. -/
example : ¬ HPerfect (sub fun _ => 3) :=
  not_hPerfect_sub _ (fun _ => by norm_num) (by decide)

end ErdosSwarm.Erdos530OddK4NotHPerfect
