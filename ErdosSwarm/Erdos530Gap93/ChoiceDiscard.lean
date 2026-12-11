import ErdosSwarm.Erdos530Gap96.Discard
import ErdosSwarm.Erdos530Gap94.Data

/-!
# The choice discard of threshold Lemma 4 (P4b of the 93/100 plan for Erdős #530)

The crossed-edge step of Lemma 4 in `experiments/erdos530/upper-slope-threshold/NOTES.md`,
§2. Gap96's `Discard96.discard_core` assumes that every outsider is sent into the seed by at
most one listed isometry. Here every outsider `x` gets an arbitrary map `gx x`. Besides the
deletions of the distance packing lemma, an incidence `(x, a)` is removed when a listed map
`g ≠ gx x` sends `x` into `S` and `a` into `B` (the set `unchosen`). Lemma 4 bounds that set
by its choice of `gx`, which is done separately.

The `Matched` condition only compares kept incidences. So the light class on an edge `a y`
from the seed to an outsider (the ninth class of Gap103's `charged`) is not needed. The
comparison of `(x, a)` with `(y, a')` that crosses the edge `y a` is covered by the light
class of `(y, a')` when the map taking `y` to `a` is unlisted. When that map is listed, so is
its inverse (the list is inverse-closed), which takes `x` to `a'` and `a` to `y`. That map is
`gx x`, or else `(x, a)` is unchosen. The light-map term is therefore `2|B|LH`, not Gap96's
`4|B|LH`.
-/

namespace ErdosSwarm.Erdos530Gap93

namespace ChoiceDiscard

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap103 ErdosSwarm.Erdos530Gap103.Discard
open ErdosSwarm.Erdos530Gap96 ErdosSwarm.Erdos530Gap96.Discard96
open scoped Classical

/-- Incidences `(x, a)` for which a listed map other than `gx x` sends `x` into `S` and `a`
into `B`. -/
noncomputable def unchosen (S B : Finset ℕ) (Λ : Finset (Bool × ℤ)) (gx : ℕ → Bool × ℤ) :
    Finset (ℕ × ℕ) :=
  (B ×ˢ S).filter fun p : ℕ × ℕ =>
    ∃ g ∈ Λ, g ≠ gx p.1 ∧ p.1 ∈ hits S B g ∧ ∃ y ∈ B, iso g p.2 = (y : ℤ)

/-- The first eight charged classes of Gap103's `charged`, without the light class on an edge
from the seed to an outsider. -/
noncomputable def charged8 (G : SimpleGraph ℕ) (U S B : Finset ℕ) (Λ : Finset (Bool × ℤ)) :
    Finset (ℕ × ℕ) :=
  ((B ×ˢ S).filter fun p : ℕ × ℕ => G.Adj p.1 p.2) ∪
  (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ u ∈ S, p.1 + u = 2 * p.2) ∪
  (quadPairs G U ∪
  (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ S, G.Adj p.1 y ∧
      ((∃ w ∈ S, (p.2 : ℤ) + w = p.1 + y) ∨ ∃ w ∈ S, (p.2 : ℤ) - w = p.1 - y)) ∪
  (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ a' ∈ S, (p.2 : ℤ) + a' = 2 * p.1) ∪
  (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ B, p.1 + y = 2 * p.2) ∪
  (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ B, G.Adj p.1 y ∧
      ((∃ w ∈ S, (p.2 : ℤ) + w = p.1 + y) ∨ ∃ w ∈ S, (p.2 : ℤ) - w = p.1 - y)) ∪
  ((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ a' ∈ S, G.Adj p.1 a' ∧ ∃ s : Bool,
      via s (p.1 : ℤ) (a' : ℤ) ∉ Λ ∧
        ∃ y ∈ B, iso (via s (p.1 : ℤ) (a' : ℤ)) p.2 = (y : ℤ))))))))

section Kept

variable {U S B : Finset ℕ} {G : SimpleGraph ℕ} {Λ : Finset (Bool × ℤ)} {gx : ℕ → Bool × ℤ}

/-- A kept incidence has a length that is not a positive difference of `S`. -/
lemma rem_of_not_charged (hSU : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ)) (hBU : B ⊆ U)
    (hBS : ∀ x ∈ B, x ∉ S) {x a : ℕ} (hx : x ∈ B) (ha : a ∈ S)
    (hp : (x, a) ∉ charged8 G U S B Λ) :
    ∀ u ∈ S, ∀ w ∈ S, ((u : ℤ) - w).natAbs ≠ ((x : ℤ) - a).natAbs := by
  have hI : (x, a) ∈ B ×ˢ S := mem_product.mpr ⟨hx, ha⟩
  simp only [charged8, mem_union, mem_filter, not_or] at hp
  obtain ⟨c1, c2, nq, c4, -, -, -, -⟩ := hp
  have n1 : ¬G.Adj x a := fun h => c1 ⟨hI, h⟩
  have n2a : ¬∃ u ∈ S, x + u = 2 * a := fun h => c2 ⟨hI, h⟩
  have n2e : ¬∃ y ∈ S, G.Adj x y ∧
      ((∃ w ∈ S, (a : ℤ) + w = x + y) ∨ ∃ w ∈ S, (a : ℤ) - w = x - y) := fun h => c4 ⟨hI, h⟩
  have hxS : x ∉ S := hBS x hx
  have hxa : x ≠ a := fun h => hxS (by rw [h]; exact ha)
  have hSS : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → ¬G.Adj u w :=
    fun u hu w hw huw => hind (mem_coe.mpr hu) (mem_coe.mpr hw) huw
  have hdiff : ∀ u ∈ S, ∀ w ∈ S, (x : ℤ) - a = u - w → False := by
    intro u hu w hw h
    have hxu : x ≠ u := fun h => hxS (by rw [h]; exact hu)
    have hxw : x ≠ w := fun h => hxS (by rw [h]; exact hw)
    by_cases hau : a = u
    · exact n2a ⟨w, hw, by omega⟩
    have haw : a ≠ w := by omega
    have huw : u ≠ w := by omega
    by_cases e1 : G.Adj x w
    · exact n2e ⟨w, hw, e1, Or.inl ⟨u, hu, by omega⟩⟩
    by_cases e2 : G.Adj x u
    · exact n2e ⟨u, hu, e2, Or.inr ⟨w, hw, by omega⟩⟩
    exact nq (mem_quadPairs (hBU hx) (hSU hw) (hSU ha) (hSU hu) (by omega) hxa hxu hau hxw
      e1 n1 e2 (hSS w hw a ha (Ne.symm haw)) (hSS w hw u hu (Ne.symm huw))
      (hSS a ha u hu hau) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
  intro u hu w hw habs
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact hdiff u hu w hw (by omega)
  · exact hdiff w hw u hu (by omega)

/-- Two kept incidences at the same distance: the second is the partner of the first under
the map chosen at the first outsider. -/
lemma partner_of_not_charged (hSU : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ)) (hBU : B ⊆ U)
    (hBS : ∀ x ∈ B, x ∉ S) (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ) {x a y a' : ℕ} (hx : x ∈ B)
    (ha : a ∈ S) (hy : y ∈ B) (ha' : a' ∈ S)
    (hp : (x, a) ∉ charged8 G U S B Λ ∪ unchosen S B Λ gx)
    (hp' : (y, a') ∉ charged8 G U S B Λ ∪ unchosen S B Λ gx) (hne : (y, a') ≠ (x, a))
    (hd : ((x : ℤ) - a).natAbs = ((y : ℤ) - a').natAbs) :
    (y : ℤ) = iso (gx x) a ∧ (a' : ℤ) = iso (gx x) x := by
  have hI : (x, a) ∈ B ×ˢ S := mem_product.mpr ⟨hx, ha⟩
  have hI' : (y, a') ∈ B ×ˢ S := mem_product.mpr ⟨hy, ha'⟩
  rw [mem_union, not_or] at hp hp'
  obtain ⟨hp, hpu⟩ := hp
  obtain ⟨hp', -⟩ := hp'
  simp only [charged8, mem_union, mem_filter, not_or] at hp hp'
  obtain ⟨c1, -, nq, -, c5, c6, c7, c8⟩ := hp
  obtain ⟨m1, -, -, -, -, -, -, m8⟩ := hp'
  have n1 : ¬G.Adj x a := fun h => c1 ⟨hI, h⟩
  have n3x : ¬∃ a'' ∈ S, (a : ℤ) + a'' = 2 * x := fun h => c5 ⟨hI, h⟩
  have n3a : ¬∃ y ∈ B, x + y = 2 * a := fun h => c6 ⟨hI, h⟩
  have n3e : ¬∃ y ∈ B, G.Adj x y ∧
      ((∃ w ∈ S, (a : ℤ) + w = x + y) ∨ ∃ w ∈ S, (a : ℤ) - w = x - y) := fun h => c7 ⟨hI, h⟩
  have m1' : ¬G.Adj y a' := fun h => m1 ⟨hI', h⟩
  have hxS : x ∉ S := hBS x hx
  have hyS : y ∉ S := hBS y hy
  have hxa : x ≠ a := fun h => hxS (by rw [h]; exact ha)
  have hxa' : x ≠ a' := fun h => hxS (by rw [h]; exact ha')
  have hya : y ≠ a := fun h => hyS (by rw [h]; exact ha)
  have hSS : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → ¬G.Adj u w :=
    fun u hu w hw huw => hind (mem_coe.mpr hu) (mem_coe.mpr hw) huw
  have hne' : ¬(y = x ∧ a' = a) := fun h => hne (Prod.ext h.1 h.2)
  -- the comparison goes through the isometry taking `x` to `a'` and `a` to `y`
  have stepA : ∀ s : Bool, iso (via s (x : ℤ) (a' : ℤ)) a = (y : ℤ) →
      iso (via s (y : ℤ) (a : ℤ)) a' = (x : ℤ) →
      isoInv (via s (y : ℤ) (a : ℤ)) = via s (x : ℤ) (a' : ℤ) → (G.Adj x a' ∨ G.Adj a y) →
      (y : ℤ) = iso (gx x) a ∧ (a' : ℤ) = iso (gx x) x := by
    intro s h1 h3 h4 hadj
    have hxh : x ∈ hits S B (via s (x : ℤ) (a' : ℤ)) :=
      mem_hits.mpr ⟨hx, a', ha', iso_via s _ _⟩
    by_cases hΛ : via s (x : ℤ) (a' : ℤ) ∈ Λ
    · by_cases hch : via s (x : ℤ) (a' : ℤ) = gx x
      · rw [← hch, h1, iso_via]
        exact ⟨rfl, rfl⟩
      · exact (hpu (mem_filter.mpr ⟨hI, _, hΛ, hch, hxh, y, hy, h1⟩)).elim
    · rcases hadj with hadj | hadj
      · exact (c8 ⟨hI, a', ha', hadj, s, hΛ, y, hy, h1⟩).elim
      · have hΛ' : via s (y : ℤ) (a : ℤ) ∉ Λ := fun h => hΛ (h4 ▸ hinv _ h)
        exact (m8 ⟨hI', a, ha, hadj.symm, s, hΛ', x, hx, h3⟩).elim
  rcases Int.natAbs_eq_natAbs_iff.mp hd with h | h
  · -- translated incidences, `x + a' = y + a`: the isometry is a reflection
    by_cases hxy : x = y
    · exact absurd ⟨hxy.symm, by omega⟩ hne'
    by_cases haa : a = a'
    · exact absurd (by omega : x = y) hxy
    have i1 : iso (via true (x : ℤ) (a' : ℤ)) a = (y : ℤ) := by
      simp only [iso, via, if_true]
      omega
    have i3 : iso (via true (y : ℤ) (a : ℤ)) a' = (x : ℤ) := by
      simp only [iso, via, if_true]
      omega
    have i4 : isoInv (via true (y : ℤ) (a : ℤ)) = via true (x : ℤ) (a' : ℤ) := by
      simp only [isoInv, via, if_true, Prod.mk.injEq, true_and]
      omega
    by_cases e1 : G.Adj x a'
    · exact stepA true i1 i3 i4 (Or.inl e1)
    by_cases e2 : G.Adj a y
    · exact stepA true i1 i3 i4 (Or.inr e2)
    by_cases e3 : G.Adj x y
    · exact (n3e ⟨y, hy, e3, Or.inr ⟨a', ha', by omega⟩⟩).elim
    exact (nq (mem_quadPairs (hBU hx) (hSU ha') (hBU hy) (hSU ha) (by omega) hxy hxa hya
      hxa' e1 e3 n1 (fun h => m1' h.symm) (hSS a' ha' a ha (Ne.symm haa))
      (fun h => e2 h.symm) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))))).elim
  · -- reflected incidences, `x + y = a + a'`: the isometry is a translation
    by_cases hxy : x = y
    · exact (n3x ⟨a', ha', by omega⟩).elim
    by_cases haa : a = a'
    · exact (n3a ⟨y, hy, by omega⟩).elim
    have i1 : iso (via false (x : ℤ) (a' : ℤ)) a = (y : ℤ) := by
      simp only [iso, via, Bool.false_eq_true, if_false]
      omega
    have i3 : iso (via false (y : ℤ) (a : ℤ)) a' = (x : ℤ) := by
      simp only [iso, via, Bool.false_eq_true, if_false]
      omega
    have i4 : isoInv (via false (y : ℤ) (a : ℤ)) = via false (x : ℤ) (a' : ℤ) := by
      simp only [isoInv, via, Bool.false_eq_true, if_false, Prod.mk.injEq, true_and]
      omega
    by_cases e1 : G.Adj x a'
    · exact stepA false i1 i3 i4 (Or.inl e1)
    by_cases e2 : G.Adj a y
    · exact stepA false i1 i3 i4 (Or.inr e2)
    by_cases e3 : G.Adj x y
    · exact (n3e ⟨y, hy, e3, Or.inl ⟨a', ha', by omega⟩⟩).elim
    exact (nq (mem_quadPairs (hBU hx) (hBU hy) (hSU ha) (hSU ha') (by omega) hxa hxa' haa
      hxy e3 n1 e1 (fun h => e2 h.symm) m1' (hSS a ha a' ha' haa)
      (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))).elim

end Kept

-- ## The count

lemma final_arith {c t1 t2a tq t2e t3x t3a t3e t3h e3 P Q n b : ℕ} {L : ℕ} {H J : ℝ}
    (hc : c ≤ t1 + (t2a + (tq + (t2e + (t3x + (t3a + (t3e + t3h)))))))
    (b2a : t2a ≤ P) (bq : tq ≤ Q * 16) (b2e : (t2e : ℝ) ≤ t1 * (2 * J)) (b3x : t3x ≤ P)
    (b3a : t3a ≤ P) (b3e : (t3e : ℝ) ≤ e3 * (2 * J)) (b3h : t3h ≤ t1 * (2 * n))
    (be1 : t1 ≤ b * L) (be3 : e3 ≤ b * L) (hn : (n : ℝ) ≤ H) (hJ : 0 ≤ J) :
    (c : ℝ) ≤ b * L * (1 + 4 * J + 2 * H) + 16 * Q + 3 * P := by
  have hcR : (c : ℝ) ≤ t1 + (t2a + (tq + (t2e + (t3x + (t3a + (t3e + t3h)))))) := by
    exact_mod_cast hc
  have b2aR : (t2a : ℝ) ≤ P := by exact_mod_cast b2a
  have bqR : (tq : ℝ) ≤ Q * 16 := by exact_mod_cast bq
  have b3xR : (t3x : ℝ) ≤ P := by exact_mod_cast b3x
  have b3aR : (t3a : ℝ) ≤ P := by exact_mod_cast b3a
  have b3hR : (t3h : ℝ) ≤ t1 * (2 * n) := by exact_mod_cast b3h
  have be1R : (t1 : ℝ) ≤ b * L := by exact_mod_cast be1
  have be3R : (e3 : ℝ) ≤ b * L := by exact_mod_cast be3
  have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have p1 : (t1 : ℝ) * (2 * J) ≤ b * L * (2 * J) :=
    mul_le_mul_of_nonneg_right be1R (by linarith)
  have p2 : (e3 : ℝ) * (2 * J) ≤ b * L * (2 * J) :=
    mul_le_mul_of_nonneg_right be3R (by linarith)
  have hbL : (0 : ℝ) ≤ b * L := by positivity
  have p3 : (t1 : ℝ) * (2 * n) ≤ b * L * (2 * H) :=
    mul_le_mul be1R (by linarith) (by positivity) hbL
  have e : (b : ℝ) * L * (1 + 4 * J + 2 * H) =
      b * L + b * L * (2 * J) + b * L * (2 * J) + b * L * (2 * H) := by ring
  rw [e]
  linarith

/-- The eight charged classes are small, for seeds of multiplicity at most `J`. -/
lemma card_charged8_le {U S B : Finset ℕ} {G : SimpleGraph ℕ} {Λ : Finset (Bool × ℤ)}
    (hSU : S ⊆ U) (hB : B ⊆ U \ S) {J H : ℝ} {n L : ℕ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L)
    (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ) (hlight : ∀ g ∉ Λ, (hits S B g).card ≤ n)
    (hn : (n : ℝ) ≤ H) :
    ((charged8 G U S B Λ).card : ℝ) ≤ B.card * L * (1 + 4 * J + 2 * H) +
      16 * (edgeFreeQuadruples G U).card + 3 * progCount U := by
  have hBU : B ⊆ U := fun x hx => (mem_sdiff.mp (hB hx)).1
  have hJ : 0 ≤ J := le_trans (Nat.cast_nonneg _) (hdiff 1 one_pos)
  have hc : (charged8 G U S B Λ).card ≤ _ := card_union_le_add (card_union_le_add
    (card_union_le_add (card_union_le_add (card_union_le_add (card_union_le_add
      (card_union_le _ _))))))
  exact final_arith hc (card_doubled_seed_le hSU hBU) (card_quadPairs_le G U)
    (card_edge_rel_le (B := B) (G := G) hdiff hsum S) (card_same_outsider_le hSU hBU)
    (card_doubled_outsider_le hSU hBU) (card_edge_rel_le (B := B) (G := G) hdiff hsum B)
    (card_light_fst_le (G := G) hinv hlight)
    (card_adj_le hBU hSU hdeg) (card_adj_le hBU hBU hdeg) hn hJ

/-- **P4b.** The choice discard: with an arbitrary map `gx x` at every outsider, discarding the
eight charged classes and the unchosen incidences leaves a matched set. -/
theorem discard_choice {U S B : Finset ℕ} {G : SimpleGraph ℕ} (hSU : S ⊆ U)
    (hind : G.IsIndepSet (S : Set ℕ)) (hB : B ⊆ U \ S) {J H : ℝ} {L : ℕ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L)
    {Λ : Finset (Bool × ℤ)} (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ)
    (hlight : ∀ g ∉ Λ, ((hits S B g).card : ℝ) < H) (gx : ℕ → Bool × ℤ) :
    ∃ A : Finset (ℕ × ℕ), Erdos530Gap94.Matched S B A gx ∧
      (((B ×ˢ S) \ A).card : ℝ) ≤ B.card * L * (1 + 4 * J + 2 * H) +
          16 * (edgeFreeQuadruples G U).card + 3 * progCount U +
          (unchosen S B Λ gx).card := by
  have hBU : B ⊆ U := fun x hx => (mem_sdiff.mp (hB hx)).1
  have hBS : ∀ x ∈ B, x ∉ S := fun x hx => (mem_sdiff.mp (hB hx)).2
  obtain ⟨g₀, hg₀⟩ := Infinite.exists_notMem_finset Λ
  have hH : 0 < H := lt_of_le_of_lt (Nat.cast_nonneg _) (hlight g₀ hg₀)
  have hn : ((⌊H⌋₊ : ℕ) : ℝ) ≤ H := Nat.floor_le hH.le
  have hlight' : ∀ g ∉ Λ, (hits S B g).card ≤ ⌊H⌋₊ :=
    fun g hg => Nat.le_floor (hlight g hg).le
  refine ⟨(B ×ˢ S) \ (charged8 G U S B Λ ∪ unchosen S B Λ gx), ⟨sdiff_subset, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, a⟩ hp
    obtain ⟨hI, hp⟩ := mem_sdiff.mp hp
    obtain ⟨hx, ha⟩ := mem_product.mp hI
    exact rem_of_not_charged hSU hind hBU hBS hx ha fun h => hp (mem_union_left _ h)
  · rintro ⟨x, a⟩ hp ⟨y, a'⟩ hp' hne hd
    obtain ⟨hI, hp⟩ := mem_sdiff.mp hp
    obtain ⟨hI', hp'⟩ := mem_sdiff.mp hp'
    obtain ⟨hx, ha⟩ := mem_product.mp hI
    obtain ⟨hy, ha'⟩ := mem_product.mp hI'
    exact partner_of_not_charged hSU hind hBU hBS hinv hx ha hy ha' hp hp' (Ne.symm hne) hd
  · have hsub : (B ×ˢ S) \ ((B ×ˢ S) \ (charged8 G U S B Λ ∪ unchosen S B Λ gx)) ⊆
        charged8 G U S B Λ ∪ unchosen S B Λ gx := by
      intro p hp
      rw [sdiff_sdiff_right_self, inf_eq_inter] at hp
      exact (mem_inter.mp hp).2
    have h1 := card_charged8_le hSU hB hdiff hsum hdeg hinv hlight' hn
    have h2 : (((B ×ˢ S) \ ((B ×ˢ S) \ (charged8 G U S B Λ ∪ unchosen S B Λ gx))).card : ℝ) ≤
        (charged8 G U S B Λ).card + (unchosen S B Λ gx).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith

end ChoiceDiscard

end ErdosSwarm.Erdos530Gap93
