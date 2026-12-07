import ErdosSwarm.Erdos530Gap96.CommonHits
import ErdosSwarm.Erdos530Gap96.Data
import ErdosSwarm.Erdos530Gap96.HeavyPacking
import ErdosSwarm.Erdos530Gap96.Progressions
import ErdosSwarm.Erdos530Gap96.RepBounds
import ErdosSwarm.Erdos530Gap103.IncidenceDiscard
import Mathlib.Data.Nat.Dist

/-!
# The discard count of the distance-packing lemma (W3) for the 24/25 bound in Erdős #530

Second and third paragraphs of the proof of the distance-packing lemma in §3 of
`experiments/erdos530/upper-deletion-sharper/NOTES.md`, for an independent seed `S` whose
positive differences and ordered sums have multiplicity at most `J`.

Given an inverse-closed list `Λ` of integer isometries such that every unlisted isometry sends
fewer than `H` points of `B` into `S`, and a set `Z` of outsiders off which every point of `B`
is sent into `S` by at most one listed isometry, at most

  `|Z||S| + |B|L(1 + 4J + 4H) + 16 Q₄ + 3 · progCount U`

incidences of `B × S` need to be discarded so that the surviving unsigned distances avoid the
positive differences of `S` and each occurs at most twice (`discard96`).

The proof reuses the classes and the case analysis of the Sidon case,
`Erdos530Gap103.discard` (`IncidenceDiscard.lean`), which do not use the Sidon property; only
the counting changes. Progressions are counted by `progCount U` (bounded by W2,
`prog_bound`), the three-per-edge counts become `2J` per edge (`diffCount`, `sumCount`), and the
edges at `B` are counted by the degree bound `L`.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap103

namespace Discard96

open scoped Classical
open ErdosSwarm.Erdos530Gap103.Discard

/-! ## Progressions -/

/-- Incidences `(x, a)` with `x + u = 2a`, `u ∈ S`, give progressions `(x, u, a)` of `U`. -/
lemma card_doubled_seed_le {U S B : Finset ℕ} (hSU : S ⊆ U) (hBU : B ⊆ U) :
    ((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ u ∈ S, p.1 + u = 2 * p.2).card ≤ progCount U := by
  unfold progCount
  refine card_le_card_of_injOn (fun p => (p.1, 2 * p.2 - p.1, p.2)) ?_ ?_
  · rintro ⟨x, a⟩ hp
    rw [mem_coe, mem_filter] at hp
    obtain ⟨hp, u, hu, h⟩ := hp
    obtain ⟨hx, ha⟩ := mem_product.mp hp
    simp only at h
    have e : 2 * a - x = u := by omega
    rw [mem_coe, mem_filter]
    simp only [e, mem_product]
    exact ⟨⟨hBU hx, hSU hu, hSU ha⟩, h⟩
  · rintro ⟨x, a⟩ _ ⟨x', a'⟩ _ heq
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨heq.1, heq.2.2⟩

/-- Incidences `(x, a)` with `a + a' = 2x`, `a' ∈ S`, give progressions `(a, a', x)`. -/
lemma card_same_outsider_le {U S B : Finset ℕ} (hSU : S ⊆ U) (hBU : B ⊆ U) :
    ((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ a' ∈ S, (p.2 : ℤ) + a' = 2 * p.1).card ≤
      progCount U := by
  unfold progCount
  refine card_le_card_of_injOn (fun p => (p.2, 2 * p.1 - p.2, p.1)) ?_ ?_
  · rintro ⟨x, a⟩ hp
    rw [mem_coe, mem_filter] at hp
    obtain ⟨hp, a', ha', h⟩ := hp
    obtain ⟨hx, ha⟩ := mem_product.mp hp
    simp only at h
    have e : 2 * x - a = a' := by omega
    rw [mem_coe, mem_filter]
    simp only [e, mem_product]
    exact ⟨⟨hSU ha, hSU ha', hBU hx⟩, by omega⟩
  · rintro ⟨x, a⟩ _ ⟨x', a'⟩ _ heq
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨heq.2.2, heq.1⟩

/-- Incidences `(x, a)` with `x + y = 2a`, `y ∈ B`, give progressions `(x, y, a)`. -/
lemma card_doubled_outsider_le {U S B : Finset ℕ} (hSU : S ⊆ U) (hBU : B ⊆ U) :
    ((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ B, p.1 + y = 2 * p.2).card ≤ progCount U := by
  unfold progCount
  refine card_le_card_of_injOn (fun p => (p.1, 2 * p.2 - p.1, p.2)) ?_ ?_
  · rintro ⟨x, a⟩ hp
    rw [mem_coe, mem_filter] at hp
    obtain ⟨hp, y, hy, h⟩ := hp
    obtain ⟨hx, ha⟩ := mem_product.mp hp
    simp only at h
    have e : 2 * a - x = y := by omega
    rw [mem_coe, mem_filter]
    simp only [e, mem_product]
    exact ⟨⟨hBU hx, hBU hy, hSU ha⟩, h⟩
  · rintro ⟨x, a⟩ _ ⟨x', a'⟩ _ heq
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨heq.1, heq.2.2⟩

/-! ## Seed completions of an edge -/

section Rel

variable {S : Finset ℕ} {J : ℝ}

/-- The seed points `a` with `a + w = σ` for some `w ∈ S` number at most `sumCount S σ`. -/
lemma card_filter_sum_le (σ : ℕ) :
    (S.filter fun a : ℕ => ∃ w ∈ S, (a : ℤ) + w = σ).card ≤ sumCount S σ := by
  unfold sumCount
  refine card_le_card_of_injOn (fun a => (a, σ - a)) ?_ ?_
  · intro a ha
    rw [mem_coe, mem_filter] at ha
    obtain ⟨ha, w, hw, h⟩ := ha
    have e : σ - a = w := by omega
    rw [mem_coe, mem_filter]
    simp only [e, mem_product]
    exact ⟨⟨ha, hw⟩, by omega⟩
  · intro a _ a' _ heq
    simp only [Prod.mk.injEq] at heq
    exact heq.1

/-- The seed points `a` with `a − w = x − y ≠ 0` for some `w ∈ S` number at most the
multiplicity of the difference `|x − y|`. -/
lemma card_filter_diff_le {x y : ℕ} (hxy : x ≠ y) :
    (S.filter fun a : ℕ => ∃ w ∈ S, (a : ℤ) - w = x - y).card ≤
      diffCount S (Nat.dist x y) := by
  unfold diffCount
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · -- `w = a + (y − x)`
    refine card_le_card_of_injOn (fun a => (a + (y - x), a)) ?_ ?_
    · intro a ha
      rw [mem_coe, mem_filter] at ha
      obtain ⟨ha, w, hw, h⟩ := ha
      have e : a + (y - x) = w := by omega
      rw [mem_coe, mem_filter]
      simp only [e, mem_product]
      refine ⟨⟨hw, ha⟩, ?_⟩
      unfold Nat.dist
      omega
    · intro a _ a' _ heq
      simp only [Prod.mk.injEq] at heq
      exact heq.2
  · -- `w = a − (x − y)`
    refine card_le_card_of_injOn (fun a => (a, a - (x - y))) ?_ ?_
    · intro a ha
      rw [mem_coe, mem_filter] at ha
      obtain ⟨ha, w, hw, h⟩ := ha
      have e : a - (x - y) = w := by omega
      rw [mem_coe, mem_filter]
      simp only [e, mem_product]
      refine ⟨⟨ha, hw⟩, ?_⟩
      unfold Nat.dist
      omega
    · intro a _ a' _ heq
      simp only [Prod.mk.injEq] at heq
      exact heq.1

/-- An edge `x y` (so `x ≠ y`) has at most `2J` seed completions `a`. -/
lemma card_rel_le (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J)
    (hsum : ∀ j, (sumCount S j : ℝ) ≤ J) {x y : ℕ} (hxy : x ≠ y) :
    ((S.filter fun a : ℕ => (∃ w ∈ S, (a : ℤ) + w = x + y) ∨
        ∃ w ∈ S, (a : ℤ) - w = x - y).card : ℝ) ≤ 2 * J := by
  rw [filter_or]
  have h1 := card_filter_sum_le (S := S) (x + y)
  have h2 := card_filter_diff_le (S := S) hxy
  have hd : 0 < Nat.dist x y := by unfold Nat.dist; omega
  have h3 : ((S.filter fun a : ℕ => ∃ w ∈ S, (a : ℤ) + w = x + y) ∪
      (S.filter fun a : ℕ => ∃ w ∈ S, (a : ℤ) - w = x - y)).card ≤
        sumCount S (x + y) + diffCount S (Nat.dist x y) := by
    refine (card_union_le _ _).trans (add_le_add ?_ h2)
    simpa using h1
  have h3R : (((S.filter fun a : ℕ => ∃ w ∈ S, (a : ℤ) + w = x + y) ∪
      (S.filter fun a : ℕ => ∃ w ∈ S, (a : ℤ) - w = x - y)).card : ℝ) ≤
        sumCount S (x + y) + diffCount S (Nat.dist x y) := by exact_mod_cast h3
  linarith [hsum (x + y), hdiff _ hd]

end Rel

section Classes

variable {S B : Finset ℕ} {G : SimpleGraph ℕ} {J : ℝ}

/-- Incidences `(x, a)` charged to a graph edge `x y` with `y ∈ Y`: `2J` per edge. -/
lemma card_edge_rel_le (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J)
    (hsum : ∀ j, (sumCount S j : ℝ) ≤ J) (Y : Finset ℕ) :
    (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ Y, G.Adj p.1 y ∧
        ((∃ w ∈ S, (p.2 : ℤ) + w = p.1 + y) ∨ ∃ w ∈ S, (p.2 : ℤ) - w = p.1 - y)).card : ℝ) ≤
      ((B ×ˢ Y).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).card * (2 * J) := by
  let E := (B ×ˢ Y).filter fun e : ℕ × ℕ => G.Adj e.1 e.2
  let F : ℕ × ℕ → Finset (ℕ × ℕ) := fun e =>
    (S.filter fun a : ℕ => (∃ w ∈ S, (a : ℤ) + w = e.1 + e.2) ∨
      ∃ w ∈ S, (a : ℤ) - w = e.1 - e.2).image fun a => (e.1, a)
  have hsub : ((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ Y, G.Adj p.1 y ∧
      ((∃ w ∈ S, (p.2 : ℤ) + w = p.1 + y) ∨ ∃ w ∈ S, (p.2 : ℤ) - w = p.1 - y)) ⊆
        E.biUnion F := by
    rintro ⟨x, a⟩ hp
    obtain ⟨hp, y, hy, hadj, hrel⟩ := mem_filter.mp hp
    obtain ⟨hx, ha⟩ := mem_product.mp hp
    exact mem_biUnion.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hadj⟩,
      mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hrel⟩, rfl⟩⟩
  have hc := (card_le_card hsub).trans (card_biUnion_le (s := E) (t := F))
  have hF : ∀ e ∈ E, ((F e).card : ℝ) ≤ 2 * J := by
    rintro ⟨x, y⟩ he
    have hne : x ≠ y := G.ne_of_adj (mem_filter.mp he).2
    exact (Nat.cast_le.mpr card_image_le).trans (card_rel_le hdiff hsum hne)
  calc _ ≤ ∑ e ∈ E, ((F e).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _e ∈ E, 2 * J := sum_le_sum hF
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Classes

/-! ## Edges at the outsiders -/

/-- Adjacent pairs from `X ⊆ U` into `Y ⊆ U`: at most `L` per point of `X`. -/
lemma card_adj_le {U X Y : Finset ℕ} {G : SimpleGraph ℕ} {L : ℕ} (hXU : X ⊆ U) (hYU : Y ⊆ U)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L) :
    ((X ×ˢ Y).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).card ≤ X.card * L := by
  rw [card_filter_product X Y (fun x y => G.Adj x y)]
  have h : ∀ x ∈ X, (Y.filter (G.Adj x)).card ≤ L := fun x hx =>
    (card_le_card (filter_subset_filter _ hYU)).trans (hdeg x (hXU hx))
  exact (sum_le_sum h).trans (by rw [sum_const, smul_eq_mul])

/-- Adjacency is symmetric, so the adjacent pairs of `X × Y` and `Y × X` correspond. -/
lemma card_adj_swap_le (G : SimpleGraph ℕ) (X Y : Finset ℕ) :
    ((X ×ˢ Y).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).card ≤
      ((Y ×ˢ X).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).card := by
  refine card_le_card_of_injOn Prod.swap ?_ ?_
  · rintro ⟨x, y⟩ h
    rw [mem_coe, mem_filter, mem_product] at h
    rw [mem_coe, mem_filter, mem_product]
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
  · intro p _ q _ h
    exact Prod.swap_injective h

/-! ## The core count -/

lemma final_arith96 {c t1 t2a tq t2e t3x t3a t3e t3h1 t3h2 e2 e3 P Q n b : ℕ} {L : ℕ}
    {H J : ℝ}
    (hc : c ≤ t1 + (t2a + (tq + (t2e + (t3x + (t3a + (t3e + (t3h1 + t3h2))))))))
    (b2a : t2a ≤ P) (bq : tq ≤ Q * 16) (b2e : (t2e : ℝ) ≤ t1 * (2 * J)) (b3x : t3x ≤ P)
    (b3a : t3a ≤ P) (b3e : (t3e : ℝ) ≤ e3 * (2 * J)) (b3h1 : t3h1 ≤ t1 * (2 * n))
    (b3h2 : t3h2 ≤ e2 * (2 * n)) (be1 : t1 ≤ b * L) (be2 : e2 ≤ b * L) (be3 : e3 ≤ b * L)
    (hn : (n : ℝ) ≤ H) (hJ : 0 ≤ J) :
    (c : ℝ) ≤ b * L * (1 + 4 * J + 4 * H) + 16 * Q + 3 * P := by
  have hcR : (c : ℝ) ≤ t1 + (t2a + (tq + (t2e + (t3x + (t3a + (t3e + (t3h1 + t3h2))))))) := by
    exact_mod_cast hc
  have b2aR : (t2a : ℝ) ≤ P := by exact_mod_cast b2a
  have bqR : (tq : ℝ) ≤ Q * 16 := by exact_mod_cast bq
  have b3xR : (t3x : ℝ) ≤ P := by exact_mod_cast b3x
  have b3aR : (t3a : ℝ) ≤ P := by exact_mod_cast b3a
  have b3h1R : (t3h1 : ℝ) ≤ t1 * (2 * n) := by exact_mod_cast b3h1
  have b3h2R : (t3h2 : ℝ) ≤ e2 * (2 * n) := by exact_mod_cast b3h2
  have be1R : (t1 : ℝ) ≤ b * L := by exact_mod_cast be1
  have be2R : (e2 : ℝ) ≤ b * L := by exact_mod_cast be2
  have be3R : (e3 : ℝ) ≤ b * L := by exact_mod_cast be3
  have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have p1 : (t1 : ℝ) * (2 * J) ≤ b * L * (2 * J) :=
    mul_le_mul_of_nonneg_right be1R (by linarith)
  have p2 : (e3 : ℝ) * (2 * J) ≤ b * L * (2 * J) :=
    mul_le_mul_of_nonneg_right be3R (by linarith)
  have hbL : (0 : ℝ) ≤ b * L := by positivity
  have p3 : (t1 : ℝ) * (2 * n) ≤ b * L * (2 * H) :=
    mul_le_mul be1R (by linarith) (by positivity) hbL
  have p4 : (e2 : ℝ) * (2 * n) ≤ b * L * (2 * H) :=
    mul_le_mul be2R (by linarith) (by positivity) hbL
  have e : (b : ℝ) * L * (1 + 4 * J + 4 * H) =
      b * L + b * L * (2 * J) + b * L * (2 * J) + b * L * (2 * H) + b * L * (2 * H) := by ring
  rw [e]
  linarith

/-- The charged classes are small, for seeds of multiplicity at most `J`. -/
lemma card_charged_le96 {U S B : Finset ℕ} {G : SimpleGraph ℕ} {Λ : Finset (Bool × ℤ)}
    (hSU : S ⊆ U) (hB : B ⊆ U \ S) {J H : ℝ} {n L : ℕ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L)
    (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ) (hlight : ∀ g ∉ Λ, (hits S B g).card ≤ n)
    (hn : (n : ℝ) ≤ H) :
    ((charged G U S B Λ).card : ℝ) ≤ B.card * L * (1 + 4 * J + 4 * H) +
      16 * (edgeFreeQuadruples G U).card + 3 * progCount U := by
  have hBU : B ⊆ U := fun x hx => (mem_sdiff.mp (hB hx)).1
  have hJ : 0 ≤ J := le_trans (Nat.cast_nonneg _) (hdiff 1 one_pos)
  have hc : (charged G U S B Λ).card ≤ _ := card_union_le_add (card_union_le_add
    (card_union_le_add (card_union_le_add (card_union_le_add (card_union_le_add
      (card_union_le_add (card_union_le _ _)))))))
  exact final_arith96 hc (card_doubled_seed_le hSU hBU) (card_quadPairs_le G U)
    (card_edge_rel_le (B := B) (G := G) hdiff hsum S) (card_same_outsider_le hSU hBU)
    (card_doubled_outsider_le hSU hBU) (card_edge_rel_le (B := B) (G := G) hdiff hsum B)
    (card_light_fst_le (G := G) hinv hlight) (card_light_snd_le (G := G) hlight)
    (card_adj_le hBU hSU hdeg) ((card_adj_swap_le G S B).trans (card_adj_le hBU hSU hdeg))
    (card_adj_le hBU hBU hdeg) hn hJ

/-- The core count: Gap103's `discard` with the multiplicity bound `J` in place of the Sidon
property and the degree bound `L` in place of the total edge count. -/
theorem discard_core {U S B : Finset ℕ} {G : SimpleGraph ℕ} (hSU : S ⊆ U)
    (hind : G.IsIndepSet (S : Set ℕ)) (hB : B ⊆ U \ S) {J H : ℝ} {L : ℕ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L)
    {Λ : Finset (Bool × ℤ)} (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ)
    (hlight : ∀ g ∉ Λ, ((hits S B g).card : ℝ) < H)
    (huniq : ∀ x ∈ B, ∀ g ∈ Λ, ∀ g' ∈ Λ, x ∈ hits S B g → x ∈ hits S B g' → g = g') :
    ∃ (P : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), P ⊆ B ×ˢ S ∧
      (((B ×ˢ S) \ P).card : ℝ) ≤ B.card * L * (1 + 4 * J + 4 * H) +
          16 * (edgeFreeQuadruples G U).card + 3 * progCount U ∧
      (∀ p ∈ P, ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ ((p.1 : ℤ) - p.2).natAbs) ∧
      ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
        ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
          (p'.1 : ℤ) = iso (g p.1) p.2 ∧ (p'.2 : ℤ) = iso (g p.1) p.1 := by
  have hBU : B ⊆ U := fun x hx => (mem_sdiff.mp (hB hx)).1
  have hBS : ∀ x ∈ B, x ∉ S := fun x hx => (mem_sdiff.mp (hB hx)).2
  obtain ⟨g₀, hg₀⟩ := Infinite.exists_notMem_finset Λ
  have hH : 0 < H := lt_of_le_of_lt (Nat.cast_nonneg _) (hlight g₀ hg₀)
  have hn : ((⌊H⌋₊ : ℕ) : ℝ) ≤ H := Nat.floor_le hH.le
  have hlight' : ∀ g ∉ Λ, (hits S B g).card ≤ ⌊H⌋₊ :=
    fun g hg => Nat.le_floor (hlight g hg).le
  -- the listed isometry at `x`, if there is one
  let gx : ℕ → Bool × ℤ := fun x =>
    if h : ∃ g ∈ Λ, x ∈ hits S B g then h.choose else (false, 0)
  have hgx : ∀ x ∈ B, ∀ g ∈ Λ, x ∈ hits S B g → gx x = g := by
    intro x hx g hg hxg
    have h : ∃ g ∈ Λ, x ∈ hits S B g := ⟨g, hg, hxg⟩
    simp only [gx, dif_pos h]
    exact huniq x hx _ h.choose_spec.1 g hg h.choose_spec.2 hxg
  refine ⟨(B ×ˢ S).filter (Good G S B gx), gx, filter_subset _ _, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (card_le_card (sdiff_subset_charged hSU hind hBU hBS hgx))).trans
      (card_charged_le96 hSU hB hdiff hsum hdeg hinv hlight' hn)
  · intro p hp
    exact (mem_filter.mp hp).2.1.2
  · intro p hp p' hp' hne hd
    exact (mem_filter.mp hp).2.2 p' (mem_filter.mp hp').1 hne.symm (mem_filter.mp hp').2.1 hd

lemma natAbs_sub_eq_dist (x y : ℕ) : ((x : ℤ) - y).natAbs = Nat.dist x y := by
  unfold Nat.dist
  omega

end Discard96

open Discard96 in
open scoped Classical in
/-- **The discard count of the distance-packing lemma (W3, NOTES §3 ¶2–3).** Let `S ⊆ U` be
independent in `G`, with every positive difference and every ordered sum of multiplicity at
most `J`, let `B ⊆ U \ S` and let every vertex of `U` have at most `L` neighbours in `U`. Let
`Λ` be an inverse-closed list of integer isometries such that each unlisted isometry sends
fewer than `H` points of `B` into `S`, and let every point of `B \ Z` be sent into `S` by at
most one listed isometry. Then, after discarding at most
`|Z||S| + |B|L(1 + 4J + 4H) + 16 Q₄ + 3 · progCount U` incidences of `B × S`, the surviving
distances avoid the positive differences of `S` and each occurs at most twice. -/
theorem discard96 {U S B Z : Finset ℕ} {G : SimpleGraph ℕ} (hSU : S ⊆ U)
    (hind : G.IsIndepSet (S : Set ℕ)) (hB : B ⊆ U \ S) {J H : ℝ} {L : ℕ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L)
    {Λ : Finset (Bool × ℤ)} (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ)
    (hlight : ∀ g ∉ Λ, ((hits S B g).card : ℝ) < H)
    (huniq : ∀ x ∈ B \ Z, ∀ g ∈ Λ, ∀ g' ∈ Λ, x ∈ hits S B g → x ∈ hits S B g' → g = g') :
    ∃ Good ⊆ B ×ˢ S,
      (((B ×ˢ S) \ Good).card : ℝ) ≤ Z.card * S.card + B.card * L * (1 + 4 * J + 4 * H) +
          16 * (edgeFreeQuadruples G U).card + 3 * progCount U ∧
      ∀ d, 0 < d →
        (Good.filter fun p => Nat.dist p.1 p.2 = d).card ≤
          if 0 < diffCount S d then 0 else 2 := by
  classical
  have hB' : B \ Z ⊆ U \ S := fun x hx => hB (mem_sdiff.mp hx).1
  have hlight' : ∀ g ∉ Λ, ((hits S (B \ Z) g).card : ℝ) < H := fun g hg =>
    lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (hits_mono sdiff_subset g))) (hlight g hg)
  have huniq' : ∀ x ∈ B \ Z, ∀ g ∈ Λ, ∀ g' ∈ Λ, x ∈ hits S (B \ Z) g →
      x ∈ hits S (B \ Z) g' → g = g' := fun x hx g hg g' hg' h h' =>
    huniq x hx g hg g' hg' (hits_mono sdiff_subset g h) (hits_mono sdiff_subset g' h')
  obtain ⟨P, gx, hPsub, hPcard, hPlen, hPpart⟩ :=
    discard_core hSU hind hB' hdiff hsum hdeg hinv hlight' huniq'
  refine ⟨P, hPsub.trans (product_subset_product_left sdiff_subset), ?_, ?_⟩
  · -- the discarded incidences lie in `Z × S` or are discarded from `(B \ Z) × S`
    have hsub : (B ×ˢ S) \ P ⊆ (Z ×ˢ S) ∪ (((B \ Z) ×ˢ S) \ P) := by
      rintro ⟨x, a⟩ hp
      obtain ⟨hI, hnP⟩ := mem_sdiff.mp hp
      obtain ⟨hx, ha⟩ := mem_product.mp hI
      by_cases hxZ : x ∈ Z
      · exact mem_union_left _ (mem_product.mpr ⟨hxZ, ha⟩)
      · exact mem_union_right _ (mem_sdiff.mpr
          ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hx, hxZ⟩, ha⟩, hnP⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_product] at h1
    have h1R : (((B ×ˢ S) \ P).card : ℝ) ≤ Z.card * S.card + (((B \ Z) ×ˢ S) \ P).card := by
      exact_mod_cast h1
    have hBZ : ((B \ Z).card : ℝ) ≤ B.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
    have hJ : 0 ≤ J := le_trans (Nat.cast_nonneg _) (hdiff 1 one_pos)
    obtain ⟨g₀, hg₀⟩ := Infinite.exists_notMem_finset Λ
    have hH : 0 < H := lt_of_le_of_lt (Nat.cast_nonneg _) (hlight g₀ hg₀)
    have hmono : ((B \ Z).card : ℝ) * L * (1 + 4 * J + 4 * H) ≤
        B.card * L * (1 + 4 * J + 4 * H) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBZ (Nat.cast_nonneg _))
        (by linarith)
    linarith
  · intro d hd
    split_ifs with hdS
    · -- a positive difference of `S`: no surviving incidence has this length
      rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro p hp hpd
      obtain ⟨⟨a, a'⟩, hm⟩ := card_pos.mp hdS
      obtain ⟨hm, he⟩ := mem_filter.mp hm
      obtain ⟨ha, ha'⟩ := mem_product.mp hm
      refine hPlen p hp a ha a' ha' ?_
      rw [natAbs_sub_eq_dist, natAbs_sub_eq_dist, hpd]
      simp only at he
      unfold Nat.dist
      omega
    · -- otherwise every second incidence of this length is the partner of the first
      by_contra hcon
      obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.mp (not_le.mp hcon)
      obtain ⟨hpP, hpd⟩ := mem_filter.mp hp
      obtain ⟨hqP, hqd⟩ := mem_filter.mp hq
      obtain ⟨hrP, hrd⟩ := mem_filter.mp hr
      have e1 := hPpart p hpP q hqP hpq (by rw [natAbs_sub_eq_dist, natAbs_sub_eq_dist, hpd, hqd])
      have e2 := hPpart p hpP r hrP hpr (by rw [natAbs_sub_eq_dist, natAbs_sub_eq_dist, hpd, hrd])
      apply hqr
      have h1 : q.1 = r.1 := by exact_mod_cast e1.1.trans e2.1.symm
      have h2 : q.2 = r.2 := by exact_mod_cast e1.2.trans e2.2.symm
      exact Prod.ext h1 h2

open scoped Classical in
/-- **W3 from the heavy-isometry list.** Plan.lean's `distance_packing`, with the list of
NOTES §3 ¶1 (W3a: an inverse-closed `Λ` containing every heavy isometry, and a set `Z` of at
most `8|B|²J/H²` outsiders off which listed hits are unique, at `J = multBound (√M)`) as the
hypothesis `hlist`. W1 (`rep_bounds`) gives the multiplicities, W2 (`prog_bound`) the
progressions, and `discard96` the rest. -/
theorem distance_packing_of_list {M : ℕ} {U S B : Finset ℕ} {G : SimpleGraph ℕ} {H : ℝ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M) (hS : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ))
    (hB : B ⊆ U \ S) (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ level96)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2))
    (hH : 1 ≤ H)
    (hlist : ∃ (Λ : Finset (Bool × ℤ)) (Z : Finset ℕ), (∀ g ∈ Λ, isoInv g ∈ Λ) ∧
      (∀ g ∉ Λ, ((hits S B g).card : ℝ) < H) ∧
      (Z.card : ℝ) ≤ 8 * (B.card : ℝ) ^ 2 * multBound (Real.sqrt M) / H ^ 2 ∧
      ∀ x ∈ B \ Z, ∀ g ∈ Λ, ∀ g' ∈ Λ, x ∈ hits S B g → x ∈ hits S B g' → g = g') :
    ∃ Good ⊆ B ×ˢ S,
      (((B ×ˢ S) \ Good).card : ℝ) ≤
          8 * (B.card : ℝ) ^ 2 * multBound (Real.sqrt M) * S.card / H ^ 2 +
          B.card * level96 * (1 + 300 * multBound (Real.sqrt M) + 8 * H) +
          48 * progBound (Real.sqrt M) + 100 * quadBound (Real.sqrt M) ∧
      ∀ d, 0 < d →
        (Good.filter fun p => Nat.dist p.1 p.2 = d).card ≤
          if 0 < diffCount S d then 0 else 2 := by
  obtain ⟨Λ, Z, hinv, hlight, hZ, huniq⟩ := hlist
  obtain ⟨-, hdiff, hsum⟩ := rep_bounds hm hU hn hS hind hquads
  obtain ⟨Good, hGsub, hcard, hlen⟩ :=
    discard96 hS hind hB hdiff hsum hdeg hinv hlight huniq
  refine ⟨Good, hGsub, le_trans hcard ?_, hlen⟩
  have hprog := prog_bound hm hU hn hdeg hquads
  set J := multBound (Real.sqrt M) with hJdef
  set L : ℝ := (level96 : ℝ) with hLdef
  have hJ : 0 ≤ J := le_trans (Nat.cast_nonneg _) (hdiff 1 one_pos)
  have hL : L = 2 ^ 46 := by simp [hLdef, level96]; norm_num
  have hm0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  -- the outsiders in `Z`
  have hA : (Z.card : ℝ) * S.card ≤ 8 * (B.card : ℝ) ^ 2 * J * S.card / H ^ 2 := by
    have := mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg S.card)
    calc (Z.card : ℝ) * S.card ≤ 8 * (B.card : ℝ) ^ 2 * J / H ^ 2 * S.card := this
      _ = _ := by ring
  -- the edge terms
  have hBt : (B.card : ℝ) * L * (1 + 4 * J + 4 * H) ≤ B.card * L * (1 + 300 * J + 8 * H) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- progressions
  have hP0 : 0 ≤ progBound (Real.sqrt M) := le_trans (Nat.cast_nonneg _) hprog
  -- edge-free quadruples
  have hQ : 16 * ((edgeFreeQuadruples G U).card : ℝ) ≤ 100 * quadBound (Real.sqrt M) := by
    have hW : (0 : ℝ) ≤ width := by norm_num [width]
    have hcube : L ^ 3 + 8 * L ^ 2 ≤ 2 * L ^ 3 := by rw [hL]; norm_num
    have hq0 : 0 ≤ width * Real.sqrt M * L ^ 3 := by positivity
    have h2 : width * Real.sqrt M * (L ^ 3 + 8 * L ^ 2) ≤ width * Real.sqrt M * (2 * L ^ 3) :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    have e : quadBound (Real.sqrt M) = width * Real.sqrt M * L ^ 3 := by
      simp [quadBound, hLdef]
    rw [e]
    linarith
  linarith

open scoped Classical in
/-- **W3.** The distance packing lemma (7) of `upper-deletion-sharper/NOTES.md` §3, as stated
in Plan.lean. Two distinct integer isometries have at most `J = multBound (√M)` common hits
(`card_hits_inter_le_multBound`, from W1); W3a (`packed_heavy_list_of_common_hits`) turns this
and `2|B|J ≤ H²` into the heavy-isometry list, and `distance_packing_of_list` does the rest. -/
theorem distance_packing {M : ℕ} {U S B : Finset ℕ} {G : SimpleGraph ℕ} {H : ℝ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M) (hS : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ))
    (hB : B ⊆ U \ S) (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ level96)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2))
    (hH : 1 ≤ H) (hBJ : 2 * (B.card : ℝ) * multBound (Real.sqrt M) ≤ H ^ 2) :
    ∃ Good ⊆ B ×ˢ S,
      (((B ×ˢ S) \ Good).card : ℝ) ≤
          8 * (B.card : ℝ) ^ 2 * multBound (Real.sqrt M) * S.card / H ^ 2 +
          B.card * level96 * (1 + 300 * multBound (Real.sqrt M) + 8 * H) +
          48 * progBound (Real.sqrt M) + 100 * quadBound (Real.sqrt M) ∧
      ∀ d, 0 < d →
        (Good.filter fun p => Nat.dist p.1 p.2 = d).card ≤ if 0 < diffCount S d then 0 else 2 := by
  obtain ⟨Λ, Z, -, hZ, -, hinv, hlight, huniq⟩ := packed_heavy_list_of_common_hits
    (S := S) (B := B) (fun g k hne => card_hits_inter_le_multBound hm hU hn hS hind hquads hne)
    hH hBJ
  exact distance_packing_of_list hm hU hn hS hind hB hdeg hquads hH ⟨Λ, Z, hinv, hlight, hZ, huniq⟩

end ErdosSwarm.Erdos530Gap96
