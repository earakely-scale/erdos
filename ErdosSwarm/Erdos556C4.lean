import Mathlib
import FormalConjectures.ErdosProblems.«556»

/-!
# Erdős #556 for `n = 4`: `R(C₄; 3) ≤ 13`

The `n = 4` instance of Formal Conjectures' `Erdos556.erdos_556`, i.e.
`multicolourRamsey (cycleGraph 4) 3 ≤ 4 * 4 - 3`, by counting (no SAT certificate).

Suppose the edges of `K₁₃` are coloured with three colours and no colour class contains a
`C₄`. Then two distinct vertices have at most one common neighbour in each colour, so for each
colour `i`, `∑_v d_i(v) (d_i(v) - 1) ≤ 13 · 12` (count ordered pairs of distinct neighbours of
`v`). Summed over the three colours this is at most `468`. On the other hand
`d_0(v) + d_1(v) + d_2(v) = 12` for every `v`, which forces `∑_i d_i(v) (d_i(v) - 1) ≥ 36`, with
equality only at `d_i(v) = 4`; summed over the 13 vertices this is at least `468`. So equality
holds throughout: every colour class is `4`-regular and any two distinct vertices have exactly
one common neighbour in it. Then each colour class is locally linear (each edge lies in exactly
one triangle), so `3` divides its number of edges (`LocallyLinear.card_edgeFinset`), but it has
`13 · 4 / 2 = 26` edges.

The bound is classical, and weaker than what is known: the true value is `R(C₄; 3) = 11`, as
recorded in Radziszowski's dynamic survey DS1 (cited in Formal Conjectures' `556.lean`). The
bound `13 = 4 · 4 - 3` is what `erdos_556` asks for at `n = 4`.

Status: a Lean-checked instance (`n = 4`) of the open `Erdos556.erdos_556` (all `n ≥ 4`),
unconditional; no new mathematics is claimed.
-/

namespace ErdosSwarm.Erdos556

open SimpleGraph Finset

section General

variable {V : Type*}

/-- Two distinct common neighbours `a, b` of distinct vertices `u, w` give a copy of `C₄`,
namely `u a w b`. -/
theorem cycle4_le_of_common {G : SimpleGraph V} {u w a b : V} (huw : u ≠ w) (hab : a ≠ b)
    (hua : G.Adj u a) (hwa : G.Adj w a) (hub : G.Adj u b) (hwb : G.Adj w b) :
    cycleGraph 4 ⊑ G := by
  have hau := hua.ne
  have haw := hwa.ne
  have hbu := hub.ne
  have hbw := hwb.ne
  refine ⟨⟨⟨![u, a, w, b], ?_⟩, ?_⟩⟩
  · intro x y hxy
    fin_cases x <;> fin_cases y <;>
      first
        | exact absurd hxy (by decide)
        | simp [hua, hwa, hub, hwb, hua.symm, hwa.symm, hub.symm, hwb.symm]
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]

variable [Fintype V] [DecidableEq V]

/-- The common neighbours of `u` and `w` in `G`. -/
def common (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) : Finset V :=
  univ.filter fun x => G.Adj u x ∧ G.Adj w x

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Without a copy of `C₄`, two distinct vertices have at most one common neighbour. -/
theorem card_common_le_one (h : ¬ cycleGraph 4 ⊑ G) {u w : V} (huw : u ≠ w) :
    #(common G u w) ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  simp only [common, mem_filter, mem_univ, true_and] at ha hb
  exact h (cycle4_le_of_common huw hab ha.1 ha.2 hb.1 hb.2)

omit [DecidableEq V] in
/-- Double counting of paths `a v b` with `a ≠ b`: `∑_v d(v) (d(v) - 1)` is the sum over ordered
pairs of distinct vertices of their number of common neighbours. -/
theorem sum_degree_mul_pred :
    ∑ v, G.degree v * (G.degree v - 1) =
      ∑ p ∈ (univ : Finset V).offDiag, #(common G p.1 p.2) := by
  have h1 : ∀ v, G.degree v * (G.degree v - 1) =
      ∑ p ∈ (univ : Finset V).offDiag, if G.Adj p.1 v ∧ G.Adj p.2 v then 1 else 0 := by
    intro v
    rw [← Finset.card_filter, ← card_neighborFinset_eq_degree, Nat.mul_sub_one,
      ← Finset.offDiag_card]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_offDiag, mem_neighborFinset, mem_filter, mem_univ, true_and, adj_comm]
    tauto
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.card_filter]
  rfl

/-- The third vertex of a triangle through two given vertices. -/
theorem exists_third {s : Finset V} (hs : G.IsNClique 3 s) {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≠ y) : ∃ z, z ∈ common G x y ∧ s = {x, y, z} := by
  have hcard : 1 < #(s.erase x) := by
    rw [Finset.card_erase_of_mem hx, hs.card_eq]; norm_num
  obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne hcard y
  have hzx : z ≠ x := Finset.ne_of_mem_erase hz
  have hzs : z ∈ s := Finset.mem_of_mem_erase hz
  refine ⟨z, ?_, ?_⟩
  · simp only [common, mem_filter, mem_univ, true_and]
    exact ⟨hs.1 hx hzs hzx.symm, hs.1 hy hzs hzy.symm⟩
  · refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · rw [hs.card_eq, Finset.card_eq_three.mpr ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩]

/-- If distinct vertices have at most one common neighbour and adjacent ones at least one, every
edge lies in exactly one triangle. -/
theorem locallyLinear_of_common (h1 : ∀ u w, u ≠ w → #(common G u w) ≤ 1)
    (h2 : ∀ u w, G.Adj u w → 1 ≤ #(common G u w)) : G.LocallyLinear := by
  refine ⟨?_, ?_⟩
  · intro s hs t ht hst x hx y hy
    by_contra hxy
    rw [mem_cliqueSet_iff] at hs ht
    obtain ⟨z, hz, rfl⟩ := exists_third hs hx.1 hy.1 hxy
    obtain ⟨z', hz', rfl⟩ := exists_third ht hx.2 hy.2 hxy
    exact hst (by rw [Finset.card_le_one.mp (h1 x y hxy) z hz z' hz'])
  · intro x y hxy
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (h2 x y hxy)
    simp only [common, mem_filter, mem_univ, true_and] at hz
    exact ⟨{x, y, z}, is3Clique_triple_iff.mpr ⟨hxy, hz.1, hz.2⟩, by simp, by simp⟩

end General

/-- Three naturals with sum `12` have `∑ d (d - 1) ≥ 36`, with equality only at `(4, 4, 4)`. -/
theorem key_three_aux : ∀ a, a ≤ 12 → ∀ b, b ≤ 12 → a + b ≤ 12 →
    36 ≤ a * (a - 1) + b * (b - 1) + (12 - a - b) * (12 - a - b - 1) ∧
    (a * (a - 1) + b * (b - 1) + (12 - a - b) * (12 - a - b - 1) = 36 → a = 4 ∧ b = 4) := by
  decide

theorem key_three (d : Fin 3 → ℕ) (h : ∑ i, d i = 12) :
    36 ≤ ∑ i, d i * (d i - 1) ∧ (∑ i, d i * (d i - 1) = 36 → ∀ i, d i = 4) := by
  rw [Fin.sum_univ_three] at h ⊢
  have hc : d 2 = 12 - d 0 - d 1 := by omega
  obtain ⟨h36, heq⟩ := key_three_aux (d 0) (by omega) (d 1) (by omega) (by omega)
  rw [hc]
  refine ⟨h36, fun he => ?_⟩
  obtain ⟨h0, h1⟩ := heq he
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · simp only [Fin.reduceFinMk, Fin.isValue]; omega

/-- No `3`-colouring of the edges of `K₁₃` avoids a monochromatic `C₄`. -/
theorem no_colouring_of_K13 (c : Fin 3 → SimpleGraph (Fin 13))
    (hc : (⊤ : SimpleGraph (Fin 13)).IsEdgeColouring c) (hno : ∀ i, ¬ cycleGraph 4 ⊑ c i) :
    False := by
  classical
  set S : Finset (Fin 13 × Fin 13) := (univ : Finset (Fin 13)).offDiag with hS
  have hScard : #S = 156 := by rw [hS, Finset.offDiag_card]; simp
  -- every pair of distinct vertices is joined in exactly one colour
  have hdeg : ∀ v, ∑ i, (c i).degree v = 12 := by
    intro v
    have hone : ∀ u, ∑ i, (if (c i).Adj v u then 1 else 0) = if u = v then 0 else 1 := by
      intro u
      by_cases huv : u = v
      · subst huv; simp
      · rw [if_neg huv, ← Finset.card_filter, Finset.card_eq_one]
        have htop : (⊤ : SimpleGraph (Fin 13)).Adj v u := Ne.symm huv
        rw [hc.1, iSup_adj] at htop
        obtain ⟨i, hi⟩ := htop
        refine ⟨i, ?_⟩
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun hj => ?_, fun hj => hj ▸ hi⟩
        by_contra hji
        exact (hc.2 j i hji).le_bot ⟨hj, hi⟩
    have hdi : ∀ i, (c i).degree v = ∑ u, if (c i).Adj v u then 1 else 0 := by
      intro i
      rw [← card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1
      ext u
      simp
    simp_rw [hdi]
    rw [Finset.sum_comm]
    simp_rw [hone]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.filter_not, Finset.card_sdiff]
    simp [Finset.filter_eq']
  have hvert := fun v => key_three (fun i => (c i).degree v) (hdeg v)
  -- the pair count in each colour
  have hF : ∀ i, ∀ p ∈ S, #(common (c i) p.1 p.2) ≤ 1 := fun i p hp =>
    card_common_le_one (hno i) (mem_offDiag.mp hp).2.2
  have hup : ∀ i, ∑ p ∈ S, #(common (c i) p.1 p.2) ≤ ∑ p ∈ S, 1 :=
    fun i => Finset.sum_le_sum (hF i)
  have hlow : ∑ v : Fin 13, (36 : ℕ) ≤ ∑ v, ∑ i, (c i).degree v * ((c i).degree v - 1) :=
    Finset.sum_le_sum fun v _ => (hvert v).1
  have hswap : ∑ v, ∑ i, (c i).degree v * ((c i).degree v - 1) =
      ∑ i, ∑ p ∈ S, #(common (c i) p.1 p.2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_degree_mul_pred
  have htot : ∑ i, ∑ p ∈ S, #(common (c i) p.1 p.2) ≤ ∑ i : Fin 3, ∑ p ∈ S, 1 :=
    Finset.sum_le_sum fun i _ => hup i
  have h468 : ∑ i : Fin 3, ∑ p ∈ S, 1 = ∑ v : Fin 13, (36 : ℕ) := by
    simp [hScard]
  -- equality throughout
  have hEq1 : ∑ v : Fin 13, (36 : ℕ) = ∑ v, ∑ i, (c i).degree v * ((c i).degree v - 1) := by
    omega
  have hreg : ∀ v i, (c i).degree v = 4 := by
    intro v i
    have := (Finset.sum_eq_sum_iff_of_le fun v _ => (hvert v).1).mp hEq1 v (mem_univ v)
    exact (hvert v).2 this.symm i
  have hEq2 : ∑ i, ∑ p ∈ S, #(common (c i) p.1 p.2) = ∑ i : Fin 3, ∑ p ∈ S, 1 := by omega
  have hone : ∀ i, ∀ p ∈ S, #(common (c i) p.1 p.2) = 1 := by
    intro i p hp
    have hi := (Finset.sum_eq_sum_iff_of_le fun i _ => hup i).mp hEq2 i (mem_univ i)
    exact (Finset.sum_eq_sum_iff_of_le (hF i)).mp hi p hp
  -- colour 0 is locally linear with 26 edges
  have hll : (c 0).LocallyLinear := by
    refine locallyLinear_of_common (fun u w huw => hF 0 (u, w) ?_) fun u w huw => ?_
    · simp [hS, huw]
    · rw [hone 0 (u, w) (by simp [hS, huw.ne])]
  have hsum := (c 0).sum_degrees_eq_twice_card_edges
  have h3 := hll.card_edgeFinset
  simp only [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- **Erdős #556 at `n = 4`**: every `3`-colouring of the edges of `K₁₃` has a monochromatic
`C₄`, i.e. `R(C₄; 3) ≤ 13 = 4 · 4 - 3`. A Lean-checked instance of `Erdos556.erdos_556`; the
bound is classical (the true value is `R(C₄; 3) = 11`). -/
theorem erdos_556_four : type_of% (Erdos556.erdos_556 4 le_rfl) := by
  apply Nat.sInf_le
  intro c hc
  by_contra hno
  exact no_colouring_of_K13 c hc fun i hi => hno ⟨i, hi⟩

end ErdosSwarm.Erdos556
