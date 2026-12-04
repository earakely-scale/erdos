import ErdosSwarm.Erdos627RamseyThreshold

/-!
# A finite Ramsey bound for the chromatic-to-clique ratio

Let `P(n)` be the least product `a*b` for which `n < R(a+1,b+1)`. It is also the
least product of the clique and independence numbers of a graph on `n` vertices.
For the maximum chromatic-to-clique ratio `f(n)` of Erdős problem 627 we prove
`n / P(n) ≤ f(n) ≤ n / P(m) + m` for every positive cutoff `m`.
-/

namespace ErdosSwarm.Erdos627

open SimpleGraph
open _root_.Erdos627 (maxChromaticCliqueRatio)

/-- The least product of two indices whose shifted Ramsey number exceeds `n`. -/
noncomputable def ramseyProduct (n : ℕ) : ℕ :=
  sInf {p : ℕ | ∃ a b : ℕ, n < classicalRamsey (a + 1) (b + 1) ∧ p = a * b}

/-- Each pair whose shifted Ramsey number exceeds `n` bounds the minimum. -/
theorem ramseyProduct_le_mul {n a b : ℕ} (h : n < classicalRamsey (a + 1) (b + 1)) :
    ramseyProduct n ≤ a * b := by
  apply Nat.sInf_le
  exact ⟨a, b, h, rfl⟩

private theorem card_lt_ramsey_cliqueNum_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V < classicalRamsey (G.cliqueNum + 1) (G.indepNum + 1) := by
  by_contra! h
  rcases cliqueNum_or_indepNum_of_classicalRamsey_le_card G h with h | h <;> omega

/-- The minimum is bounded by the clique number times the independence number on any
finite vertex type. -/
theorem ramseyProduct_le_cliqueNum_mul_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ramseyProduct (Fintype.card V) ≤ G.cliqueNum * G.indepNum :=
  ramseyProduct_le_mul (card_lt_ramsey_cliqueNum_indepNum G)

/-- A pair of Ramsey indices attains the minimum, including when `n = 0`. -/
theorem ramseyProduct_attained (n : ℕ) :
    ∃ a b : ℕ, n < classicalRamsey (a + 1) (b + 1) ∧ ramseyProduct n = a * b := by
  let G : SimpleGraph (Fin n) := ⊥
  have h := card_lt_ramsey_cliqueNum_indepNum G
  rw [Fintype.card_fin] at h
  exact Nat.sInf_mem (s := {p : ℕ | ∃ a b : ℕ, n < classicalRamsey (a + 1) (b + 1) ∧ p = a * b})
    ⟨_, _, _, h, rfl⟩

/-- The Ramsey minimum equals the smallest clique-independence product on `Fin n`. -/
theorem isLeast_cliqueNum_mul_indepNum (n : ℕ) :
    IsLeast (Set.range fun G : SimpleGraph (Fin n) => G.cliqueNum * G.indepNum)
      (ramseyProduct n) := by
  have hlower (G : SimpleGraph (Fin n)) : ramseyProduct n ≤ G.cliqueNum * G.indepNum := by
    simpa only [Fintype.card_fin] using ramseyProduct_le_cliqueNum_mul_indepNum G
  refine ⟨?_, by rintro _ ⟨G, rfl⟩; exact hlower G⟩
  obtain ⟨a, b, hR, hp⟩ := ramseyProduct_attained n
  have h := mt (classicalRamsey_le_iff (a + 1) (b + 1) n).2 (not_le.mpr hR)
  simp only [not_forall, not_or, not_le, Nat.lt_succ_iff] at h
  obtain ⟨G, hω, hα⟩ := h
  exact ⟨G, le_antisymm ((Nat.mul_le_mul hω hα).trans_eq hp.symm) (hlower G)⟩

theorem ramseyProduct_mono : Monotone ramseyProduct := by
  intro m n hmn
  obtain ⟨a, b, hR, hp⟩ := ramseyProduct_attained n
  exact (ramseyProduct_le_mul (hmn.trans_lt hR)).trans_eq hp.symm

theorem ramseyProduct_pos {n : ℕ} (hn : 0 < n) : 0 < ramseyProduct n := by
  obtain ⟨G, hG⟩ := (isLeast_cliqueNum_mul_indepNum n).1
  have hcl (H : SimpleGraph (Fin n)) : 0 < H.cliqueNum := by
    let v : Fin n := ⟨0, hn⟩
    have h : H.IsClique (↑({v} : Finset (Fin n)) : Set (Fin n)) := by simp
    have h1 : 1 ≤ H.cliqueNum := by simpa only [Finset.card_singleton] using h.card_le_cliqueNum
    omega
  rw [← hG]
  exact Nat.mul_pos (hcl G) (by simpa only [cliqueNum_compl] using hcl Gᶜ)

/-- The edgeless graph bounds the minimum by the number of vertices. -/
theorem ramseyProduct_le_self (n : ℕ) : ramseyProduct n ≤ n := by
  let G : SimpleGraph (Fin n) := ⊥
  have hω : G.cliqueNum ≤ 1 := by
    by_contra! h
    exact (not_cliqueFree_iff_le_cliqueNum G 2).mpr (by omega) (cliqueFree_bot le_rfl)
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hα : G.indepNum ≤ n := by
    rw [← hs.card_eq]
    simpa using Finset.card_le_univ s
  simpa only [Fintype.card_fin, one_mul] using
    (ramseyProduct_le_cliqueNum_mul_indepNum G).trans (Nat.mul_le_mul hω hα)

@[simp] theorem ramseyProduct_zero : ramseyProduct 0 = 0 :=
  Nat.eq_zero_of_le_zero (ramseyProduct_le_self 0)

@[simp] theorem ramseyProduct_one : ramseyProduct 1 = 1 :=
  (ramseyProduct_le_self 1).antisymm (Nat.succ_le_of_lt (ramseyProduct_pos (by decide)))

/-- A graph attaining the minimum gives a lower bound for the maximum ratio. -/
theorem div_ramseyProduct_le_maxChromaticCliqueRatio (n : ℕ) :
    (n : ℝ) / ramseyProduct n ≤ maxChromaticCliqueRatio n := by
  obtain ⟨a, b, hR, hp⟩ := ramseyProduct_attained n
  rw [hp, Nat.cast_mul]
  exact div_mul_le_maxChromaticCliqueRatio_of_lt_classicalRamsey hR

/-- Greedily color independent sets while at least `m` vertices remain. The clique number
times each removed set's size can be taken at least `ramseyProduct m`. -/
theorem maxChromaticCliqueRatio_le_div_ramseyProduct_add (n m : ℕ) (hm : 0 < m) :
    maxChromaticCliqueRatio n ≤ (n : ℝ) / ramseyProduct m + m := by
  classical
  have hp := ramseyProduct_pos hm
  refine maxChromaticCliqueRatio_le_of_induced_indepNum (by positivity) fun G hk => ?_
  let t := ramseyProduct m ⌈/⌉ G.cliqueNum
  have hprod : ramseyProduct m ≤ G.cliqueNum * t := (ceilDiv_le_iff_le_mul hk).mp le_rfl
  have ht : 0 < t := Nat.pos_of_mul_pos_left (hp.trans_le hprod)
  refine ⟨t, m, ht, ?_, ?_⟩
  · intro s hs
    apply (ceilDiv_le_iff_le_mul hk).mpr
    have hsub := ramseyProduct_le_cliqueNum_mul_indepNum (G.induce (s : Set (Fin n)))
    have hcard : m ≤ Fintype.card s := by rwa [Fintype.card_coe]
    exact ((ramseyProduct_mono hcard).trans hsub).trans
      (Nat.mul_le_mul_right _ (G.cliqueNum_induce_le _))
  · have hquot : n / t * ramseyProduct m ≤ n * G.cliqueNum := calc
      _ ≤ n / t * (G.cliqueNum * t) := Nat.mul_le_mul_left _ hprod
      _ = (n / t * t) * G.cliqueNum := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self n t)
    rw [Nat.cast_add, add_mul, div_mul_eq_mul_div]
    apply add_le_add
    · exact (le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr (by exact_mod_cast hquot)
    · exact_mod_cast Nat.le_mul_of_pos_right m hk

/-- If the clique number or the independence number is one, the other counts all
vertices. If both are at least two, their product is at least four. -/
private theorem ramseyProduct_succ_eq_self_of_le_four {n : ℕ} (hn : n + 1 ≤ 4) :
    ramseyProduct (n + 1) = n + 1 := by
  apply (ramseyProduct_le_self _).antisymm
  obtain ⟨G, hG⟩ := (isLeast_cliqueNum_mul_indepNum (n + 1)).1
  have hpos := ramseyProduct_pos (Nat.zero_lt_succ n)
  rw [← hG] at hpos ⊢
  have hsmall (H : SimpleGraph (Fin (n + 1))) (hH : H.cliqueNum ≤ 1) : n + 1 ≤ H.indepNum :=
    indepNum_ge_of_cliqueNum_le H hH (by simp [Nat.add_comm])
  by_cases hω : G.cliqueNum ≤ 1
  · exact (hsmall G hω).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hpos))
  by_cases hα : G.indepNum ≤ 1
  · have hcl : n + 1 ≤ G.cliqueNum := by
      simpa only [indepNum_compl] using hsmall Gᶜ (by simpa only [cliqueNum_compl] using hα)
    exact hcl.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hpos))
  exact hn.trans (Nat.mul_le_mul (by omega : 2 ≤ G.cliqueNum) (by omega : 2 ≤ G.indepNum))

@[simp] theorem ramseyProduct_two : ramseyProduct 2 = 2 :=
  ramseyProduct_succ_eq_self_of_le_four (n := 1) (by decide)

@[simp] theorem ramseyProduct_three : ramseyProduct 3 = 3 :=
  ramseyProduct_succ_eq_self_of_le_four (n := 2) (by decide)

end ErdosSwarm.Erdos627
