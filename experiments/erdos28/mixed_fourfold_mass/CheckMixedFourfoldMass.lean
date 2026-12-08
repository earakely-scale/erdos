import ErdosSwarm

/-! Mixed-sumset bounds and fourfold square mass through the root import. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter
open scoped Pointwise

example (A B : Set ℕ) (N : ℕ) :
    prefixCount (A + B) N ≤ prefixCount A N * prefixCount B N :=
  prefixCount_add_le_mul A B N

example (A : Set ℕ) {α : ℝ}
    (h : ∀ᶠ N : ℕ in atTop, α * N ≤ (prefixCount A N : ℝ) ^ 2)
    (m : ℕ) (hm : 10 < ((m : ℝ) + 1) * α) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / (4 * 4 ^ m) ≤ (fourfoldSquareMass A X : ℝ) :=
  eventually_le_fourfoldSquareMass_of_prefixCount_sq A h m hm

example (A B : Set ℕ) {d K : ℝ} (hd : 0 ≤ d) (hdens : d < (A + B).lowerDensity)
    (hK : 0 < K) (hthin : ∀ᶠ N : ℕ in atTop, (prefixCount B N : ℝ) ^ 2 ≤ K * N) :
    ∀ᶠ N : ℕ in atTop, d ^ 2 / K * N ≤ (prefixCount A N : ℝ) ^ 2 :=
  eventually_mul_le_prefixCount_sq_of_add A B hd hdens hK hthin

example (A B : Set ℕ) {M : ℕ}
    (h : 0 < (A + B).lowerDensity) (hcap : ∀ s, sumRep B s ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * X ≤ (fourfoldSquareMass A X : ℝ) :=
  exists_pos_eventually_le_fourfoldSquareMass_of_add A B h hcap

example (A B : Set ℕ) : prefixCount (A + B) 0 = 0 ∧ prefixCount A 0 * prefixCount B 0 = 0 := by
  simp [prefixCount]

-- At cutoff 4 the two pairs (0,2) and (1,1) witness the same sum.
example :
    let S : Finset ℕ := {0, 1}
    let T : Finset ℕ := {1, 2}
    prefixCount ((S : Set ℕ) + (T : Set ℕ)) 4 = 3 ∧
      prefixCount (S : Set ℕ) 4 * prefixCount (T : Set ℕ) 4 = 4 := by
  dsimp only
  have count (U : Finset ℕ) : prefixCount (U : Set ℕ) 4 = (U.filter (· < 4)).card := by
    rw [prefixCount, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [← Finset.coe_add, count, count, count]
  decide

-- With d = 1/2 and M = 2 the squared-prefix coefficient is 1/16.
example (A B : Set ℕ) (hd : 1 / 2 < (A + B).lowerDensity) (hcap : ∀ s, sumRep B s ≤ 2) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / (4 * 4 ^ 160) ≤ (fourfoldSquareMass A X : ℝ) :=
  eventually_le_fourfoldSquareMass_of_add_of_sumRep_le A B (by norm_num) hd
    (by decide) hcap 160 (by norm_num)

example (A : Set ℕ) {M : ℕ} (h : 0 < (A + A).lowerDensity) (hcap : ∀ s, sumRep A s ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * X ≤ (fourfoldSquareMass A X : ℝ) :=
  exists_pos_eventually_le_fourfoldSquareMass_of_add A A h hcap

private theorem singleton_zero_cap (s : ℕ) : sumRep ({0} : Set ℕ) s ≤ 1 := by
  rw [sumRep_def, Finset.card_le_one]
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab'
  simp only [Finset.mem_filter, Set.mem_singleton_iff] at hab hab'
  exact Prod.ext (hab.2.1.trans hab'.2.1.symm) (hab.2.2.trans hab'.2.2.symm)

-- With A = ℕ and B = {0}, the mixed sumset is all of ℕ and B has cap 1.
example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    c * X ≤ (fourfoldSquareMass Set.univ X : ℝ) := by
  apply exists_pos_eventually_le_fourfoldSquareMass_of_add Set.univ ({0} : Set ℕ) (M := 1)
  · have h : (Set.univ : Set ℕ).lowerDensity = 1 := Set.HasDensity.univ_nat_hasDensity_one.liminf_eq
    rw [Set.singleton_zero, add_zero, h]
    exact zero_lt_one
  · exact singleton_zero_cap

-- The other summand has zero fourfold square mass at every cutoff.
example (N : ℕ) : fourfoldSquareMass ({0} : Set ℕ) N = 0 := by
  unfold fourfoldSquareMass
  apply Finset.sum_eq_zero
  intro s hs
  have hfour := (Finset.mem_filter.mp hs).2
  have hcap := singleton_zero_cap s
  omega

#print axioms prefixCount_add_le_mul
#print axioms eventually_mul_le_prefixCount_of_lt_lowerDensity
#print axioms eventually_le_fourfoldSquareMass_of_prefixCount_sq
#print axioms eventually_mul_le_prefixCount_sq_of_add
#print axioms eventually_le_fourfoldSquareMass_of_add_of_sumRep_le
#print axioms exists_pos_eventually_le_fourfoldSquareMass_of_add
