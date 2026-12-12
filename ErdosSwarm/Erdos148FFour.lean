import FormalConjectures.ErdosProblems.«148»
import ErdosSwarm.Erdos148FourTerms

/-!
# Erdős #148: `F 4 = 6`

FC `Erdos148.F_first_values` (category `test`) lists `F 1, …, F 8`; FC proves `F 1`, `F 2` and
`F 3`. This module proves `F 4 = 6` for FC's `F`.

FC's set of `4`-element sets is the set of the six sets `{2,3,7,42}`, `{2,3,8,24}`, `{2,3,9,18}`,
`{2,3,10,15}`, `{2,4,5,20}`, `{2,4,6,12}`. For `⊆`, list `S` in increasing order as
`x < y < z < w` with `S.orderEmbOfFin`, clear the denominators of `1/x + 1/y + 1/z + 1/w = 1` and
apply `tuple_cases`. For `⊇`, each of the six sets is checked directly.
-/

namespace ErdosSwarm.Erdos148

/-- The six `4`-element sets of positive integers whose reciprocals sum to `1`. -/
def fourTermSets : Finset (Finset ℕ) :=
  {{2, 3, 7, 42}, {2, 3, 8, 24}, {2, 3, 9, 18}, {2, 3, 10, 15}, {2, 4, 5, 20}, {2, 4, 6, 12}}

/-- FC's set of `4`-element unit-fraction representations of `1` is `fourTermSets`. -/
theorem fourTerm_set_eq :
    {S : Finset ℕ | S.card = 4 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} = ↑fourTermSets := by
  ext S
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨hS, h0, hsum⟩
    set f := S.orderEmbOfFin hS with hf
    have hmem : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem hS i
    have hSeq : S = {f 0, f 1, f 2, f 3} := by
      ext n
      have hr := S.range_orderEmbOfFin hS
      constructor
      · intro hn
        have : n ∈ Set.range f := by rw [hf, hr]; exact hn
        obtain ⟨i, rfl⟩ := this
        fin_cases i <;> simp
      · intro hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> exact hmem _
    have h01 : f 0 < f 1 := f.strictMono (by decide)
    have h12 : f 1 < f 2 := f.strictMono (by decide)
    have h23 : f 2 < f 3 := f.strictMono (by decide)
    have hx : 0 < f 0 := by
      rcases Nat.eq_zero_or_pos (f 0) with h | h
      · exact absurd (h ▸ hmem 0) h0
      · exact h
    have hsum' : (1 : ℚ) / f 0 + 1 / f 1 + 1 / f 2 + 1 / f 3 = 1 := by
      have hne : ∀ a b c : ℕ, a ≠ b → a ≠ c → a ∉ ({b, c} : Finset ℕ) := by
        intro a b c hb hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hb, hc⟩
      rw [hSeq, Finset.sum_insert, Finset.sum_insert (hne _ _ _ (by omega) (by omega)),
        Finset.sum_pair (by omega)] at hsum
      · linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        omega
    generalize f 0 = x, f 1 = y, f 2 = z, f 3 = w at hSeq h01 h12 h23 hx hsum'
    have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
    have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast (by omega : z ≠ 0)
    have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast (by omega : w ≠ 0)
    have e : y * z * w + x * z * w + x * y * w + x * y * z = x * y * z * w := by
      have : (y * z * w + x * z * w + x * y * w + x * y * z : ℚ) = x * y * z * w := by
        field_simp at hsum'
        linear_combination hsum'
      exact_mod_cast this
    subst hSeq
    rcases tuple_cases hx h01 h12 h23 e with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  · intro hS
    simp only [fourTermSets, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, by decide, ?_⟩ <;> norm_num [Finset.sum_insert]

/-- `F 4 = 6`: there are exactly six `4`-element sets of positive integers whose reciprocals
sum to `1`. -/
theorem F_four : Erdos148.F 4 = 6 := by
  rw [Erdos148.F, fourTerm_set_eq, Set.ncard_coe_finset]
  decide

end ErdosSwarm.Erdos148
