import ErdosSwarm.Erdos627RamseyThreshold
import ErdosSwarm.Erdos667Monotone

/-!
# The finite Ramsey threshold for Erdős problem 667

Requiring an edge in every set of `p` vertices means that the independence number is below `p`.
The Ramsey characterization from problem 627 then gives
`m ≤ H p 1 n ↔ m ≤ n ∧ classicalRamsey m p ≤ n`. For `p ≥ 2`, testing the Ramsey condition
on the complete graph gives `m ≤ n`.
-/

namespace ErdosSwarm.Erdos667

open SimpleGraph _root_.Erdos667

private theorem induce_eq_bot_iff_isIndepSet {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G.induce S = ⊥ ↔ G.IsIndepSet S := by
  rw [eq_bot_iff_forall_not_adj]
  constructor
  · intro h a ha b hb _
    exact h ⟨a, ha⟩ ⟨b, hb⟩
  · intro h a b hab
    exact h a.property b.property (G.ne_of_adj hab) hab

/-- Every set of `p` vertices spans an edge exactly when the independence number is below `p`. -/
theorem locallyDense_one_iff_indepNum_lt {p n : ℕ} (G : SimpleGraph (Fin n)) :
    LocallyDense p 1 G ↔ G.indepNum < p := by
  rw [← cliqueNum_compl, lt_iff_not_ge, ← Erdos627.not_cliqueFree_iff_le_cliqueNum,
    not_not, cliqueFree_compl]
  constructor
  · intro h s hs
    have he := (Set.ncard_pos (Set.toFinite _)).mp (h s hs.card_eq)
    exact (edgeSet_nonempty.mp he) ((induce_eq_bot_iff_isIndepSet G s).2 hs.isIndepSet)
  · intro h s hs
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    apply edgeSet_nonempty.mpr
    intro hbot
    exact h s ⟨(induce_eq_bot_iff_isIndepSet G s).1 hbot, hs⟩

/-- Among sizes up to `n`, exactly those at most `H` occur as cliques in every locally dense graph. -/
theorem le_H_iff {p q m n : ℕ} :
    m ≤ H p q n ↔ m ≤ n ∧
      ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m := by
  classical
  let guaranteed (k : ℕ) := ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree k
  have hzero : guaranteed 0 := fun G _ => G.not_cliqueFree_zero
  have hmax : guaranteed (H p q n) := Nat.findGreatest_spec (Nat.zero_le n) hzero
  constructor
  · intro hm
    exact ⟨hm.trans (H_le p q n), fun G hG hfree => hmax G hG (hfree.mono hm)⟩
  · rintro ⟨hm, hall⟩
    exact Nat.le_findGreatest hm hall

/-- For one required edge the guarantee is the classical off-diagonal Ramsey threshold
with a size cap. The cap covers the cases in which no graph meets the density requirement. -/
theorem le_H_one_iff {p m n : ℕ} :
    m ≤ H p 1 n ↔ m ≤ n ∧ classicalRamsey m p ≤ n := by
  simp only [le_H_iff, Erdos627.classicalRamsey_le_iff, locallyDense_one_iff_indepNum_lt,
    Erdos627.not_cliqueFree_iff_le_cliqueNum, or_iff_not_imp_right, not_le]

/-- For `p ≥ 2` the complete graph on `n` vertices already forces the size cap. -/
theorem le_H_one_iff_classicalRamsey_le {p m n : ℕ} (hp : 2 ≤ p) :
    m ≤ H p 1 n ↔ classicalRamsey m p ≤ n := by
  rw [le_H_one_iff]
  refine ⟨And.right, fun hR => ⟨?_, hR⟩⟩
  rcases (Erdos627.classicalRamsey_le_iff m p n).1 hR ⊤ with hω | hα
  · by_contra! hnm
    exact (Erdos627.not_cliqueFree_iff_le_cliqueNum _ _).2 hω
      (cliqueFree_of_card_lt (by simpa using hnm))
  · rw [← cliqueNum_compl, compl_top] at hα
    exact ((Erdos627.not_cliqueFree_iff_le_cliqueNum _ _).2 hα (cliqueFree_bot hp)).elim

end ErdosSwarm.Erdos667
