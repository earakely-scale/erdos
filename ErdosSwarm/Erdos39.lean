import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card

/-! # Forbidden extensions of finite Sidon sets for Erdős Problem 39 -/

namespace ErdosSwarm.Erdos39

/-- The positive new elements whose insertion destroys the Sidon property. -/
def forbiddenExtensions (S : Finset ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∉ S ∧ ¬ IsSidon (insert x (S : Set ℕ))}

/-- A finite Sidon set has at most `S.card ^ 3 + S.card ^ 2`
forbidden extensions. -/
theorem forbiddenExtensions_finite_ncard_le {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) :
    (forbiddenExtensions S).Finite ∧
      (forbiddenExtensions S).ncard ≤ S.card ^ 3 + S.card ^ 2 := by
  let triples := (S ×ˢ (S ×ˢ S)).image fun (a, b, c) => b + c - a
  let pairs := (S ×ˢ S).image fun (b, c) => (b + c) / 2
  have hsubset : forbiddenExtensions S ⊆ (↑(triples ∪ pairs) : Set ℕ) := by
    intro x hx
    obtain ⟨_, _, hbad⟩ := hx
    by_contra houtside
    have ruleOutSingle {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
        (heq : x + a = b + c) : False := by
      apply houtside
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(a, b, c), by simp [ha, hb, hc], ?_⟩
      change b + c - a = x
      omega
    have ruleOutDouble {b c : ℕ} (hb : b ∈ S) (hc : c ∈ S) (heq : x + x = b + c) : False := by
      apply houtside
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(b, c), by simp [hb, hc], ?_⟩
      change (b + c) / 2 = x
      omega
    apply hbad
    intro a ha b hb c hc d hd heq
    rcases Set.mem_insert_iff.mp ha with hax | ha <;>
      rcases Set.mem_insert_iff.mp hb with hbx | hb <;>
      rcases Set.mem_insert_iff.mp hc with hcx | hc <;>
      rcases Set.mem_insert_iff.mp hd with hdx | hd
    -- All-old sums use hS, and a shared x cancels. Otherwise use the images above.
    all_goals
      try subst a
      try subst b
      try subst c
      try subst d
      first
      | exact hS a ha b hb c hc d hd heq
      | omega
      | exfalso; apply ruleOutDouble hb hd; omega
      | exfalso; apply ruleOutDouble ha hc; omega
      | exfalso; apply ruleOutSingle ha hb hd; omega
      | exfalso; apply ruleOutSingle hc hb hd; omega
      | exfalso; apply ruleOutSingle hb ha hc; omega
      | exfalso; apply ruleOutSingle hd ha hc; omega
  refine ⟨(triples ∪ pairs).finite_toSet.subset hsubset, ?_⟩
  calc
    (forbiddenExtensions S).ncard ≤ (triples ∪ pairs).card := by
      simpa only [Set.ncard_coe_finset] using
        Set.ncard_le_ncard hsubset (triples ∪ pairs).finite_toSet
    _ ≤ triples.card + pairs.card := Finset.card_union_le _ _
    _ ≤ (S ×ˢ (S ×ˢ S)).card + (S ×ˢ S).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = S.card ^ 3 + S.card ^ 2 := by simp [pow_succ, Nat.mul_assoc]

end ErdosSwarm.Erdos39
