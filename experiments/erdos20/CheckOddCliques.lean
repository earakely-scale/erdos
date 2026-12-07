import ErdosSwarm

/-! Root-import checks for the two-clique construction and its products. -/

namespace CheckOddCliques

open ErdosSwarm.Erdos20

example (d : ℕ) : (twoOddCliques d).card = 2 * d * (2 * d + 1) :=
  twoOddCliques_card d

example (d : ℕ) : ∀ e ∈ twoOddCliques d, e.card = 2 :=
  fun _ he => twoOddCliques_uniform he

example (d : ℕ) (hd : 1 ≤ d) :
    ¬ ∃ G ⊆ twoOddCliques d, G.card = 2 * d + 1 ∧
      ∃ K, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K :=
  twoOddCliques_no_sunflower hd

example : ∀ d : ℕ, 1 ≤ d → 2 * d * (2 * d + 1) < _root_.Erdos20.f 2 (2 * d + 1) :=
  odd_cliques_lt_f_two

example : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r →
    (2 * d * (2 * d + 1)) ^ r < _root_.Erdos20.f (2 * r) (2 * d + 1) :=
  odd_cliques_pow_lt_f

example : 6 < _root_.Erdos20.f 2 3 := odd_cliques_lt_f_two 1 (by decide)
example : 20 < _root_.Erdos20.f 2 5 := odd_cliques_lt_f_two 2 (by decide)
example : 400 < _root_.Erdos20.f 4 5 := odd_cliques_pow_lt_f 2 2 (by decide) (by decide)

#print axioms ErdosSwarm.Erdos20.twoOddCliques_no_sunflower
#print axioms ErdosSwarm.Erdos20.odd_cliques_lt_f_two
#print axioms ErdosSwarm.Erdos20.odd_cliques_pow_lt_f

end CheckOddCliques
