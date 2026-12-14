import ErdosSwarm

/-!
# Check: Erdős #436, `erdos_436.variants.three_two` (`Λ(3, 2) = 77`), upper half

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos436/three_two/CheckThreeTwo.lean`

`ErdosSwarm.Erdos436.ThreeTwo` proves `Λ(3, 2) ≤ 77`, and that FC `three_two` holds iff
`77 ≤ r 3 2 p` for infinitely many primes `p`. The lower half (Dunton) is not proved.
-/

-- The FC statement, token for token as in FC 436.lean (with its local notation), against
-- `type_of%`.
section Literal

open Erdos436 Filter

local notation "Λ" => runLimsup

example : type_of% @_root_.Erdos436.erdos_436.variants.three_two = (Λ 3 2 = 77) := rfl

end Literal

open Erdos436 Filter ErdosSwarm.Erdos436.ThreeTwo

-- Upper bound, per prime and for the limsup.
example {p : ℕ} (hp : p.Prime) (h79 : 79 ≤ p) : r 3 2 p ≤ 77 := r_le_seventyseven hp h79
example : runLimsup 3 2 ≤ 77 := runLimsup_three_two_le

-- The reduction of FC `three_two` to the lower half.
example : type_of% @_root_.Erdos436.erdos_436.variants.three_two ↔
    ∃ᶠ p in atTop ⊓ 𝓟 {p | p.Prime}, (77 : ℕ∞) ≤ r 3 2 p := three_two_iff

-- The combinatorial core, for any map additive on products `≤ 78`.
example {f : ℕ → ZMod 3} (hf : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 78 → f (a * b) = f a + f b) :
    ∃ n, 1 ≤ n ∧ n ≤ 77 ∧ f n = 0 ∧ f (n + 1) = 0 := exists_pair hf

-- Every prime `≤ 78` is in `Pr`, and the stages list each pair `(n, n + 1)`, `1 ≤ n ≤ 77`.
example : (List.range 79).filter Nat.Prime = Pr := by decide
example : ((List.range' 1 77).all fun n =>
    ((stages.flatten.map fun ab => prodL ab.1).contains n)) = true := by decide
example : stages.flatten.length = 77 := by decide

-- `77` is sharp for the core: this assignment at `2, 3, …, 73` (found by `search.py`) hits no pair
-- except `(77, 78) = (7·11, 2·3·13)`.
def w : List (ZMod 3) := [1, 1, 0, 2, 1, 1, 1, 2, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0]

example : ((stages.flatten.filter fun ab => prodL ab.1 != 77).all fun ab =>
    !(evP w ab.1 == 0 && evP w ab.2 == 0)) = true := by decide
example : prodL [3, 4] = 77 ∧ evP w [3, 4] = 0 ∧ prodL [0, 1, 5] = 78 ∧ evP w [0, 1, 5] = 0 := by
  decide

#print axioms ErdosSwarm.Erdos436.ThreeTwo.three_two_iff
#print axioms ErdosSwarm.Erdos436.ThreeTwo.r_le_seventyseven
