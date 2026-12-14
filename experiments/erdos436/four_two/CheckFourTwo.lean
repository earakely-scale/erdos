import ErdosSwarm

/-!
# Check: Erdős #436, `erdos_436.variants.four_two` (`Λ(4, 2) = 1224`), upper half

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos436/four_two/CheckFourTwo.lean`

`ErdosSwarm.Erdos436.FourTwo` proves `Λ(4, 2) ≤ 1224`, and that FC `four_two` holds iff
`1224 ≤ r 4 2 p` for infinitely many primes `p`. The lower half is not proved.
-/

-- The FC statement, token for token as in FC 436.lean (with its local notation), against
-- `type_of%`.
section Literal

open Erdos436 Filter

local notation "Λ" => runLimsup

example : type_of% @_root_.Erdos436.erdos_436.variants.four_two = (Λ 4 2 = 1224) := rfl

end Literal

open Erdos436 Filter ErdosSwarm.Erdos436.FourTwo

-- Upper bound, per prime and for the limsup.
example {p : ℕ} (hp : p.Prime) (h : 1226 ≤ p) : r 4 2 p ≤ 1224 := r_le_twelve_twenty_four hp h
example : runLimsup 4 2 ≤ 1224 := runLimsup_four_two_le

-- The reduction of FC `four_two` to the lower half.
example : type_of% @_root_.Erdos436.erdos_436.variants.four_two ↔
    ∃ᶠ p in atTop ⊓ 𝓟 {p | p.Prime}, (1224 : ℕ∞) ≤ r 4 2 p := four_two_iff

-- The combinatorial core, for any map additive on products `≤ 1225`.
example {f : ℕ → ZMod 4} (hf : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 1225 → f (a * b) = f a + f b) :
    ∃ n, 1 ≤ n ∧ n ≤ 1224 ∧ f n = 0 ∧ f (n + 1) = 0 := exists_pair hf

-- `Pr` is the primes `≤ 41`; the stages list exactly the `241` pairs `(n, n + 1)`, `1 ≤ n ≤ 1224`,
-- of `41`-smooth numbers.
example : (List.range 42).filter Nat.Prime = Pr := by decide
example : stages.length = 13 ∧ stages.flatten.length = 241 := by decide +kernel
example : ((List.range' 1 1224).all fun n =>
    ((n.primeFactorsList ++ (n + 1).primeFactorsList).all (· ≤ 41)) ==
      ((stages.flatten.map fun ab => prodL ab.1).contains n)) = true := by decide +kernel

-- `1224` is sharp for the core: this assignment at `2, 3, …, 41` (found by `gen.py`) hits no pair
-- except `(1224, 1225) = (2³·3²·17, 5²·7²)`.
def w : List (ZMod 4) := [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 2, 1, 1]

example : ((stages.flatten.filter fun ab => prodL ab.1 != 1224).all fun ab =>
    !(evP w ab.1 == 0 && evP w ab.2 == 0)) = true := by decide +kernel
example : prodL [0, 0, 0, 1, 1, 6] = 1224 ∧ evP w [0, 0, 0, 1, 1, 6] = 0 ∧
    prodL [2, 2, 3, 3] = 1225 ∧ evP w [2, 2, 3, 3] = 0 := by decide +kernel

/-- info: 'ErdosSwarm.Erdos436.FourTwo.four_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos436.FourTwo.four_two_iff

/-- info: 'ErdosSwarm.Erdos436.FourTwo.r_le_twelve_twenty_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos436.FourTwo.r_le_twelve_twenty_four
