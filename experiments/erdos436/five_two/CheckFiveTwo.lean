import ErdosSwarm

/-!
# Check: Erdős #436, `erdos_436.variants.five_two` (`Λ(5, 2) = 7888`), upper half

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos436/five_two/CheckFiveTwo.lean`

`ErdosSwarm.Erdos436.FiveTwo` proves `Λ(5, 2) ≤ 7888`, and that FC `five_two` holds iff
`7888 ≤ r 5 2 p` for infinitely many primes `p`. The lower half is not proved.
-/

-- The FC statement, token for token as in FC 436.lean (with its local notation), against
-- `type_of%`.
section Literal

open Erdos436 Filter

local notation "Λ" => runLimsup

example : type_of% @_root_.Erdos436.erdos_436.variants.five_two = (Λ 5 2 = 7888) := rfl

end Literal

open Erdos436 Filter ErdosSwarm.Erdos436.FiveTwo

-- Upper bound, per prime and for the limsup.
example {p : ℕ} (hp : p.Prime) (h : 7890 ≤ p) : r 5 2 p ≤ 7888 := r_le_seven_eight_eight_eight hp h
example : runLimsup 5 2 ≤ 7888 := runLimsup_five_two_le

-- The reduction of FC `five_two` to the lower half.
example : type_of% @_root_.Erdos436.erdos_436.variants.five_two ↔
    ∃ᶠ p in atTop ⊓ 𝓟 {p | p.Prime}, (7888 : ℕ∞) ≤ r 5 2 p := five_two_iff

-- The combinatorial core, for any map additive on products `≤ 7889`.
example {f : ℕ → ZMod 5} (hf : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 7889 → f (a * b) = f a + f b) :
    ∃ n, 1 ≤ n ∧ n ≤ 7888 ∧ f n = 0 ∧ f (n + 1) = 0 := exists_pair hf

-- `Pr` is the primes `≤ 101`; `stages` has one stage per prime and `450` pairs in all.
example : (List.range 102).filter Nat.Prime = Pr := by decide
example : stages.length = 26 ∧ stages.flatten.length = 450 := by decide +kernel
-- Each of the `450` is a pair `(n, n + 1)` with `1 ≤ n ≤ 7888` (`pairsB`) of `101`-smooth numbers
-- (`stages_wf`: indices `< 26`), the `n` are distinct, and stage `i` holds pairs whose largest
-- prime index is `i`.
example : PairsB = true ∧ WF stages 1 = true := ⟨pairsB, stages_wf⟩
example : (stages.flatten.map fun ab => prodL ab.1).Nodup := by decide +kernel
example : ((List.range 26).all fun i => (stages.getD i []).all fun ab =>
    (ab.1 ++ ab.2).contains i && (ab.1 ++ ab.2).all (· ≤ i)) = true := by decide +kernel

/-- The prime indices of `n` (into `qs`, starting at index `j`), by trial division, or `none` if
`n` has a prime factor outside `qs` (or `fuel` runs out). -/
def facIdx : ℕ → ℕ → List ℕ → ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | fuel + 1, n, qs, j =>
    if n = 1 then some []
    else match qs with
      | [] => none
      | q :: qs' =>
        if n % q = 0 then (facIdx fuel (n / q) (q :: qs') j).map (j :: ·)
        else facIdx fuel n qs' (j + 1)

-- `facIdx` writes `7888 = 2⁴·17·29` and `7889 = 7³·23`, and rejects `103`.
example : facIdx 64 7888 Pr 0 = some [0, 0, 0, 0, 6, 9] ∧ facIdx 64 7889 Pr 0 = some [3, 3, 3, 8] ∧
    facIdx 64 103 Pr 0 = none := by decide +kernel

-- There are `1279` pairs `(n, n + 1)` of `101`-smooth numbers with `1 ≤ n ≤ 7888`; the search
-- (`cert`) uses only the `450` in `stages`.
example : ((List.range' 1 7888).filter fun n =>
    (facIdx 64 n Pr 0).isSome && (facIdx 64 (n + 1) Pr 0).isSome).length = 1279 := by decide +kernel

/-- Value of an additive map at the product of the primes with indices `l`, from its values `pre`
at the primes. -/
def evP (pre : List (ZMod 5)) (l : List ℕ) : ZMod 5 := (l.map fun j => pre.getD j 0).sum

-- `7888` is sharp for the core over the `101`-smooth numbers: this assignment at `2, 3, …, 101`
-- (found by `gen.py`) has no `1 ≤ n ≤ 7887` with `n`, `n + 1` both `101`-smooth and both values `0`,
-- while it does hit `(7888, 7889)`.
def w : List (ZMod 5) := [1, 0, 0, 1, 1, 2, 1, 2, 2, 0, 2, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

example : ((List.range' 1 7887).all fun n =>
    match facIdx 64 n Pr 0, facIdx 64 (n + 1) Pr 0 with
    | some a, some b => !(evP w a == 0 && evP w b == 0)
    | _, _ => true) = true := by decide +kernel
example : prodL [0, 0, 0, 0, 6, 9] = 7888 ∧ evP w [0, 0, 0, 0, 6, 9] = 0 ∧
    prodL [3, 3, 3, 8] = 7889 ∧ evP w [3, 3, 3, 8] = 0 := by decide +kernel

/-- info: 'ErdosSwarm.Erdos436.FiveTwo.five_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos436.FiveTwo.five_two_iff

/-- info: 'ErdosSwarm.Erdos436.FiveTwo.r_le_seven_eight_eight_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos436.FiveTwo.r_le_seven_eight_eight_eight

/-- info: 'ErdosSwarm.Erdos436.FiveTwo.runLimsup_five_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos436.FiveTwo.runLimsup_five_two_le
