import ErdosSwarm

/-!
# Check: Erdős #436, `erdos_436.variants.six_two` (`Λ(6, 2) = 202124`), upper half

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos436/six_two/CheckSixTwo.lean`

`ErdosSwarm.Erdos436.SixTwo` proves `Λ(6, 2) ≤ 202124`, and that FC `six_two` holds iff
`202124 ≤ r 6 2 p` for infinitely many primes `p`. The lower half is not proved.
-/

-- The FC statement, token for token as in FC 436.lean (with its local notation), against
-- `type_of%`.
section Literal

open Erdos436 Filter

local notation "Λ" => runLimsup

example : type_of% @_root_.Erdos436.erdos_436.variants.six_two = (Λ 6 2 = 202124) := rfl

end Literal

open Erdos436 Filter ErdosSwarm.Erdos436.SixTwo

-- Upper bound, per prime and for the limsup.
example {p : ℕ} (hp : p.Prime) (h : 202126 ≤ p) : r 6 2 p ≤ 202124 :=
  r_le_two_zero_two_one_two_four hp h
example : runLimsup 6 2 ≤ 202124 := runLimsup_six_two_le

-- The reduction of FC `six_two` to the lower half.
example : type_of% @_root_.Erdos436.erdos_436.variants.six_two ↔
    ∃ᶠ p in atTop ⊓ 𝓟 {p | p.Prime}, (202124 : ℕ∞) ≤ r 6 2 p := six_two_iff

-- The combinatorial core, for any map additive on products `≤ 202125`.
example {f : ℕ → ZMod 6}
    (hf : ∀ a b, 1 ≤ a → 1 ≤ b → a * b ≤ 202125 → f (a * b) = f a + f b) :
    ∃ n, 1 ≤ n ∧ n ≤ 202124 ∧ f n = 0 ∧ f (n + 1) = 0 := exists_pair hf

-- `Pr` is the primes `≤ 277`; `stages` has one stage per prime and `934` pairs in all.
example : (List.range 278).filter Nat.Prime = Pr := by decide +kernel
example : stages.length = 59 ∧ stages.flatten.length = 934 := by decide +kernel
-- Each of the `934` is a pair `(n, n + 1)` with `1 ≤ n ≤ 202124` (`pairsB`) of `277`-smooth
-- numbers (`stages_wf`: indices `< 59`), the `n` are distinct, and stage `i` holds pairs whose
-- largest prime index is `i`.
example : PairsB = true ∧ WF stages 1 = true := ⟨pairsB, stages_wf⟩
example : (stages.flatten.map fun ab => prodL ab.1).Nodup := by decide +kernel
example : ((List.range 59).all fun i => (stages.getD i []).all fun ab =>
    (ab.1 ++ ab.2).contains i && (ab.1 ++ ab.2).all (· ≤ i)) = true := by decide +kernel

/-- Value of an additive map at the product of the primes with indices `l`, from its values `pre`
at the primes. -/
def evP (pre : List (ZMod 6)) (l : List ℕ) : ZMod 6 := (l.map fun j => pre.getD j 0).sum

-- `202124` is sharp for the core over the `277`-smooth numbers. This assignment `w` at
-- `2, 3, …, 277` (found by `gen.py`) is `0` at both `202124 = 2²·13³·23` and
-- `202125 = 3·5³·7²·11`, and at no other pair of `277`-smooth numbers `(n, n + 1)`, `n ≤ 202124`.
def w : List (ZMod 6) := [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 2, 1, 1, 1, 1,
  1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1,
  1, 0, 1]

example : w.length = 59 ∧ prodL [0, 0, 5, 5, 5, 8] = 202124 ∧ evP w [0, 0, 5, 5, 5, 8] = 0 ∧
    prodL [1, 2, 2, 2, 3, 3, 4] = 202125 ∧ evP w [1, 2, 2, 2, 3, 3, 4] = 0 := by decide +kernel

/-- `w` with values in `ℕ`, for the scan below. -/
def wN : List ℕ := w.map ZMod.val

example : wN.map (fun x => (x : ZMod 6)) = w := by decide +kernel

/-- `M = (2·3·5⋯277)^18`. Every `1 ≤ n < 2^18` has all prime exponents `< 18`, so `n` is
`277`-smooth iff `n ∣ M`. -/
def M : ℕ := (Pr.foldl (· * ·) 1) ^ 18

/-- `n ∣ M`, i.e. `n` is `277`-smooth (for `1 ≤ n < 2^18 = 262144`). -/
def smooth (n : ℕ) : Bool := M % n == 0

/-- The value of `w` at `n` (an `ℕ` lift of `evP w` on the prime indices of `n`), by trial
division along `qs` starting at prime index `j`. -/
def evW : ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, n, qs, j =>
    if n = 1 then 0
    else match qs with
      | [] => 0
      | q :: qs' =>
        if n % q = 0 then wN.getD j 0 + evW fuel (n / q) (q :: qs') j
        else evW fuel n qs' (j + 1)

/-- `w` is `0` at both `n` and `n + 1`. -/
def hitW (n : ℕ) : Bool := evW 80 n Pr 0 % 6 == 0 && evW 80 (n + 1) Pr 0 % 6 == 0

/-- `scan k n rem`: exactly `rem` of `n, …, n + k − 1` start a pair of `277`-smooth numbers, and
`w` is `0` at both numbers of none of those pairs. -/
def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, rem => rem == 0
  | k + 1, n, rem =>
    if smooth n && smooth (n + 1) then rem != 0 && !hitW n && scan k (n + 1) (rem - 1)
    else scan k (n + 1) rem

-- There are `7927 + 3193 + 2325 + 1986 = 15431` pairs `(n, n + 1)` of `277`-smooth numbers with
-- `1 ≤ n ≤ 202123`, and `w` misses all of them; with `(202124, 202125)`, which `w` hits, there are
-- `15432`, the pairs `gen.py` searches. The search (`cert`) uses only the `934` in `stages`.
example : scan 50000 1 7927 = true := by decide +kernel
example : scan 50000 50001 3193 = true := by decide +kernel
example : scan 50000 100001 2325 = true := by decide +kernel
example : scan 52123 150001 1986 = true := by decide +kernel
example : (smooth 202124 && smooth 202125 && hitW 202124) = true := by decide +kernel

/-- info: 'ErdosSwarm.Erdos436.SixTwo.six_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos436.SixTwo.six_two_iff

/-- info: 'ErdosSwarm.Erdos436.SixTwo.r_le_two_zero_two_one_two_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos436.SixTwo.r_le_two_zero_two_one_two_four

/-- info: 'ErdosSwarm.Erdos436.SixTwo.runLimsup_six_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos436.SixTwo.runLimsup_six_two_le
