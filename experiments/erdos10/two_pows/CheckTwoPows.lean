import ErdosSwarm

/-!
# Check: Erdős #10, `erdos_10.variants.two_pows`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos10/two_pows/CheckTwoPows.lean`
-/

-- The FC statement, taken verbatim by `type_of%`, for the module theorem and the Results entry.
example : type_of% @_root_.Erdos10.erdos_10.variants.two_pows :=
  ErdosSwarm.Erdos10.two_pows

example : type_of% @_root_.Erdos10.erdos_10.variants.two_pows :=
  ErdosSwarm.Results.erdos_10_variants_two_pows

-- The same statement, written out token for token as in FC 10.lean.
section Literal

open Erdos10

example :
    Set.Infinite <| {n : ℕ | Even n} \ sumPrimeAndTwoPows 2 := ErdosSwarm.Erdos10.two_pows

example :
    Set.Infinite <| {n : ℕ | Even n} \ sumPrimeAndTwoPows 2 :=
  ErdosSwarm.Results.erdos_10_variants_two_pows

end Literal

-- The first witness, `t = 0`: `7629217 · 11184811 + 1`.
example : ErdosSwarm.Erdos10.evenWitness 0 = 85331350222988 := by
  decide +kernel

example : 85331350222988 ∈ {n : ℕ | Even n} \ Erdos10.sumPrimeAndTwoPows 2 :=
  ErdosSwarm.Erdos10.evenWitness_mem 0

-- `sumPrimeAndTwoPows 2` unfolded at that witness: no prime plus at most two powers of `2`.
example : ¬ ∃ (p : ℕ) (pows : Multiset ℕ), p.Prime ∧ pows.card ≤ 2 ∧
    p + (pows.map (2 ^ ·)).sum = 85331350222988 := by
  rintro ⟨p, pows, hp, hc, h⟩
  exact (ErdosSwarm.Erdos10.evenWitness_mem 0).2 ⟨p, pows, hp, hc, h⟩

-- The second witness `t = 1` is different, as injectivity says.
example : ErdosSwarm.Erdos10.evenWitness 1 = 170662692816758 := by
  decide +kernel

-- The composite factor is needed: the progression's first member `7629217` is prime, so
-- `7629218 = 7629217 + 2^0` is a prime plus one power of `2`.
example : 7629218 ∈ Erdos10.sumPrimeAndTwoPows 2 :=
  ⟨7629217, {0}, by norm_num, by simp, by simp⟩

-- The mod-7 facts used for `p = 2`: `baseX t ≡ 1 (mod 7)` and `7 ∤ 2^a + 2^b`.
example : ErdosSwarm.Erdos10.baseX 0 % 7 = 1 := ErdosSwarm.Erdos10.baseX_mod_seven 0
example : ¬ 7 ∣ 2 ^ 5 + 2 ^ 9 := ErdosSwarm.Erdos10.not_seven_dvd_two_pow_add_two_pow 5 9

/-- info: 'ErdosSwarm.Erdos10.two_pows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos10.two_pows

/--
info: 'ErdosSwarm.Results.erdos_10_variants_two_pows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_10_variants_two_pows

/--
info: 'ErdosSwarm.Erdos10.evenWitness_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos10.evenWitness_mem
