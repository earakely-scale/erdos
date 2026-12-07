import ErdosSwarm

/-!
# Check: Erdős #1186, `erdos_1186.variants.van_der_waerden` (`δ_k > 0` for `k ≥ 2`)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1186/van_der_waerden/CheckVanDerWaerden.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1186.erdos_1186.variants.van_der_waerden :=
  ErdosSwarm.Results.erdos_1186_variants_van_der_waerden

section Literal

open Erdos1186 Filter

-- The same statement as in FC 1186.lean, and the definitions unfolded.
example (k : ℕ) (hk : 2 ≤ k) : 0 < δ k :=
  ErdosSwarm.Results.erdos_1186_variants_van_der_waerden k hk
example (k : ℕ) : δ k = atTop.liminf (fun n : ℕ ↦ (minMonoCount k n : ℝ) / (n : ℝ) ^ 2) := rfl
example (k n : ℕ) : minMonoCount k n = sInf {m : ℕ | ∃ c : ℕ → Bool, monoCount k n c = m} := rfl
example (k n : ℕ) (c : ℕ → Bool) : monoCount k n c =
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
      p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1).card := rfl

-- Instances: `k = 2, 3, 4`.
example : 0 < δ 2 := ErdosSwarm.Results.erdos_1186_variants_van_der_waerden 2 le_rfl
example : 0 < δ 3 := ErdosSwarm.Results.erdos_1186_variants_van_der_waerden 3 (by norm_num)
example : 0 < δ 4 := ErdosSwarm.Results.erdos_1186_variants_van_der_waerden 4 (by norm_num)

end Literal

open Erdos1186 ErdosSwarm.Erdos1186

-- The steps.
example (k : ℕ) (hk : 2 ≤ k) : ∃ W : ℕ, ∀ c : ℕ → Bool, ∃ s e : ℕ, 0 < e ∧
    s + (k - 1) * e < W ∧ ∀ j < k, c (s + j * e) = c s := exists_mono_ap k hk
example (n : ℕ) : (n / 2) * (n / (2 * 3)) ≤ (apSet 3 n).card := le_card_apSet 3 n
example : 40 * 40 ≤ 16 * 3 * ((40 / 2) * (40 / (2 * 3))) :=
  sq_le_card_mul 3 40 (by norm_num) (by norm_num)
example (k n : ℕ) : minMonoCount k n ≤ n * n := minMonoCount_le_sq k n

-- The `3`-term progressions `(a, d)` in `{1, …, 5}` (`a + 2d ≤ 5`).
example : apSet 3 5 = {(1, 1), (1, 2), (2, 1), (3, 1)} := by decide

-- FC's own test value: all-`true` colouring of `{1, …, 5}` has four 3-term progressions, so
-- `A(5; 3) ≤ 4`.
example : minMonoCount 3 5 ≤ 4 := (minMonoCount_le 3 5 fun _ => true).trans_eq (by decide)

#print axioms ErdosSwarm.Results.erdos_1186_variants_van_der_waerden
