import ErdosSwarm

/-!
# Check: Erdős #629 and #901, `2^(k-1) < m(k) ≤ n(k)` (Erdős 1963; Erdős–Rubin–Taylor lower half)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos629/ert_lower/CheckErtLower.lean`
-/

-- The two main results, written out with FC's definitions (`Erdos629.n`,
-- `Hypergraph.minChromaticEdges`), and FC's `n` unfolded.
section Literal

open Erdos629 SimpleGraph

/-- Erdős (1963): `2^(k-1) < m(k)` for `k ≥ 2`. -/
example : ∀ k : ℕ, 2 ≤ k → 2 ^ (k - 1) < (Hypergraph.minChromaticEdges k 3).toNat :=
  fun _ hk => ErdosSwarm.Erdos629.two_pow_lt_minChromaticEdges_toNat hk

/-- The lower half of FC's `erdos_629.variants.ert_bounds`, for every `k ≥ 1`. -/
example (k : ℕ) (hk : 1 ≤ k) : 2 ^ (k - 1) < n k :=
  ErdosSwarm.Erdos629.two_pow_lt_n hk

example (k : ℕ) : n k =
    sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber} := rfl

end Literal

open ErdosSwarm.Erdos629

-- The counting lemma, with `HypergraphColorable 2` unfolded.
example (N k : ℕ) (hk : 2 ≤ k) (H : Finset (Finset (Fin N))) (hu : ∀ e ∈ H, e.card = k)
    (hcard : H.card ≤ 2 ^ (k - 1)) : ∃ c : Fin N → Fin 2, ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y :=
  hypergraphColorable_two_of_card_le hk H hu hcard

example (N k : ℕ) (hk : 2 ≤ k) (H : Finset (Finset (Fin N))) (hu : H.IsUniform k)
    (hχ : H.HasHypergraphChromaticNumber 3) : 2 ^ (k - 1) < H.card :=
  two_pow_lt_card_of_hasHypergraphChromaticNumber_three hk H hu hχ

-- The counting lemma is sharp at `k = 2`: the triangle has `3 = 2^1 + 1` edges and is not
-- 2-colourable.
example : ((Finset.range 3).powersetCard 2).card = 2 ^ (2 - 1) + 1 := by decide
example : ¬ ((Finset.range (2 * 2 - 1)).powersetCard 2).HypergraphColorable 2 :=
  not_hypergraphColorable_two_powersetCard 2

-- Specializations.
example : 1 < Erdos629.n 1 := by simpa using two_pow_lt_n (k := 1) le_rfl
example : 2 < Erdos629.n 2 := by simpa using two_pow_lt_n (k := 2) (by norm_num)
example : 8 < Erdos629.n 4 := by simpa using two_pow_lt_n (k := 4) (by norm_num)
example : 4 < (Hypergraph.minChromaticEdges 3 3).toNat := by
  simpa using two_pow_lt_minChromaticEdges_toNat (k := 3) (by norm_num)
example : 2 ^ 9 < Erdos629.n 10 := two_pow_lt_n (k := 10) (by norm_num)

-- Consistent with the accepted `n(2) = 6` (FC `erdos_629.variants.n_two`).
example : 2 ^ (2 - 1) < Erdos629.n 2 ∧ Erdos629.n 2 = 6 :=
  ⟨two_pow_lt_n (by norm_num), ErdosSwarm.Results.erdos_629_variants_n_two⟩

-- Combined with `property_b`: `2^(k-1) < m(k) ≤ n(k) ≤ 2 m(k)` for `k ≥ 2`.
example (k : ℕ) (hk : 2 ≤ k) : 2 ^ (k - 1) < (Hypergraph.minChromaticEdges k 3).toNat ∧
    (Hypergraph.minChromaticEdges k 3).toNat ≤ Erdos629.n k ∧
      Erdos629.n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat :=
  ⟨two_pow_lt_minChromaticEdges_toNat hk, ErdosSwarm.Results.erdos_629_variants_property_b k hk⟩

/--
info: 'ErdosSwarm.Erdos629.hypergraphColorable_two_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos629.hypergraphColorable_two_of_card_le

/--
info: 'ErdosSwarm.Erdos629.two_pow_lt_minChromaticEdges_toNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos629.two_pow_lt_minChromaticEdges_toNat

/--
info: 'ErdosSwarm.Erdos629.two_pow_lt_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos629.two_pow_lt_n
