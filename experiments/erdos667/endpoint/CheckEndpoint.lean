import ErdosSwarm

/-!
# Check: Erdős #667, the right endpoint `c(p, C(p-1, 2) + 1) = 1`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos667/endpoint/CheckEndpoint.lean`
-/

open Erdos667

-- The Results export against the pinned statement.
example : type_of% @_root_.Erdos667.erdos_667.variants.endpoint :=
  ErdosSwarm.Results.erdos_667_variants_endpoint

-- The same statement written out (binders as in pinned 667.lean, line 98).
example (p : ℕ) (hp : 2 ≤ p) : c p (Nat.choose (p - 1) 2 + 1) = 1 :=
  ErdosSwarm.Results.erdos_667_variants_endpoint p hp

-- Instances: `p = 2` (`q = 1`), `p = 3` (`q = 2`), `p = 5` (`q = 7`).
example : c 2 1 = 1 := ErdosSwarm.Erdos667.endpoint 2 le_rfl
example : c 3 2 = 1 := ErdosSwarm.Erdos667.endpoint 3 (by norm_num)
example : c 5 7 = 1 := by
  simpa [Nat.choose] using ErdosSwarm.Erdos667.endpoint 5 (by norm_num)

-- With monotonicity, `c(p, q) ≤ 1` for every `q` up to the endpoint.
example (p q : ℕ) (hp : 2 ≤ p) (hq : q ≤ Nat.choose (p - 1) 2 + 1) : c p q ≤ 1 :=
  ErdosSwarm.Erdos667.endpoint p hp ▸ ErdosSwarm.Erdos667.c_mono p hq

-- The ingredients: at most `p - 2` non-neighbours, a greedy clique, `n ≤ (p - 1) H(n)`.
example {p n : ℕ} (hp : 2 ≤ p) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : LocallyDense p (Nat.choose (p - 1) 2 + 1) G) (v : Fin n) :
    (Finset.univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w).card ≤ p - 2 :=
  ErdosSwarm.Erdos667.card_nonNeighbors_le hp hG v
example {p n : ℕ} (hp : 2 ≤ p) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : LocallyDense p (Nat.choose (p - 1) 2 + 1) G) :
    ∃ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) ∧ n ≤ (p - 1) * K.card := by
  obtain ⟨K, -, hK, hcard⟩ := ErdosSwarm.Erdos667.exists_clique hp hG Finset.univ
  exact ⟨K, hK, by simpa using hcard⟩
example (p n : ℕ) (hp : 2 ≤ p) : n ≤ (p - 1) * H p (Nat.choose (p - 1) 2 + 1) n :=
  ErdosSwarm.Erdos667.le_mul_H hp n
-- The same at `p = 4` (`q = 4`): at most two non-neighbours, a clique on a third of the vertices.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : LocallyDense 4 (Nat.choose 3 2 + 1) G) (v : Fin n) :
    (Finset.univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w).card ≤ 2 :=
  ErdosSwarm.Erdos667.card_nonNeighbors_le (by norm_num) hG v
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : LocallyDense 4 (Nat.choose 3 2 + 1) G) :
    ∃ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) ∧ n ≤ 3 * K.card := by
  obtain ⟨K, -, hK, hcard⟩ := ErdosSwarm.Erdos667.exists_clique (by norm_num) hG Finset.univ
  exact ⟨K, hK, by simpa using hcard⟩
example : 5 ≤ H 3 2 10 := by
  have := ErdosSwarm.Erdos667.le_mul_H (p := 3) (by norm_num) 10
  norm_num [Nat.choose] at this
  omega
example (p : ℕ) (hp : 2 ≤ p) :
    Filter.Tendsto (fun n : ℕ => Real.log (H p (Nat.choose (p - 1) 2 + 1) n) / Real.log n)
      Filter.atTop (nhds 1) :=
  ErdosSwarm.Erdos667.tendsto_ratio hp

#print axioms ErdosSwarm.Results.erdos_667_variants_endpoint
#print axioms ErdosSwarm.Erdos667.endpoint
