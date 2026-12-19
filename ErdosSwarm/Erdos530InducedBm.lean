import Mathlib

/-!
# Erdős #530 BOUND P7: the two-pair sites `B_m` induce exactly `F(3, 2m+1)`

`experiments/erdos530/upper-terminal-hperfect/INDUCED.md` (section "The explicit families") gives, for every
`m ≥ 2`, sites `B_m` whose two-pair induced graph — sums `{9m+5, 9m+8}`, lengths `{3m+2, 1}` — is exactly the
graph `F(3, 2m+1)`: `K₄` on the branch vertices `v₀ v₁ v₂ v₃`, with `v₀v₃` subdivided by the path
`v₀, v₄, v₅, v₃` and `v₁v₂` subdivided by a path of length `2m+1` (vertex labels as in `cover.family`).
This module checks that claim in Lean for every `m ≥ 2`.

* Vertices are `Fin (2m+6)`. Vertices `0..5` are `v₀..v₅`; the long path is `1, 6, 7, …, 2m+5, 2`.
* `Erdos530InducedBm.F m` is defined from its edge list `edges m` (`2m+8` edges, `edges_length`),
  independently of the sites.
* `site m` is `family_b(m)` of `induced.py`: `v₀..v₅ ↦ 6m+2, 3m+3, 3m, 6m+5, 6m+3, 6m+4`, then the path
  sites `1, 2, A₁, B₁, …, A_{m-1}, B_{m-1}` with `A_k = 3k`, `B_k = 9m+5-3k`.
* `site_injective`: the sites are pairwise distinct; `induced_eq`: for `u ≠ v`, `uv` is an edge of `F m`
  iff `site u + site v ∈ {9m+5, 9m+8}` or `|site u - site v| ∈ {3m+2, 1}`.

That `F(a, b)` is minimal non-h-perfect is COVER.md §2 **[paper proof]** and is not formalized here.
-/

namespace Erdos530InducedBm

/-- The edge list of `F(3, 2m+1)` on vertex indices `0..2m+5`, as in `cover.family(3, 2m+1)`:
the four direct `K₄` edges, the 3-path `0,4,5,3`, and the `(2m+1)`-path `1,6,7,…,2m+5,2`. -/
def edges (m : ℕ) : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 3), (2, 3), (0, 4), (4, 5), (5, 3), (1, 6)] ++
    (List.range (2 * m - 1)).map (fun t => (6 + t, 7 + t)) ++ [(2 * m + 5, 2)]

theorem edges_length (m : ℕ) (hm : 1 ≤ m) : (edges m).length = 2 * m + 8 := by
  simp [edges]; omega

/-- `F(3, 2m+1)` on `Fin (2m+6)`, from its edge list only. -/
def F (m : ℕ) : SimpleGraph (Fin (2 * m + 6)) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ edges m

/-- The sites `B_m` (`family_b(m)` in `induced.py`). -/
def site (m : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 6 * m + 2
  else if i = 1 then 3 * m + 3
  else if i = 2 then 3 * m
  else if i = 3 then 6 * m + 5
  else if i = 4 then 6 * m + 3
  else if i = 5 then 6 * m + 4
  else if i = 6 then 1
  else if i = 7 then 2
  else if i % 2 = 0 then 3 * ((i - 6) / 2)
  else 9 * m + 5 - 3 * ((i - 7) / 2)

theorem mem_edges_iff (m i j : ℕ) :
    (i, j) ∈ edges m ↔
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨
      (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 3) ∨ (i = 1 ∧ j = 6) ∨
      (6 ≤ i ∧ i + 2 ≤ 2 * m + 6 ∧ j = i + 1) ∨ (i = 2 * m + 5 ∧ j = 2) := by
  have hpath : (∃ t, t < 2 * m - 1 ∧ 6 + t = i ∧ 7 + t = j) ↔
      (6 ≤ i ∧ i + 2 ≤ 2 * m + 6 ∧ j = i + 1) :=
    ⟨fun ⟨t, ht, hi, hj⟩ => by omega, fun h => ⟨i - 6, by omega, by omega, by omega⟩⟩
  simp only [edges, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_range, Prod.mk.injEq, List.not_mem_nil, or_false, false_or, hpath]

/-- Every index is a branch/short-path vertex `0..5`, one of the path vertices `6, 7`, an `A_k`
position `6 + 2k` or a `B_k` position `7 + 2k` (`1 ≤ k ≤ m - 1`). -/
theorem index_cases (m i : ℕ) (hi : i < 2 * m + 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      (∃ k, 1 ≤ k ∧ k + 1 ≤ m ∧ i = 6 + 2 * k) ∨ (∃ k, 1 ≤ k ∧ k + 1 ≤ m ∧ i = 7 + 2 * k) := by
  rcases Nat.lt_or_ge i 8 with h | h
  · omega
  · rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨(i - 6) / 2, by omega, by omega, by omega⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr ⟨(i - 7) / 2, by omega, by omega, by omega⟩

theorem site_A (m k : ℕ) (hk : 1 ≤ k) : site m (6 + 2 * k) = 3 * k := by
  unfold site; split_ifs <;> omega

theorem site_B (m k : ℕ) (hk : 1 ≤ k) : site m (7 + 2 * k) = 9 * m + 5 - 3 * k := by
  unfold site; split_ifs <;> omega

/-- The arithmetic core, on natural indices: the case split by part (branch, `1, 2`, `A`, `B`). -/
theorem induced_nat (m i j : ℕ) (hm : 2 ≤ m) (hi : i < 2 * m + 6) (hj : j < 2 * m + 6) (hij : i ≠ j) :
    ((i, j) ∈ edges m ∨ (j, i) ∈ edges m) ↔
      (site m i + site m j = 9 * m + 5 ∨ site m i + site m j = 9 * m + 8 ∨
        site m i + (3 * m + 2) = site m j ∨ site m j + (3 * m + 2) = site m i ∨
        site m i + 1 = site m j ∨ site m j + 1 = site m i) := by
  rw [mem_edges_iff, mem_edges_iff]
  rcases index_cases m i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩ <;>
    rcases index_cases m j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      ⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩ <;>
    (try simp (disch := omega) only [site_A, site_B]) <;>
    simp +arith only [site, false_and, and_true, true_and, and_false,
      or_false, false_or, true_or, or_true, iff_true, false_iff, iff_false, if_true, if_false] <;>
    omega

theorem site_injective_nat (m i j : ℕ) (hm : 2 ≤ m) (hi : i < 2 * m + 6) (hj : j < 2 * m + 6)
    (h : site m i = site m j) : i = j := by
  rcases index_cases m i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      ⟨k, hk1, hk2, rfl⟩ | ⟨k, hk1, hk2, rfl⟩ <;>
    rcases index_cases m j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      ⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩ <;>
    (try simp (disch := omega) only [site_A, site_B] at h) <;>
    (try simp +arith only [site, if_true, if_false] at h) <;>
    omega

theorem site_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective fun v : Fin (2 * m + 6) => site m v.val := by
  intro u v h
  exact Fin.ext (site_injective_nat m u v hm u.isLt v.isLt h)

/-- **The induced realization.** For every `m ≥ 2` and distinct vertices `u, v`, `uv` is an edge of
`F(3, 2m+1)` iff the sites sum to `9m+5` or `9m+8`, or lie at distance `3m+2` or `1`. -/
theorem induced_eq (m : ℕ) (hm : 2 ≤ m) (u v : Fin (2 * m + 6)) (huv : u ≠ v) :
    (F m).Adj u v ↔
      (site m u + site m v ∈ ({9 * m + 5, 9 * m + 8} : Finset ℕ) ∨
        Int.natAbs ((site m u : ℤ) - site m v) ∈ ({3 * m + 2, 1} : Finset ℕ)) := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have key := induced_nat m u v hm u.isLt v.isLt hne
  simp only [F, SimpleGraph.fromRel_adj, ne_eq, huv, not_false_eq_true, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  rw [key]
  omega

/-! ### Sanity checks against `induced.py`'s `family_b` -/

example : (List.range 10).map (site 2) = [14, 9, 6, 17, 15, 16, 1, 2, 3, 20] := by decide
example : (List.range 12).map (site 3) = [20, 12, 9, 23, 21, 22, 1, 2, 3, 29, 6, 26] := by decide

example : edges 2 =
    [(0, 1), (0, 2), (1, 3), (2, 3), (0, 4), (4, 5), (5, 3), (1, 6), (6, 7), (7, 8), (8, 9), (9, 2)] := by
  decide
example : edges 3 =
    [(0, 1), (0, 2), (1, 3), (2, 3), (0, 4), (4, 5), (5, 3), (1, 6), (6, 7), (7, 8), (8, 9), (9, 10),
      (10, 11), (11, 2)] := by
  decide

/-- At `m = 2` the induced graph of the explicit sites equals `F 2`, checked by `decide`. -/
example : ∀ u v : Fin 10, u ≠ v →
    ((F 2).Adj u v ↔
      let s := [14, 9, 6, 17, 15, 16, 1, 2, 3, 20]
      let a := s.getD u.val 0
      let b := s.getD v.val 0
      a + b = 23 ∨ a + b = 26 ∨ a + 8 = b ∨ b + 8 = a ∨ a + 1 = b ∨ b + 1 = a) := by
  intro u v huv
  simp only [F, SimpleGraph.fromRel_adj, ne_eq, huv, not_false_eq_true, true_and]
  revert u v huv; decide

end Erdos530InducedBm
