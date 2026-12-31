import ErdosSwarm.Erdos28FiniteObstruction

/-!
# Erdős Problem 28 with differences

The analogue of Problem 28 for differences instead of sums is false: some Sidon set `A ⊆ ℕ` has
every natural number as a difference of two of its elements, and every positive `d` is
`a - b` for exactly one pair in `A`.

The set is built greedily. A finite Sidon set `S` in which `d` is not a difference stays Sidon
after adding `x` and `x + d` for a large `x`.

This gives no new bound for the limsup in Problem 28.
-/

namespace ErdosSwarm.Erdos28

/-- A finite Sidon set of natural numbers extends to a finite Sidon set in which `d` is a
difference. -/
theorem exists_isSidon_superset_add_eq (S : Finset ℕ) (hS : IsSidon (S : Set ℕ)) (d : ℕ) :
    ∃ T : Finset ℕ, S ⊆ T ∧ IsSidon (T : Set ℕ) ∧ ∃ a ∈ T, ∃ b ∈ T, a = b + d := by
  classical
  by_cases hd : ∃ a ∈ S, ∃ b ∈ S, a = b + d
  · exact ⟨S, Finset.Subset.refl S, hS, hd⟩
  have hne : ∀ a ∈ S, ∀ b ∈ S, a ≠ b + d := fun a ha b hb h => hd ⟨a, ha, b, hb, h⟩
  have hle : ∀ s ∈ S, s ≤ S.sup id := fun s hs => Finset.le_sup (f := id) hs
  -- a point far beyond `S` and `d`
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = 2 * S.sup id + 2 * d + 1 := ⟨_, rfl⟩
  refine ⟨insert x (insert (x + d) S), fun s hs => by simp [hs], ?_,
    x + d, by simp, x, by simp, rfl⟩
  intro a ha c hc b hb e he h
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb hc he
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;> rcases he with he | he | he <;>
    first
    | exact hS a ha c hc b hb e he h
    | (try have := hle a ha
       try have := hle b hb
       try have := hle c hc
       try have := hle e he
       try have := hne a ha c hc
       try have := hne c hc a ha
       try have := hne a ha e he
       try have := hne e he a ha
       try have := hne b hb c hc
       try have := hne c hc b hb
       try have := hne b hb e he
       try have := hne e he b hb
       omega)

/-- Some Sidon set of natural numbers has every natural number as a difference. -/
theorem exists_isSidon_forall_exists_eq_add :
    ∃ A : Set ℕ, IsSidon A ∧ ∀ d, ∃ a ∈ A, ∃ b ∈ A, a = b + d := by
  classical
  choose! T hsub hsid hmem using exists_isSidon_superset_add_eq
  let F : ℕ → Finset ℕ := fun k => Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun k S => T S k) k
  have hF : ∀ k, IsSidon (F k : Set ℕ) := by
    intro k
    induction k with
    | zero => intro a ha; simp [F] at ha
    | succ k ih => exact hsid _ ih _
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => hsub _ (hF k) _
  refine ⟨{a | ∃ k, a ∈ F k}, ?_, fun d => ?_⟩
  · rintro a ⟨i, ha⟩ c ⟨j, hc⟩ b ⟨k, hb⟩ e ⟨l, he⟩ h
    have h1 : i ≤ i + j + k + l := by omega
    have h2 : j ≤ i + j + k + l := by omega
    have h3 : k ≤ i + j + k + l := by omega
    have h4 : l ≤ i + j + k + l := by omega
    exact hF (i + j + k + l) a (hmono h1 ha) c (hmono h2 hc) b (hmono h3 hb) e (hmono h4 he) h
  · obtain ⟨a, ha, b, hb, h⟩ := hmem (F d) (hF d) d
    exact ⟨a, ⟨d + 1, ha⟩, b, ⟨d + 1, hb⟩, h⟩

/-- **Differences.** For some set `A` of natural numbers, every `d > 0` is `a - b` for exactly
one pair `(a, b)` in `A × A`. -/
theorem exists_forall_pos_existsUnique_eq_add :
    ∃ A : Set ℕ, ∀ d, 0 < d → ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2 + d := by
  obtain ⟨A, hA, hall⟩ := exists_isSidon_forall_exists_eq_add
  refine ⟨A, fun d hd => ?_⟩
  obtain ⟨a, ha, b, hb, h⟩ := hall d
  refine ⟨(a, b), ⟨ha, hb, h⟩, ?_⟩
  rintro ⟨c, e⟩ ⟨hc, he, hce⟩
  dsimp only at hc he hce
  rcases hA c hc a ha b hb e he (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · omega

end ErdosSwarm.Erdos28
