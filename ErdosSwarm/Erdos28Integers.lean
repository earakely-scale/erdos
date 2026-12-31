import ErdosSwarm.Erdos28FiniteObstruction

/-!
# Erdős Problem 28 over the integers

The analogue of Problem 28 for sets of integers is false: some Sidon set `A ⊆ ℤ` has `A + A = ℤ`,
so every integer is a sum of two elements of `A` in exactly one way up to order.

The set is built greedily. A finite Sidon set `S` that misses `n` in `S + S` stays Sidon after
adding `x` and `n - x` for a large `x`; one of the two is negative, which is what `ℕ` forbids.

So a proof of Problem 28 has to use that the elements of `A` are bounded below. This gives no new
bound for the limsup.
-/

namespace ErdosSwarm.Erdos28

open scoped Pointwise

/-- A finite Sidon set of integers extends to a finite Sidon set that represents `n`. -/
theorem exists_isSidon_superset_mem_add (S : Finset ℤ) (hS : IsSidon (S : Set ℤ)) (n : ℤ) :
    ∃ T : Finset ℤ, S ⊆ T ∧ IsSidon (T : Set ℤ) ∧ n ∈ (T : Set ℤ) + (T : Set ℤ) := by
  classical
  by_cases hn : n ∈ (S : Set ℤ) + (S : Set ℤ)
  · exact ⟨S, Finset.Subset.refl S, hS, hn⟩
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ s ∈ S, |s| ≤ M :=
    ⟨∑ s ∈ S, |s|, fun s hs => Finset.single_le_sum (f := fun s => |s|)
      (fun i _ => abs_nonneg i) hs⟩
  have hne : ∀ a ∈ S, ∀ b ∈ S, a + b ≠ n := fun a ha b hb h =>
    hn (Set.mem_add.2 ⟨a, ha, b, hb, h⟩)
  -- a point far beyond `S` and `n`
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = 4 * |M| + 4 * |n| + 1 := ⟨_, rfl⟩
  have hb : ∀ s ∈ S, -|M| ≤ s ∧ s ≤ |M| := fun s hs =>
    abs_le.1 ((hM s hs).trans (le_abs_self M))
  have hn1 := neg_abs_le n
  have hn2 := le_abs_self n
  have hM0 := abs_nonneg M
  refine ⟨insert x (insert (n - x) S), fun s hs => by simp [hs], ?_,
    Set.mem_add.2 ⟨x, by simp, n - x, by simp, by ring⟩⟩
  intro a ha c hc b hb' d hd h
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb' hc hd
  rcases ha with ha | ha | ha <;> rcases hb' with hb' | hb' | hb' <;>
    rcases hc with hc | hc | hc <;> rcases hd with hd | hd | hd <;>
    first
    | exact hS a ha c hc b hb' d hd h
    | (try have := hb a ha
       try have := hb b hb'
       try have := hb c hc
       try have := hb d hd
       try have := hne a ha b hb'
       try have := hne c hc d hd
       omega)

/-- **The integers.** Some Sidon set of integers `A` has `A + A = ℤ`. -/
theorem exists_isSidon_int_add_eq_univ :
    ∃ A : Set ℤ, IsSidon A ∧ A + A = Set.univ := by
  classical
  choose! T hsub hsid hmem using exists_isSidon_superset_mem_add
  let F : ℕ → Finset ℤ := fun k =>
    Nat.rec (motive := fun _ => Finset ℤ) ∅ (fun k S => T S (Equiv.intEquivNat.symm k)) k
  have hF : ∀ k, IsSidon (F k : Set ℤ) := by
    intro k
    induction k with
    | zero => intro a ha; simp [F] at ha
    | succ k ih => exact hsid _ ih _
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => hsub _ (hF k) _
  refine ⟨⋃ k : ℕ, (F k : Set ℤ), ?_, Set.eq_univ_of_forall fun n => ?_⟩
  · intro a ha c hc b hb d hd h
    obtain ⟨i, ha⟩ := Set.mem_iUnion.1 ha
    obtain ⟨j, hc⟩ := Set.mem_iUnion.1 hc
    obtain ⟨k, hb⟩ := Set.mem_iUnion.1 hb
    obtain ⟨l, hd⟩ := Set.mem_iUnion.1 hd
    have h1 : i ≤ i + j + k + l := by omega
    have h2 : j ≤ i + j + k + l := by omega
    have h3 : k ≤ i + j + k + l := by omega
    have h4 : l ≤ i + j + k + l := by omega
    exact hF (i + j + k + l) a (hmono h1 ha) c (hmono h2 hc) b (hmono h3 hb) d (hmono h4 hd) h
  · have h := hmem (F (Equiv.intEquivNat n)) (hF _) n
    have hs : (F (Equiv.intEquivNat n + 1) : Set ℤ) ⊆ ⋃ k, (F k : Set ℤ) :=
      Set.subset_iUnion (fun k => (F k : Set ℤ)) (Equiv.intEquivNat n + 1)
    refine Set.add_subset_add hs hs ?_
    simpa [F] using h

/-- Some set of integers has, for every integer `n`, at least one and at most two ordered pairs
with sum `n`. -/
theorem exists_int_ordered_count_le_two :
    ∃ A : Set ℤ, ∀ n : ℤ, {p : ℤ × ℤ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.Nonempty ∧
      {p : ℤ × ℤ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.encard ≤ 2 := by
  obtain ⟨A, hA, hu⟩ := exists_isSidon_int_add_eq_univ
  refine ⟨A, fun n => ?_⟩
  obtain ⟨a, ha, b, hb, h⟩ := Set.mem_add.1 (hu ▸ Set.mem_univ n : n ∈ A + A)
  refine ⟨⟨(a, b), ha, hb, h⟩, (Set.encard_le_encard (t := {(a, b), (b, a)}) ?_).trans ?_⟩
  swap
  · exact (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num)
  rintro ⟨c, d⟩ ⟨hc, hd, hcd⟩
  rcases hA c hc a ha d hd b hb (hcd.trans h.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

end ErdosSwarm.Erdos28
