import FormalConjectures.ErdosProblems.«602»

/-!
# Erdős #602: a countable family of infinite sets has Property B

Formal Conjectures states `erdos_602.variants.countable_index` (Bernstein's lemma): if `(A i)_{i ∈ ℕ}`
are countable infinite subsets of `α`, then some 2-colouring `α → Fin 2` makes no `A i`
monochromatic. The two intersection hypotheses of the FC statement are not needed
(`hasPropertyB_of_infinite` assumes only that every `A i` is infinite).

Proof. Choose points `a n, b n ∈ A n` by recursion on `n`. `L n` lists the `2 n` points chosen before
step `n`. At step `n` the set `A n \ L n` is infinite, so it holds two distinct points `a n ≠ b n`.
Then `a i ≠ b j` for all `i, j`:
* `i = j`: by choice;
* `j < i`: `b j` is in `L i`, and `a i` is not;
* `i < j`: `a i` is in `L j`, and `b j` is not.
Colour `x` by `1` if `x = b j` for some `j`, and by `0` otherwise. Each `A i` contains `b i`, of
colour `1`, and `a i`, of colour `0`.
-/

namespace ErdosSwarm.Erdos602

open _root_.Erdos602

section

variable {α : Type*} (A : ℕ → Set α) (hA : ∀ i, (A i).Infinite)
include hA

/-- Outside a finite list, an infinite set still has two distinct points. -/
theorem exists_pair_not_mem (n : ℕ) (S : List α) :
    ∃ p : α × α, p.1 ∈ A n ∧ p.2 ∈ A n ∧ p.1 ≠ p.2 ∧ p.1 ∉ S ∧ p.2 ∉ S := by
  have hT : (A n \ {x | x ∈ S}).Infinite := (hA n).sdiff S.finite_toSet
  obtain ⟨a, haA, haS⟩ := hT.nonempty
  obtain ⟨b, ⟨hbA, hbS⟩, hba⟩ := (hT.sdiff (Set.finite_singleton a)).nonempty
  exact ⟨(a, b), haA, hbA, fun h => hba (Set.mem_singleton_iff.mpr h.symm), haS, hbS⟩

/-- The pair chosen at step `n`, given the list `S` of earlier points. -/
noncomputable def pick (n : ℕ) (S : List α) : α × α :=
  Classical.choose (exists_pair_not_mem A hA n S)

theorem pick_spec (n : ℕ) (S : List α) :
    (pick A hA n S).1 ∈ A n ∧ (pick A hA n S).2 ∈ A n ∧ (pick A hA n S).1 ≠ (pick A hA n S).2 ∧
      (pick A hA n S).1 ∉ S ∧ (pick A hA n S).2 ∉ S :=
  Classical.choose_spec (exists_pair_not_mem A hA n S)

/-- `L n`: the `2 n` points chosen at steps `0, …, n - 1`. -/
noncomputable def L : ℕ → List α
  | 0 => []
  | n + 1 => (pick A hA n (L n)).1 :: (pick A hA n (L n)).2 :: L n

/-- The two points chosen at step `n`. -/
noncomputable def a (n : ℕ) : α := (pick A hA n (L A hA n)).1

/-- The two points chosen at step `n`. -/
noncomputable def b (n : ℕ) : α := (pick A hA n (L A hA n)).2

/-- Points chosen at step `j` are in `L n` for every `n > j`. -/
theorem mem_L {j n : ℕ} (h : j < n) : a A hA j ∈ L A hA n ∧ b A hA j ∈ L A hA n := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero j)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩

theorem a_ne_b (i j : ℕ) : a A hA i ≠ b A hA j := by
  rcases lt_trichotomy i j with h | rfl | h
  · intro he
    have h1 := (mem_L A hA h).1
    rw [he] at h1
    exact (pick_spec A hA j (L A hA j)).2.2.2.2 h1
  · exact (pick_spec A hA i (L A hA i)).2.2.1
  · intro he
    have h2 := (mem_L A hA h).2
    rw [← he] at h2
    exact (pick_spec A hA i (L A hA i)).2.2.2.1 h2

/-- **Bernstein's lemma**: every `ℕ`-indexed family of infinite sets has Property B. -/
theorem hasPropertyB_of_infinite : HasPropertyB ℕ A := by
  classical
  refine ⟨fun x => if ∃ j, x = b A hA j then 1 else 0, fun i hmono => ?_⟩
  have h := hmono (a A hA i) (pick_spec A hA i (L A hA i)).1
    (b A hA i) (pick_spec A hA i (L A hA i)).2.1
  dsimp only at h
  rw [if_neg (fun ⟨j, hj⟩ => a_ne_b A hA i j hj), if_pos ⟨i, rfl⟩] at h
  exact absurd h (by decide)

end

/-- FC's `erdos_602.variants.countable_index`. -/
theorem countable_index : type_of% @Erdos602.erdos_602.variants.countable_index :=
  fun A hA _ _ => hasPropertyB_of_infinite A fun i => (hA i).2

end ErdosSwarm.Erdos602
