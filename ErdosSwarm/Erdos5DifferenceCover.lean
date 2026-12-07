import ErdosSwarm.Erdos5Limit

/-!
# Bounded gaps from finite differences

Suppose every nondecreasing list of `k + 1` nonnegative reals contains two entries whose
difference belongs to `S`. A largest finite set avoiding all such differences has at most
`k` elements. For every point beyond its last element, adjoining that point yields a
difference in `S`. Thus at most `k` translates of `S` cover a half-line.

For normalized prime gaps, the hypotheses below are the statements of Theorem 1.1 of
Banks, Freiberg and Maynard, *On limit points of the sequence of normalized prime gaps*
(2016), and Theorem 1 of Merikoski, *Limit points of normalized prime gaps* (2020),
as given in Formal Conjectures. Each implies the bounded-gaps statement of Merikoski's
Corollary 3.
-/

namespace ErdosSwarm.Erdos5

/-- A finite set of nonnegative reals none of whose differences lies in `S`. -/
def Spread (S : Set ℝ) (A : Finset ℝ) : Prop :=
  (∀ a ∈ A, 0 ≤ a) ∧ ∀ a ∈ A, ∀ b ∈ A, a < b → b - a ∉ S

section

variable {S : Set ℝ} {k : ℕ}
variable (h : ∀ β : Fin (k + 1) → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
  ∃ i j, i < j ∧ β j - β i ∈ S)
include h

/-- The first `k + 1` points of an oversized spread would yield a forbidden difference. -/
theorem card_le_of_spread {A : Finset ℝ} (hA : Spread S A) : A.card ≤ k := by
  by_contra! hlt
  let e := A.orderEmbOfFin rfl
  let β : Fin (k + 1) → ℝ := fun i => e (Fin.castLE hlt i)
  have hmem (i) : β i ∈ A := A.orderEmbOfFin_mem rfl _
  have hmono : StrictMono β := fun i j hij => e.strictMono (by simpa using hij)
  obtain ⟨i, j, hij, hd⟩ := h β (fun i => hA.1 _ (hmem i)) hmono.monotone
  exact hA.2 _ (hmem i) _ (hmem j) (hmono hij) hd

/-- Taking every entry equal gives the zero difference. -/
theorem zero_mem_of_finite_differences : (0 : ℝ) ∈ S := by
  obtain ⟨_, _, _, hd⟩ := h (fun _ => 0) (fun _ => le_rfl) monotone_const
  simpa using hd

/-- At most `k` nonnegative translates of `S` suffice to cover a half-line when every
nondecreasing list of `k + 1` nonnegative points has a difference in `S`. -/
theorem exists_cover_of_finite_differences :
    ∃ (A : Finset ℝ) (C : ℝ), 0 ≤ C ∧ (∀ a ∈ A, a ∈ Set.Icc 0 C) ∧ A.card ≤ k ∧
      ∀ x ≥ C, ∃ a ∈ A, x - a ∈ S := by
  classical
  let P (n : ℕ) := ∃ A : Finset ℝ, Spread S A ∧ A.card = n
  have hP0 : P 0 := ⟨∅, by simp [Spread], rfl⟩
  obtain ⟨A, hA, hcard⟩ : P (Nat.findGreatest P k) := Nat.findGreatest_spec (Nat.zero_le k) hP0
  let C := (insert 0 A).max' (Finset.insert_nonempty _ _)
  have hC : 0 ≤ C := (insert 0 A).le_max' 0 (Finset.mem_insert_self _ _)
  have haC (a : ℝ) (ha : a ∈ A) : a ≤ C := (insert 0 A).le_max' a (Finset.mem_insert_of_mem ha)
  refine ⟨A, C, hC, fun a ha => ⟨hA.1 a ha, haC a ha⟩, card_le_of_spread h hA, ?_⟩
  intro x hx
  by_cases hxA : x ∈ A
  · exact ⟨x, hxA, by simpa using zero_mem_of_finite_differences h⟩
  by_contra! hmiss
  have hins : Spread S (insert x A) := by
    constructor
    · exact (Finset.forall_mem_insert _ _ _).2 ⟨hC.trans hx, hA.1⟩
    · intro a hain b hbin hab
      rcases Finset.mem_insert.mp hain with rfl | ha
      · rcases Finset.mem_insert.mp hbin with rfl | hb
        · exact (lt_irrefl _ hab).elim
        · exact (hab.not_ge ((haC b hb).trans hx)).elim
      · rcases Finset.mem_insert.mp hbin with rfl | hb
        · exact hmiss a ha
        · exact hA.2 a ha b hb hab
  have hle := Nat.le_findGreatest (card_le_of_spread h hins)
    (show P (insert x A).card from ⟨_, hins, rfl⟩)
  rw [Finset.card_insert_of_notMem hxA, hcard] at hle
  omega

/-- Every interval of some fixed length on the nonnegative half-line meets `S`. -/
theorem bounded_gaps_of_finite_differences :
    ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), (S ∩ Set.Icc T (T + C)).Nonempty := by
  obtain ⟨A, C, hC, hA, _, hcover⟩ := exists_cover_of_finite_differences h
  refine ⟨C, hC, fun T hT => ?_⟩
  obtain ⟨a, ha, hd⟩ := hcover (T + C) (by linarith)
  obtain ⟨ha0, haC⟩ := hA a ha
  exact ⟨T + C - a, hd, by linarith, sub_le_self _ ha0⟩

end

/-- Conditional on Merikoski's four-point difference property, the limit set has bounded gaps. -/
theorem bounded_gaps_of_merikoski (h : type_of% @_root_.Erdos5.erdos_5.variants.merikoski) :
    type_of% @_root_.Erdos5.erdos_5.variants.merikoski_bounded_gaps :=
  bounded_gaps_of_finite_differences (k := 3) (fun β _ hβ => h β hβ)

/-- The nine-point Banks–Freiberg–Maynard property also suffices for bounded gaps. -/
theorem bounded_gaps_of_banks_freiberg_maynard
    (h : type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard) :
    type_of% @_root_.Erdos5.erdos_5.variants.merikoski_bounded_gaps :=
  bounded_gaps_of_finite_differences (k := 8) h

end ErdosSwarm.Erdos5
