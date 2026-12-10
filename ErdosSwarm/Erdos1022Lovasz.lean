import FormalConjectures.ErdosProblems.«1022»

/-!
# Erdős Problem 1022: `c_2 = 1` (Lovász)

`Erdos1022.SparseImpliesPropertyB 2 c` says: every finite family of sets of size `≥ 2` in which
every nonempty `X` contains `< c·|X|` members has property B. We show that `1` is the greatest such
`c` (`lovasz`).

* `c ≤ 1` (`le_one_of_sparseImpliesPropertyB`): the triangle `{01, 12, 02}` has no property B, and
  a nonempty `X` contains at most `|X|` of its edges, so it is a counterexample for every `c > 1`.
* `c = 1` works (`sparseImpliesPropertyB_two_one`). Call `F` *sparse* if every nonempty `X`
  contains fewer than `|X|` members of `F`. We induct on `∑_{A ∈ F} |A|`.
  - If some `A ∈ F` has `|A| ≥ 3`, then `A` can be shrunk to `A \ {x}` for some `x ∈ A` with the
    family still sparse (`exists_sparse_shrink`). Otherwise, for each `x ∈ A`, there is a *tight*
    `X_x` (`|F[X_x]| = |X_x| - 1`) with `A \ {x} ⊆ X_x` and `x ∉ X_x`. For `x ≠ y` in `A`, the sets
    `X = X_x` and `Y = X_y` meet in `A \ {x, y} ≠ ∅`, and `A ⊆ X ∪ Y` lies in neither of them. So
    `|F[X ∪ Y]| ≥ |F[X]| + |F[Y]| - |F[X ∩ Y]| + 1 ≥ |X ∪ Y|`, a contradiction. A colouring of the
    shrunk family also works for `F`.
  - Otherwise every member has exactly two elements, so `F` is a graph with fewer edges than
    vertices, and some vertex `v` lies in exactly one edge `vw` (`exists_leaf`). Colour `F \ {vw}`
    by induction, then recolour `v` against `w`.
-/

namespace ErdosSwarm.Erdos1022Lovasz

open Finset

/-- `F` is sparse: every nonempty `X` contains fewer than `|X|` members of `F`. -/
def Sparse (F : Finset (Finset ℕ)) : Prop :=
  ∀ X : Finset ℕ, X.Nonempty → #(F.filter (· ⊆ X)) < #X

theorem Sparse.mono {F G : Finset (Finset ℕ)} (h : Sparse F) (hGF : G ⊆ F) : Sparse G :=
  fun X hX => lt_of_le_of_lt (card_le_card (filter_subset_filter _ hGF)) (h X hX)

/-- The key step: a member with at least three elements can lose one element, keeping the family
sparse. -/
theorem exists_sparse_shrink {F : Finset (Finset ℕ)} (hF : Sparse F) {A : Finset ℕ} (hA : A ∈ F)
    (h3 : 3 ≤ #A) : ∃ x ∈ A, Sparse (insert (A.erase x) (F.erase A)) := by
  by_contra! hcon
  -- every `x ∈ A` has a tight set `X_x` containing `A \ {x}` but not `x`
  have tight : ∀ x ∈ A, ∃ X : Finset ℕ, X.Nonempty ∧ A.erase x ⊆ X ∧ x ∉ X ∧
      #X ≤ #(F.filter (· ⊆ X)) + 1 := by
    intro x hx
    obtain ⟨X, hXne, hX⟩ : ∃ X : Finset ℕ, X.Nonempty ∧
        #X ≤ #((insert (A.erase x) (F.erase A)).filter (· ⊆ X)) := by
      have := hcon x hx
      simp only [Sparse, not_forall, not_lt] at this
      obtain ⟨X, hXne, hX⟩ := this
      exact ⟨X, hXne, hX⟩
    have hlt := hF X hXne
    have hins : #((insert (A.erase x) (F.erase A)).filter (· ⊆ X)) ≤
        #((F.erase A).filter (· ⊆ X)) + 1 := by
      rw [filter_insert]
      split_ifs
      · exact card_insert_le _ _
      · omega
    have herase : #((F.erase A).filter (· ⊆ X)) ≤ #(F.filter (· ⊆ X)) :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    have hsub : A.erase x ⊆ X := by
      by_contra hn
      rw [filter_insert, if_neg hn] at hX
      omega
    have hnA : ¬ A ⊆ X := by
      intro hAX
      have h1 : #((F.erase A).filter (· ⊆ X)) + 1 = #(F.filter (· ⊆ X)) := by
        rw [filter_erase]
        exact card_erase_add_one (mem_filter.2 ⟨hA, hAX⟩)
      omega
    refine ⟨X, hXne, hsub, fun hxX => hnA ?_, by omega⟩
    intro a ha
    by_cases hax : a = x
    · exact hax ▸ hxX
    · exact hsub (mem_erase.2 ⟨hax, ha⟩)
  -- pick three distinct elements `x, y, z` of `A`
  obtain ⟨x, hx⟩ : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < #A) x
  obtain ⟨z, hz, hzxy⟩ : ∃ z ∈ A, z ≠ x ∧ z ≠ y := by
    have : 0 < #((A.erase x).erase y) := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hyx, hy⟩), card_erase_of_mem hx]
      omega
    obtain ⟨z, hz⟩ := card_pos.1 this
    simp only [mem_erase] at hz
    exact ⟨z, hz.2.2, hz.2.1, hz.1⟩
  obtain ⟨X, -, hAX, hxX, hXt⟩ := tight x hx
  obtain ⟨Y, -, hAY, hyY, hYt⟩ := tight y hy
  have hzX : z ∈ X := hAX (mem_erase.2 ⟨hzxy.1, hz⟩)
  have hzY : z ∈ Y := hAY (mem_erase.2 ⟨hzxy.2, hz⟩)
  have hAXY : A ⊆ X ∪ Y := by
    intro a ha
    by_cases hax : a = x
    · subst hax; exact mem_union_right _ (hAY (mem_erase.2 ⟨hyx.symm, ha⟩))
    · exact mem_union_left _ (hAX (mem_erase.2 ⟨hax, ha⟩))
  set P := F.filter (· ⊆ X)
  set Q := F.filter (· ⊆ Y)
  have hPQ : P ∩ Q = F.filter (· ⊆ X ∩ Y) := by
    ext B; simp only [P, Q, mem_inter, mem_filter, subset_inter_iff]; tauto
  have hcapt : #(P ∩ Q) < #(X ∩ Y) := hPQ ▸ hF _ ⟨z, mem_inter.2 ⟨hzX, hzY⟩⟩
  have hAPQ : A ∉ P ∪ Q := by
    simp only [mem_union, mem_filter, P, Q, not_or, not_and]
    exact ⟨fun _ h => hxX (h hx), fun _ h => hyY (h hy)⟩
  have hcup : insert A (P ∪ Q) ⊆ F.filter (· ⊆ X ∪ Y) := by
    intro B hB
    rcases mem_insert.1 hB with rfl | hB
    · exact mem_filter.2 ⟨hA, hAXY⟩
    · rcases mem_union.1 hB with hB | hB
      · exact mem_filter.2 ⟨(mem_filter.1 hB).1, (mem_filter.1 hB).2.trans subset_union_left⟩
      · exact mem_filter.2 ⟨(mem_filter.1 hB).1, (mem_filter.1 hB).2.trans subset_union_right⟩
  have h1 := card_le_card hcup
  rw [card_insert_of_notMem hAPQ] at h1
  have h2 := hF (X ∪ Y) ⟨z, mem_union_left _ hzX⟩
  have h3 := card_union_add_card_inter P Q
  have h4 := card_union_add_card_inter X Y
  omega

/-- In a sparse graph with at least one edge, some vertex lies in exactly one edge. -/
theorem exists_leaf {F : Finset (Finset ℕ)} (hF : Sparse F) (hne : F.Nonempty)
    (h2 : ∀ A ∈ F, #A = 2) : ∃ v, ∃ e ∈ F, v ∈ e ∧ ∀ e' ∈ F, v ∈ e' → e' = e := by
  set V := F.biUnion id
  have hV : V.Nonempty := by
    obtain ⟨A, hA⟩ := hne
    obtain ⟨a, ha⟩ := card_pos.1 (by rw [h2 A hA]; omega : 0 < #A)
    exact ⟨a, mem_biUnion.2 ⟨A, hA, ha⟩⟩
  have hFV : F.filter (· ⊆ V) = F := by
    refine filter_true_of_mem fun A hA => ?_
    intro a ha
    exact mem_biUnion.2 ⟨A, hA, ha⟩
  have hcard : #F < #V := hFV ▸ hF V hV
  have hsum : ∑ t ∈ F, #(V ∩ t) = 2 * #F := by
    rw [card_eq_sum_ones F, mul_sum, mul_one]
    refine sum_congr rfl fun A hA => ?_
    rw [← h2 A hA]
    congr 1
    exact inter_eq_right.2 fun a ha => mem_biUnion.2 ⟨A, hA, ha⟩
  obtain ⟨v, hv, hvdeg⟩ : ∃ v ∈ V, #(F.filter (v ∈ ·)) < 2 := by
    by_contra! hcon
    have := le_sum_card_inter (s := V) (B := F) (n := 2) hcon
    omega
  obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
  have hpos : 0 < #(F.filter (v ∈ ·)) := card_pos.2 ⟨e, mem_filter.2 ⟨he, hve⟩⟩
  obtain ⟨e₀, he₀⟩ := card_eq_one.1 (by omega : #(F.filter (v ∈ ·)) = 1)
  have hee : e = e₀ := by
    have : e ∈ F.filter (v ∈ ·) := mem_filter.2 ⟨he, hve⟩
    rw [he₀] at this
    exact mem_singleton.1 this
  refine ⟨v, e, he, hve, fun e' he' hve' => ?_⟩
  have : e' ∈ F.filter (v ∈ ·) := mem_filter.2 ⟨he', hve'⟩
  rw [he₀] at this
  exact (mem_singleton.1 this).trans hee.symm

theorem sum_insert_le' (F : Finset (Finset ℕ)) (B : Finset ℕ) :
    ∑ C ∈ insert B F, #C ≤ #B + ∑ C ∈ F, #C := by
  by_cases hB : B ∈ F
  · rw [insert_eq_of_mem hB]; omega
  · rw [sum_insert hB]

/-- Lovász: a sparse family of sets of size `≥ 2` has property B. -/
theorem hasPropertyB_of_sparse (n : ℕ) : ∀ F : Finset (Finset ℕ), ∑ A ∈ F, #A ≤ n →
    (∀ A ∈ F, 2 ≤ #A) → Sparse F → F.HasPropertyB := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hsum hF2 hF
  by_cases h3 : ∃ A ∈ F, 3 ≤ #A
  · obtain ⟨A, hA, hA3⟩ := h3
    obtain ⟨x, hx, hsp⟩ := exists_sparse_shrink hF hA hA3
    have hcardx : #(A.erase x) + 1 = #A := card_erase_add_one hx
    have hsumF := sum_erase_add F (fun C => #C) hA
    have hsum' := sum_insert_le' (F.erase A) (A.erase x)
    obtain ⟨f, hf⟩ := ih (∑ C ∈ insert (A.erase x) (F.erase A), #C) (by omega) _ le_rfl
      (by
        intro B hB
        rcases mem_insert.1 hB with rfl | hB
        · omega
        · exact hF2 B (mem_of_mem_erase hB)) hsp
    refine ⟨f, fun B hB => ?_⟩
    by_cases hBA : B = A
    · subst hBA
      obtain ⟨a, ha, b, hb, hab⟩ := hf _ (mem_insert_self _ _)
      exact ⟨a, mem_of_mem_erase ha, b, mem_of_mem_erase hb, hab⟩
    · exact hf B (mem_insert_of_mem (mem_erase.2 ⟨hBA, hB⟩))
  · push Not at h3
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp⟩
    have hF2' : ∀ A ∈ F, #A = 2 := fun A hA => by have := hF2 A hA; have := h3 A hA; omega
    obtain ⟨v, e, he, hve, huniq⟩ := exists_leaf hF hne hF2'
    obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by rw [hF2' e he]; omega : 1 < #e) v
    have hsumF := sum_erase_add F (fun C => #C) he
    have he2 := hF2' e he
    obtain ⟨f, hf⟩ := ih (∑ C ∈ F.erase e, #C) (by omega) _ le_rfl
      (fun B hB => hF2 B (mem_of_mem_erase hB)) (hF.mono (erase_subset _ _))
    refine ⟨fun u => if u = v then f w + 1 else f u, fun B hB => ?_⟩
    by_cases hBe : B = e
    · subst hBe
      refine ⟨v, hve, w, hw, ?_⟩
      simp only [if_neg hwv]
      intro h
      have : (f w + 1 : Fin 2) ≠ f w := by
        generalize f w = a; revert a; decide
      exact this h
    · have hvB : v ∉ B := fun h => hBe (huniq B hB h)
      obtain ⟨a, ha, b, hb, hab⟩ := hf B (mem_erase.2 ⟨hBe, hB⟩)
      refine ⟨a, ha, b, hb, ?_⟩
      have hav : a ≠ v := fun h => hvB (h ▸ ha)
      have hbv : b ≠ v := fun h => hvB (h ▸ hb)
      simp only [if_neg hav, if_neg hbv]
      exact hab

/-- Lovász's theorem in the form of FC: `SparseImpliesPropertyB 2 1`. -/
theorem sparseImpliesPropertyB_two_one : Erdos1022.SparseImpliesPropertyB 2 1 := by
  intro F hF2 hX
  refine hasPropertyB_of_sparse _ F le_rfl hF2 fun X hXne => ?_
  have := hX X hXne
  rw [one_mul] at this
  exact_mod_cast this

/-- The triangle. -/
def triangle : Finset (Finset ℕ) := {{0, 1}, {1, 2}, {0, 2}}

theorem two_le_card_of_mem_triangle : ∀ A ∈ triangle, 2 ≤ #A := by decide

theorem not_hasPropertyB_triangle : ¬ triangle.HasPropertyB := by
  rintro ⟨f, hf⟩
  have key : ∀ a b : ℕ, a ≠ b → ({a, b} : Finset ℕ) ∈ triangle → f a ≠ f b := by
    intro a b hab hmem
    obtain ⟨x, hx, y, hy, hxy⟩ := hf _ hmem
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hxy
    · exact fun h => hxy h.symm
    · exact absurd rfl hxy
  have h01 := key 0 1 (by decide) (by decide)
  have h12 := key 1 2 (by decide) (by decide)
  have h02 := key 0 2 (by decide) (by decide)
  revert h01 h12 h02
  generalize f 0 = a; generalize f 1 = b; generalize f 2 = c
  revert a b c; decide

theorem card_filter_triangle_le (X : Finset ℕ) : #(triangle.filter (· ⊆ X)) ≤ #X := by
  have hS : ∀ S ∈ ({0, 1, 2} : Finset ℕ).powerset, #(triangle.filter (· ⊆ S)) ≤ #S := by
    decide
  have hfil : triangle.filter (· ⊆ X) = triangle.filter (· ⊆ X ∩ {0, 1, 2}) := by
    refine filter_congr fun A hA => ?_
    rw [subset_inter_iff, iff_self_and]
    intro _
    simp only [triangle, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl <;> decide
  rw [hfil]
  exact (hS _ (mem_powerset.2 inter_subset_right)).trans (card_le_card inter_subset_left)

/-- No `c > 1` works for `t = 2`: the triangle is a counterexample. -/
theorem le_one_of_sparseImpliesPropertyB {c : ℝ} (hc : Erdos1022.SparseImpliesPropertyB 2 c) :
    c ≤ 1 := by
  by_contra! hlt
  refine not_hasPropertyB_triangle (hc triangle two_le_card_of_mem_triangle fun X hXne => ?_)
  have h1 : ((triangle.hypergraphInduce X).card : ℝ) ≤ (X.card : ℝ) := by
    exact_mod_cast card_filter_triangle_le X
  have h2 : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
  nlinarith

/-- Erdős #1022, Lovász's theorem: `c_2 = 1`. -/
theorem lovasz : IsGreatest {c : ℝ | Erdos1022.SparseImpliesPropertyB 2 c} 1 :=
  ⟨sparseImpliesPropertyB_two_one, fun _ hc => le_one_of_sparseImpliesPropertyB hc⟩

end ErdosSwarm.Erdos1022Lovasz
