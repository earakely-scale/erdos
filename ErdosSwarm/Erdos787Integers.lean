import FormalConjectures.ErdosProblems.«787»

/-!
# Erdős Problem 787: sets of integers give the same `g(n)` as sets of reals

FC's `Erdos787.g G n` is the largest `m` such that every `n`-element `A ⊆ G` has a subset `B`
with `|B| ≥ m` and `b₁ + b₂ ∉ A` for all distinct `b₁, b₂ ∈ B`. Choi observed that one may assume
`A ⊆ ℤ`; FC states this as `erdos_787.variants.integers : g ℤ n = g ℝ n`.

* `exists_of_image` (pull-back): let `φ : G → H` be injective on `A` with
  `φ (a + b) = φ a + φ b` whenever `a, b, a + b ∈ A`. If `φ(A)` has a good subset `B'`, then
  `B = {a ∈ A | φ a ∈ B'}` is good for `A`, and `|B'| ≤ |φ(B)| ≤ |B|`. A sum `b₁ + b₂ ∈ A` of
  distinct `b₁, b₂ ∈ B` would give `φ b₁ + φ b₂ = φ (b₁ + b₂) ∈ φ(A)` with `φ b₁ ≠ φ b₂`.
* `ℤ → ℝ`: the cast is additive and injective.
* `ℝ → ℤ` (`exists_int_map`): a `ℚ`-linear `f : ℝ → ℚ` that is nonzero on the finitely many
  differences `a - a'` (`exists_linear_ne_zero`, by induction: given `f` for `S` and `g` with
  `g v ≠ 0`, the map `f + s • g` works for every `s` outside the finite set of `-f w / g w`) is
  injective on `A`. Multiplying by the product `D` of the denominators of `f(A)` and taking
  `⌊D f x⌋` gives an integer-valued map that is exactly `D f` on `A`, hence additive there.

So for each `m`, the defining conditions of `g ℤ n` and `g ℝ n` are equivalent, and the two
suprema are taken over the same set.
-/

namespace ErdosSwarm.Erdos787

open _root_.Erdos787

/-- Pull back a good subset along a map that is injective on `A` and additive on the sums that
stay in `A`. -/
theorem exists_of_image {G H : Type*} [Add G] [DecidableEq G] [Add H] [DecidableEq H]
    {A : Finset G} {φ : G → H} (hinj : Set.InjOn φ A)
    (hadd : ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A → φ (a + b) = φ a + φ b) {m : ℕ}
    (h : ∃ B' ⊆ A.image φ, m ≤ B'.card ∧ Disjoint B'.restrictedSumset (A.image φ)) :
    ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A := by
  obtain ⟨B', hB'A, hmB', hdis⟩ := h
  refine ⟨A.filter (fun a => φ a ∈ B'), Finset.filter_subset _ _, ?_, ?_⟩
  · refine hmB'.trans ((Finset.card_le_card ?_).trans (Finset.card_image_le (f := φ)))
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hB'A hy)
    exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, hy⟩, rfl⟩
  · rw [disjoint_restrictedSumset_iff] at hdis ⊢
    intro b₁ hb₁ b₂ hb₂ hne hsum
    rw [Finset.mem_filter] at hb₁ hb₂
    refine hdis _ hb₁.2 _ hb₂.2 (fun h => hne (hinj hb₁.1 hb₂.1 h)) ?_
    rw [← hadd _ hb₁.1 _ hb₂.1 hsum]
    exact Finset.mem_image_of_mem φ hsum

/-- The condition defining `g H n` transfers to `G` when every finite `A ⊆ G` has a map to `H`
that is injective on `A` and additive on the sums that stay in `A`. -/
theorem transfer {G H : Type*} [Add G] [DecidableEq G] [Add H] [DecidableEq H] {n m : ℕ}
    (hφ : ∀ A : Finset G, ∃ φ : G → H, Set.InjOn φ A ∧
      ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A → φ (a + b) = φ a + φ b)
    (h : ∀ A : Finset H, A.card = n → ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A) :
    ∀ A : Finset G, A.card = n → ∃ B ⊆ A, m ≤ B.card ∧ Disjoint B.restrictedSumset A := by
  intro A hA
  obtain ⟨φ, hinj, hadd⟩ := hφ A
  exact exists_of_image hinj hadd (h _ ((Finset.card_image_of_injOn hinj).trans hA))

/-- A `ℚ`-linear functional on `ℝ` that vanishes at none of finitely many nonzero reals. -/
theorem exists_linear_ne_zero (S : Finset ℝ) (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ v ∈ S, f v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v S hvS ih =>
    obtain ⟨f, hf⟩ := ih fun w hw => hS w (Finset.mem_insert_of_mem hw)
    obtain ⟨g, hg⟩ :=
      Module.Projective.exists_dual_ne_zero ℚ (hS v (Finset.mem_insert_self v S))
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ((insert v S).image fun w => -f w / g w)
    refine ⟨f + s • g, fun w hw h0 => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    by_cases hgw : g w = 0
    · rw [hgw, mul_zero, add_zero] at h0
      rcases Finset.mem_insert.1 hw with rfl | hw'
      · exact hg hgw
      · exact hf w hw' h0
    · refine hs (Finset.mem_image.2 ⟨w, hw, ?_⟩)
      field_simp
      linarith

/-- Every finite set of reals has an integer-valued map that is injective on it and additive on
the sums that stay in it. -/
theorem exists_int_map (A : Finset ℝ) : ∃ φ : ℝ → ℤ, Set.InjOn φ A ∧
    ∀ a ∈ A, ∀ b ∈ A, a + b ∈ A → φ (a + b) = φ a + φ b := by
  classical
  obtain ⟨f, hf⟩ := exists_linear_ne_zero (A.offDiag.image fun p => p.1 - p.2) (by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    exact sub_ne_zero.2 (Finset.mem_offDiag.1 hp).2.2)
  set D : ℕ := ∏ a ∈ A, (f a).den with hDdef
  have hD : (D : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_pos fun a _ => (f a).den_pos).ne'
  have hint : ∀ a ∈ A, ((⌊(D : ℚ) * f a⌋ : ℤ) : ℚ) = D * f a := by
    intro a ha
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun a => (f a).den) ha
    have hDk : (D : ℚ) * f a = ((k * (f a).num : ℤ) : ℚ) := by
      rw [show (D : ℚ) = ((f a).den : ℚ) * k by exact_mod_cast hk]
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    rw [hDk, Int.floor_intCast]
  refine ⟨fun x => ⌊(D : ℚ) * f x⌋, ?_, ?_⟩
  · intro a ha b hb hab
    by_contra hne
    apply hf (a - b) (Finset.mem_image.2 ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hne⟩, rfl⟩)
    have h1 := congrArg (fun z : ℤ => (z : ℚ)) hab
    simp only [hint a ha, hint b hb] at h1
    rw [map_sub, mul_left_cancel₀ hD h1, sub_self]
  · intro a ha b hb hab
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hint _ hab, hint a ha, hint b hb, map_add, mul_add]

/-- Choi's observation: sets of integers give the same `g(n)` as sets of reals. -/
theorem g_int_eq_g_real (n : ℕ) : g ℤ n = g ℝ n := by
  unfold g
  congr 1
  ext m
  exact ⟨transfer exists_int_map,
    transfer fun A => ⟨Int.cast, Int.cast_injective.injOn, fun a _ b _ _ => Int.cast_add a b⟩⟩

end ErdosSwarm.Erdos787
