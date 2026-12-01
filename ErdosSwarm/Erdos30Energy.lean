import ErdosSwarm.Erdos30Windows

/-!
# Erdős Problem 30: the window energy of a Sidon set

For `A ⊆ ℕ` finite and `T ≥ 1`, let `c(x) = #{a ∈ A : x < a ≤ x + T}`. Then
`Σ_{x ∈ [-T, max A]} c(x)² ≤ |A|·T + T(T - 1)` when `A` is Sidon.

Proof: `c(x)² = c(x) + #{(a, b) : a ≠ b both in the window at x}`. The first terms sum to `|A|·T`
(each `a` lies in exactly `T` windows). For the second, the triple `(x, a, b)` maps to the pair
`(a - x, b - x)` of distinct elements of `[1, T]`; this map is injective because `a - b` determines
`(a, b)` in a Sidon set when `a ≠ b`. So the triples number at most `T² - T`.
-/

namespace ErdosSwarm.Erdos30

theorem window_energy_le (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (T : ℕ) (hT : 1 ≤ T) :
    ∑ x ∈ Finset.Icc (-(T : ℤ)) (A.sup id : ℕ),
      ((A.filter fun a : ℕ => x < a ∧ (a : ℤ) ≤ x + T).card : ℤ) ^ 2
      ≤ A.card * T + T * (T - 1) := by
  set W := Finset.Icc (-(T : ℤ)) (A.sup id : ℕ)
  set F : ℤ → Finset ℕ := fun x => A.filter fun a : ℕ => x < a ∧ (a : ℤ) ≤ x + T with hF
  -- c² = c + #offDiag
  have hsq : ∀ x, ((F x).card : ℤ) ^ 2 = (F x).card + ((F x).offDiag.card : ℤ) := by
    intro x
    rw [Finset.offDiag_card]
    have : (F x).card ≤ (F x).card * (F x).card := Nat.le_mul_self _
    push_cast [this]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hsq x), Finset.sum_add_distrib, sum_window_card]
  -- the off-diagonal triples
  have hoff : ∑ x ∈ W, ((F x).offDiag.card : ℤ) ≤ T * (T - 1) := by
    have h1 : ∑ x ∈ W, ((F x).offDiag.card : ℤ) = ((W.sigma fun x => (F x).offDiag).card : ℤ) := by
      rw [Finset.card_sigma]; push_cast; rfl
    rw [h1]
    have hinj : ((W.sigma fun x => (F x).offDiag).card)
        ≤ ((Finset.Icc (1 : ℤ) T).offDiag).card := by
      apply Finset.card_le_card_of_injOn
        (fun p : Σ _ : ℤ, ℕ × ℕ => (((p.2.1 : ℤ) - p.1), ((p.2.2 : ℤ) - p.1)))
      · rintro ⟨x, a, b⟩ hp
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_offDiag,
          hF, Finset.mem_filter] at hp
        simp only [Finset.coe_offDiag, Set.mem_offDiag, Finset.mem_coe, Finset.mem_Icc]
        obtain ⟨-, ⟨-, ha1, ha2⟩, ⟨-, hb1, hb2⟩, hab⟩ := hp
        have : (a : ℤ) ≠ b := by exact_mod_cast hab
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨x, a, b⟩ hp ⟨x', a', b'⟩ hp' heq
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_offDiag,
          hF, Finset.mem_filter] at hp hp'
        simp only [Prod.mk.injEq] at heq
        obtain ⟨e1, e2⟩ := heq
        have hsum : a + b' = a' + b := by omega
        rcases hA a hp.2.1.1 a' hp'.2.1.1 b' hp'.2.2.1.1 b hp.2.2.1.1 hsum with h | h
        · obtain ⟨rfl, rfl⟩ := h
          have : x = x' := by omega
          subst this
          rfl
        · exact absurd h.1 hp.2.2.2
    have hc : ((Finset.Icc (1 : ℤ) T).offDiag).card = T * T - T := by
      rw [Finset.offDiag_card, Int.card_Icc]; simp
    have : T ≤ T * T := Nat.le_mul_self _
    calc (((W.sigma fun x => (F x).offDiag).card : ℕ) : ℤ)
        ≤ ((T * T - T : ℕ) : ℤ) := by exact_mod_cast hc ▸ hinj
      _ = T * (T - 1) := by push_cast [this]; ring
  linarith

end ErdosSwarm.Erdos30
