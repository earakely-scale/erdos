import ErdosSwarm.WeakSidon
import ErdosSwarm.Erdos30Windows

/-!
# The window energy of a weak Sidon set

For `A ⊆ ℕ` finite and `T ≥ 1`, let `c(x) = #{a ∈ A : x < a ≤ x + T}`. If `A` is weak Sidon then
`Σ_{x ∈ [-T, max A]} c(x)² ≤ |A|·T + T(T - 1) + 2|A|·T`
(experiments/erdos530/upper-weak/NOTES.md, "Differences and window counts").

Proof: `c(x)² = c(x) + #{(a, b) : a ≠ b both in the window at x}`. The first terms sum to `|A|·T`.
A triple `(x, a, b)` maps to `(a - x, b - x)`, a pair of distinct elements of `[1, T]`. The fibre over
`(i, j)` injects (by `a`) into the representations of `d = i - j`, so it has at most `r(d) ≤ 2`
elements, and at most one unless `d` is a repeated difference. There are at most `2|A|` repeated
nonzero differences (`|A|` positive ones and their negatives), and each is `i - j` for at most `T`
pairs `(i, j)`. So the triples number at most `T(T - 1) + 2|A|·T`.
-/

namespace ErdosSwarm

open Finset

/-- `r(-d) = r(d)`: the shift `u ↦ u + d` matches the representations. -/
private theorem card_filter_sub_neg (S : Finset ℤ) (d : ℤ) :
    (S.filter fun u => u - -d ∈ S).card = (S.filter fun u => u - d ∈ S).card := by
  apply Finset.card_nbij' (fun u => u + d) (fun u => u - d)
  · intro u hu
    simp only [coe_filter, Set.mem_ofPred_eq] at hu ⊢
    exact ⟨by simpa using hu.2, by simpa using hu.1⟩
  · intro u hu
    simp only [coe_filter, Set.mem_ofPred_eq] at hu ⊢
    exact ⟨hu.2, by simpa using hu.1⟩
  · intro u _
    simp
  · intro u _
    simp

/-- Weak Sidon passes from `ℕ` to its image in `ℤ`. -/
private theorem isWeakSidon_image_cast {A : Finset ℕ} (hA : IsWeakSidon (A : Set ℕ)) :
    IsWeakSidon ((A.image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) := by
  intro a ha b hb c hc d hd hab hcd hsum
  simp only [coe_image, Set.mem_image, mem_coe] at ha hb hc hd
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  obtain ⟨c, hc, rfl⟩ := hc
  obtain ⟨d, hd, rfl⟩ := hd
  have := hA a ha b hb c hc d hd (by exact_mod_cast hab) (by exact_mod_cast hcd)
    (by exact_mod_cast hsum)
  omega

/-- A positive difference has at most two starting points in a weak Sidon set of naturals. -/
theorem IsWeakSidon.card_filter_add_mem_le_two {S : Finset ℕ} (hS : IsWeakSidon (S : Set ℕ))
    {d : ℕ} (hd : 0 < d) : (S.filter fun a => a + d ∈ S).card ≤ 2 := by
  let Z := S.image (Nat.cast : ℕ → ℤ)
  have hZ : IsWeakSidon (Z : Set ℤ) := isWeakSidon_image_cast hS
  refine le_trans ?_ (hZ.card_filter_sub_mem_le_two (d := -(d : ℤ)) (by omega))
  apply card_le_card_of_injOn (Nat.cast : ℕ → ℤ)
  · intro a ha
    obtain ⟨haS, had⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ haS, by
      simpa [Z] using mem_image_of_mem (Nat.cast : ℕ → ℤ) had⟩
  · exact Nat.cast_injective.injOn

/-- The repeated positive differences of `S`. -/
private def repPos (S : Finset ℤ) : Finset ℤ :=
  ((S ×ˢ S).image fun p => p.1 - p.2).filter fun d =>
    0 < d ∧ (S.filter fun u => u - d ∈ S).card = 2

/-- The repeated nonzero differences of `S`, positive and negative. -/
private def rep (S : Finset ℤ) : Finset ℤ :=
  repPos S ∪ (repPos S).image Neg.neg

private theorem card_rep_le {S : Finset ℤ} (hS : IsWeakSidon (S : Set ℤ)) :
    (rep S).card ≤ 2 * S.card := by
  have h := hS.card_repeated_diff_le
  calc (rep S).card ≤ (repPos S).card + ((repPos S).image Neg.neg).card := card_union_le _ _
    _ ≤ (repPos S).card + (repPos S).card := Nat.add_le_add_left card_image_le _
    _ ≤ 2 * S.card := by unfold repPos; omega

private theorem mem_rep {S : Finset ℤ} {d : ℤ} (hd : d ≠ 0)
    (hr : (S.filter fun u => u - d ∈ S).card = 2) : d ∈ rep S := by
  obtain ⟨u, hu⟩ : (S.filter fun u => u - d ∈ S).Nonempty := card_pos.mp (by omega)
  rw [mem_filter] at hu
  rcases lt_or_gt_of_ne hd with h | h
  · apply mem_union_right
    rw [mem_image]
    refine ⟨-d, ?_, by simp⟩
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(u - d, u), mem_product.mpr ⟨hu.2, hu.1⟩, by simp⟩,
      by omega, ?_⟩
    rw [card_filter_sub_neg]
    exact hr
  · apply mem_union_left
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(u, u - d), mem_product.mpr ⟨hu.1, hu.2⟩, by simp⟩, h, hr⟩

-- `hT` is part of the requested statement; the bound also holds for `T = 0`.
set_option linter.unusedVariables false in
theorem weak_window_energy_le (A : Finset ℕ) (hA : IsWeakSidon (A : Set ℕ)) (T : ℕ)
    (hT : 1 ≤ T) :
    ∑ x ∈ Finset.Icc (-(T : ℤ)) (A.sup id : ℕ),
      ((A.filter fun a : ℕ => x < a ∧ (a : ℤ) ≤ x + T).card : ℤ) ^ 2
      ≤ A.card * T + T * (T - 1) + 2 * A.card * T := by
  classical
  set W := Finset.Icc (-(T : ℤ)) (A.sup id : ℕ)
  set F : ℤ → Finset ℕ := fun x => A.filter fun a : ℕ => x < a ∧ (a : ℤ) ≤ x + T with hF
  set S : Finset ℤ := A.image (Nat.cast : ℕ → ℤ) with hSdef
  have hS : IsWeakSidon (S : Set ℤ) := isWeakSidon_image_cast hA
  have hScard : S.card = A.card := card_image_of_injective _ Nat.cast_injective
  -- c² = c + #offDiag
  have hsq : ∀ x, ((F x).card : ℤ) ^ 2 = (F x).card + ((F x).offDiag.card : ℤ) := by
    intro x
    rw [Finset.offDiag_card]
    have : (F x).card ≤ (F x).card * (F x).card := Nat.le_mul_self _
    push_cast [this]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hsq x), Finset.sum_add_distrib, Erdos30.sum_window_card]
  set Tr := W.sigma fun x => (F x).offDiag with hTr
  set P := (Finset.Icc (1 : ℤ) T).offDiag with hP
  set g : (Σ _ : ℤ, ℕ × ℕ) → ℤ × ℤ := fun t => ((t.2.1 : ℤ) - t.1, (t.2.2 : ℤ) - t.1) with hg
  have h1 : ∑ x ∈ W, ((F x).offDiag.card : ℤ) = (Tr.card : ℤ) := by
    rw [hTr, Finset.card_sigma]; push_cast; rfl
  have hmaps : ∀ t ∈ Tr, g t ∈ P := by
    rintro ⟨x, a, b⟩ hp
    simp only [hTr, Finset.mem_sigma, Finset.mem_offDiag, hF, Finset.mem_filter] at hp
    simp only [hP, hg, Finset.mem_offDiag, Finset.mem_Icc]
    obtain ⟨-, ⟨-, ha1, ha2⟩, ⟨-, hb1, hb2⟩, hab⟩ := hp
    have : (a : ℤ) ≠ b := by exact_mod_cast hab
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  -- each fibre has at most `1 + [i - j repeated]` elements
  have hfib : ∀ p ∈ P, (Tr.filter fun t => g t = p).card
      ≤ 1 + if p.1 - p.2 ∈ rep S then 1 else 0 := by
    intro p hp
    have hd : p.1 - p.2 ≠ 0 := by
      have := (Finset.mem_offDiag.mp hp).2.2
      omega
    have hle : (Tr.filter fun t => g t = p).card
        ≤ (S.filter fun u => u - (p.1 - p.2) ∈ S).card := by
      apply card_le_card_of_injOn (fun t => ((t.2.1 : ℕ) : ℤ))
      · rintro ⟨x, a, b⟩ ht
        simp only [coe_filter, Set.mem_ofPred_eq, hTr, Finset.mem_sigma, Finset.mem_offDiag, hF,
          Finset.mem_filter, hg] at ht
        obtain ⟨⟨-, ⟨haA, -⟩, ⟨hbA, -⟩, -⟩, rfl⟩ := ht
        simp only [coe_filter, Set.mem_ofPred_eq, hSdef, Finset.mem_image]
        refine ⟨⟨a, haA, rfl⟩, b, hbA, by ring⟩
      · rintro ⟨x, a, b⟩ ht ⟨x', a', b'⟩ ht' heq
        simp only [coe_filter, Set.mem_ofPred_eq] at ht ht'
        have e := ht.2.trans ht'.2.symm
        simp only [hg, Prod.mk.injEq] at e heq
        have hx : x = x' := by omega
        have hb : b = b' := by omega
        have ha : a = a' := by exact_mod_cast heq
        subst hx hb ha
        rfl
    have h2 := hS.card_filter_sub_mem_le_two hd
    split_ifs with hrep
    · omega
    · have : (S.filter fun u => u - (p.1 - p.2) ∈ S).card ≠ 2 := fun h => hrep (mem_rep hd h)
      omega
  have hcount : Tr.card = ∑ p ∈ P, (Tr.filter fun t => g t = p).card :=
    card_eq_sum_card_fiberwise hmaps
  have hsum : ∑ p ∈ P, (1 + if p.1 - p.2 ∈ rep S then 1 else 0)
      = P.card + (P.filter fun p => p.1 - p.2 ∈ rep S).card := by
    rw [sum_add_distrib, sum_boole]
    simp
  have hrepP : (P.filter fun p => p.1 - p.2 ∈ rep S).card ≤ (rep S).card * T := by
    calc (P.filter fun p => p.1 - p.2 ∈ rep S).card
        ≤ (rep S ×ˢ Finset.Icc (1 : ℤ) T).card := by
          apply card_le_card_of_injOn (fun p => (p.1 - p.2, p.1))
          · intro p hp
            simp only [coe_filter, Set.mem_ofPred_eq, hP, Finset.mem_offDiag, Finset.mem_Icc] at hp
            simp only [coe_product, Set.mem_prod, mem_coe, Finset.mem_Icc]
            exact ⟨hp.2, hp.1.1⟩
          · intro p _ q _ h
            simp only [Prod.mk.injEq] at h
            ext <;> omega
      _ = (rep S).card * T := by rw [card_product, Int.card_Icc]; simp
  have hPc : P.card = T * T - T := by
    rw [hP, Finset.offDiag_card, Int.card_Icc]; simp
  have hRep := card_rep_le hS
  have hTrle : Tr.card ≤ T * T - T + 2 * A.card * T := by
    calc Tr.card ≤ ∑ p ∈ P, (1 + if p.1 - p.2 ∈ rep S then 1 else 0) := by
          rw [hcount]; exact sum_le_sum hfib
      _ = P.card + (P.filter fun p => p.1 - p.2 ∈ rep S).card := hsum
      _ ≤ T * T - T + 2 * A.card * T := by
          rw [hPc]
          have : (rep S).card * T ≤ 2 * A.card * T := Nat.mul_le_mul_right _ (hScard ▸ hRep)
          omega
  rw [h1]
  have : T ≤ T * T := Nat.le_mul_self _
  have hz : ((Tr.card : ℕ) : ℤ) ≤ ((T * T - T + 2 * A.card * T : ℕ) : ℤ) := by exact_mod_cast hTrle
  push_cast [this] at hz
  linarith

theorem weak_sidon_card_sq_mul_le (A : Finset ℕ) (hA : IsWeakSidon (A : Set ℕ)) {N T : ℕ}
    (hT : 1 ≤ T) (hAN : A ⊆ Finset.Icc 1 N) :
    A.card ^ 2 * T ≤ (N + T + 1) * (T + 3 * A.card) := by
  have hE := weak_window_energy_le A hA T hT
  have hC := Erdos30.sq_card_mul_le A T hT
  have hsup : A.sup id ≤ N := Finset.sup_le fun a ha => (Finset.mem_Icc.mp (hAN ha)).2
  have h1 : ((A.card * T : ℕ) : ℤ) ^ 2 ≤
      ((N : ℤ) + T + 1) * (A.card * T + T * (T - 1) + 2 * A.card * T) := by
    refine hC.trans ?_
    have hT' : (1 : ℤ) ≤ T := by exact_mod_cast hT
    have hnn : (0 : ℤ) ≤ A.card * T + T * (T - 1) + 2 * A.card * T := by
      nlinarith [Int.natCast_nonneg A.card]
    calc _ ≤ (((A.sup id : ℕ) : ℤ) + T + 1) * (A.card * T + T * (T - 1) + 2 * A.card * T) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (by have : ((A.sup id : ℕ) : ℤ) ≤ N := by exact_mod_cast hsup
              linarith) hnn
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have h2 : ((A.card ^ 2 * T : ℕ) : ℤ) * T ≤ (((N + T + 1) * (T + 3 * A.card) : ℕ) : ℤ) * T := by
    push_cast at h1 ⊢
    nlinarith [Int.natCast_nonneg A.card, Int.natCast_nonneg N]
  exact_mod_cast le_of_mul_le_mul_right h2 hT'

end ErdosSwarm
