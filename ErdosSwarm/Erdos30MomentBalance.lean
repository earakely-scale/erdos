import Mathlib

/-!
# Nonzero weights outside a block of vanishing pairwise moments

The first n coordinates give an invertible weighted Vandermonde product.
The other nonzero coordinates must supply the same rank. This is the
linear algebra step of the third-gap bound for Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset Matrix

open scoped Classical in
/-- Each nonzero weight in the initial block requires another outside it. -/
theorem moment_balance {K : Type*} [Field K] {n m : ℕ} (f : Fin n → K)
    (hf : Function.Injective f) (hn : n ≤ m) (w : ℕ → K) (hw : ∀ k < n, w k ≠ 0)
    (hm : ∀ i j, ∑ k ∈ range m, (f i * f j)^k * w k = 0) :
    2*n ≤ #{k ∈ range m | w k ≠ 0} := by
  let S := {k ∈ range m | w k ≠ 0}
  have hsub : range n ⊆ S := fun k hk =>
    mem_filter.mpr ⟨range_mono hn hk, hw k (mem_range.mp hk)⟩
  let R := S \ range n
  let V := vandermonde f
  let D := diagonal fun k : Fin n => w k.val
  let B : Matrix (Fin n) R K := of fun i k => f i ^ k.val
  let C : Matrix R (Fin n) K := of fun k j => -(f j ^ k.val * w k.val)
  have hdet : (V * D * Vᵀ).det ≠ 0 := by
    have hV : V.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hf
    rw [det_mul, det_mul, det_transpose, show D.det = _ from det_diagonal]
    exact mul_ne_zero (mul_ne_zero hV (prod_ne_zero_iff.mpr fun k _ => hw k k.isLt)) hV
  have hmat : V * D * Vᵀ = B * C := by
    ext i j
    let g (k : ℕ) := (f i * f j)^k * w k
    have hzero : ∑ k ∈ S, g k = 0 := by
      refine Eq.trans (sum_subset (filter_subset _ _) ?_) (hm i j)
      intro k hk hne
      have h : w k = 0 := not_ne_iff.mp fun h => hne (mem_filter.mpr ⟨hk,h⟩)
      simp [g,h]
    have he : ∑ k ∈ range n, g k = -∑ k ∈ R, g k :=
      eq_neg_of_add_eq_zero_right ((sum_sdiff hsub).trans hzero)
    rw [← Fin.sum_univ_eq_sum_range, ← sum_attach R, ← sum_neg_distrib] at he
    rw [mul_apply, mul_apply]
    convert he using 1
    · apply sum_congr rfl
      intro k _
      simp only [V,D,mul_diagonal,transpose_apply,vandermonde_apply,g,mul_pow]
      ring
    · change (∑ k ∈ R.attach, B i k * C k j) = _
      apply sum_congr rfl
      intro k _
      simp only [B,C,of_apply,g,mul_pow]
      ring
  have h := (rank_mul_le_left B C).trans (rank_le_card_width B)
  rw [← hmat, rank_of_det_ne_zero hdet, Fintype.card_fin, Fintype.card_coe,
    show R = S \ range n from rfl, card_sdiff_of_subset hsub, card_range] at h
  change 2*n ≤ S.card
  omega

open scoped Classical in
/-- A block accounting for more than half the nonzero weights must
be longer than the number of moments of half the given degree. -/
theorem cyclic_moment_balance {K : Type*} [Field K] {q e n : ℕ} {t : K}
    (ht : IsPrimitiveRoot t (q^2+q+1)) (he : e ≤ q) (hn : n ≤ q^2+q+1)
    (w : ℕ → K) (hw : ∀ k < n, w k ≠ 0)
    (hcard : #{k ∈ range (q^2+q+1) | w k ≠ 0} < 2*n)
    (hm : ∀ u v : ℕ, u+v ≤ 2*e →
      ∑ k ∈ range (q^2+q+1), t^((u+(q+1)*v)*k) * w k = 0) :
    (e+1)*(e+2) < 2*n := by
  by_contra! h
  let A : Finset (Σ _ : ℕ, ℕ) := (range (e+1)).sigma fun k => range (k+1)
  have ha : n ≤ A.card := by
    simp only [A, card_sigma, card_range, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    have hs := sum_range_id_mul_two (e+1)
    rw [Nat.add_sub_cancel] at hs
    nlinarith only [hs,h]
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card ↥A by simpa using ha)
  let u (i : Fin n) := (p i).val.2
  let v (i : Fin n) := (p i).val.1 - u i
  have huv (i) : u i + v i ≤ e ∧ u i + v i = (p i).val.1 := by
    have hs : ∀ a ∈ A, a.1 ≤ e ∧ a.2 ≤ a.1 := by
      rintro ⟨k,z⟩ hz
      simpa [A] using hz
    obtain ⟨h₁,h₂⟩ := hs _ (p i).property
    unfold v u
    rw [Nat.add_sub_of_le h₂]
    exact ⟨h₁,rfl⟩
  let f (i : Fin n) := t^(u i+(q+1)*v i)
  have hf : Function.Injective f := by
    intro i j hij
    have bound (k) : u k+(q+1)*v k < q^2+q+1 := by
      have := (huv k).1
      nlinarith [Nat.mul_le_mul_left q (show v k ≤ q by omega)]
    have hpow := ht.pow_inj (bound i) (bound j) hij
    have hu := congrArg (· % (q+1)) hpow
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show u i < q+1 by have := huv i; omega),
      Nat.mod_eq_of_lt (show u j < q+1 by have := huv j; omega)] at hu
    rw [hu] at hpow
    have hv := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) (Nat.add_left_cancel hpow)
    have hfst : (p i).val.1 = (p j).val.1 := by rw [← (huv i).2, ← (huv j).2, hu, hv]
    exact p.injective (Subtype.ext (Sigma.ext hfst (heq_of_eq hu)))
  apply (not_le.mpr hcard) (moment_balance f hf hn w hw ?_)
  intro i j
  have hsum := hm (u i+u j) (v i+v j) (by have := huv i; have := huv j; omega)
  simpa only [f, ← pow_add, ← pow_mul,
    show u i + (q+1)*v i + (u j + (q+1)*v j) = u i+u j + (q+1)*(v i+v j) by ring] using hsum
end ErdosSwarm.Erdos30
