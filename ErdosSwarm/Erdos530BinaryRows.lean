import ErdosSwarm.Erdos530RowWindows
import ErdosSwarm.Erdos30Lower

/-!
# The binary rows of Theorem 1 (Erdős Problem 530): the pullback lower bound

Lean version of the lower-bound half of Theorem 1 of
`experiments/erdos530/lower-middle-energy/NOTES.md` §1 for the rows
`A_k = {2 L 2^i + j : i < k, j < L}`: "an equal sum in `A_k` has equal offset sums, which lie in
`[0, 2L - 2]`, and then equal sums of two powers of two. Binary expansion determines the unordered
row pair. Consequently `2 L 2^i + j ↦ i L + j` is a bijection onto `[0, k L)` preserving equal
pair sums."

* `two_pow_add_two_pow_inj`: `2^a + 2^b = 2^c + 2^d` determines the unordered pair `{a, b}`.
* `binaryRows_sum_eq`: an equal pair sum in `A_k` has equal offset sums and the same unordered
  pair of rows.
* `exists_sidon_binaryRows`: a Sidon set `T ⊆ [0, k L)` of integers pulls back to a Sidon subset
  of `A_k` of the same size.
* `exists_sidon_binaryRows_card_h`: so `A_k` has a Sidon subset of size `h (k L)`, the largest
  size of a Sidon subset of `{1, …, k L}` (Formal Conjectures' `Erdos30.h`).
* `exists_sidon_binaryRows_of_prime`: in particular one of size `p - 1` for every prime `p` with
  `(p - 1)² ≤ k L`.
* `binaryRows_two_sided`: with `sidon_card_le_of_binaryRows`, the largest Sidon subset of `A_k`
  has size `s` with `p - 1 ≤ s ≤ √(k L) + √(k s)`.

Status. These statements are Lean-checked. The asymptotic `s(A_k) = (1 + o(1)) √(k L)` for
`k = o(L)` also needs primes `p ~ √(k L)` (the prime number theorem, not in this repository) and
the quadratic step of (1) (task t-fbb0199375); it remains a paper proof. Erdős Problem 530 is
open.
-/

namespace ErdosSwarm.Erdos530RowWindows

open Finset

private theorem two_pow_aux {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c)
    (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hac
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hcd
  have h' : 1 + 2 ^ x = 2 ^ y * (1 + 2 ^ z) := by
    have h2 : 2 ^ a * (1 + 2 ^ x) = 2 ^ a * (2 ^ y * (1 + 2 ^ z)) := by
      simp only [pow_add] at h
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h2
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have hxz : 2 ^ x = 2 ^ z := by
      rw [pow_zero] at h'
      omega
    have := Nat.pow_right_injective (le_refl 2) hxz
    omega
  · exfalso
    obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
    have hR : 2 ≤ 2 ^ y' * (1 + 2 ^ z) := by
      have h1 : 1 ≤ 2 ^ y' := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
      nlinarith
    have h'' : 1 + 2 ^ x = 2 * (2 ^ y' * (1 + 2 ^ z)) := by
      rw [h', pow_succ]
      ring
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [pow_zero] at h''
      omega
    · obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
      rw [pow_succ] at h''
      omega

/-- A sum of two powers of two determines the unordered pair of exponents. -/
theorem two_pow_add_two_pow_inj {a b c d : ℕ} (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  -- order each pair, then put the smallest exponent on the left
  wlog hab : a ≤ b generalizing a b
  · have := this (a := b) (b := a) (by omega) (by omega)
    tauto
  wlog hcd : c ≤ d generalizing c d
  · have := this (c := d) (d := c) (by omega) (by omega)
    tauto
  rcases le_total a c with hac | hca
  · exact Or.inl (two_pow_aux hab hcd hac h)
  · obtain ⟨h1, h2⟩ := two_pow_aux hcd hab hca h.symm
    exact Or.inl ⟨h1.symm, h2.symm⟩

/-- An equal pair sum in the binary rows `{2 L 2^i + j : j < L}` has equal offset sums and the
same unordered pair of rows. -/
theorem binaryRows_sum_eq {L i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : ℕ}
    (h₁ : j₁ < L) (h₂ : j₂ < L) (h₃ : j₃ < L) (h₄ : j₄ < L)
    (h : 2 * L * 2 ^ i₁ + j₁ + (2 * L * 2 ^ i₂ + j₂) = 2 * L * 2 ^ i₃ + j₃ + (2 * L * 2 ^ i₄ + j₄)) :
    j₁ + j₂ = j₃ + j₄ ∧ ((i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃)) := by
  have hL : 0 < 2 * L := by omega
  have e : (j₁ + j₂) + 2 * L * (2 ^ i₁ + 2 ^ i₂) = (j₃ + j₄) + 2 * L * (2 ^ i₃ + 2 ^ i₄) := by
    linarith
  have hmod := congrArg (· % (2 * L)) e
  simp only [Nat.add_mul_mod_self_left] at hmod
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  refine ⟨hmod, two_pow_add_two_pow_inj (Nat.eq_of_mul_eq_mul_left hL ?_)⟩
  omega

/-- The row point of `t`: row `t / L`, offset `t % L`. -/
private def enc (L t : ℕ) : ℕ := 2 * L * 2 ^ (t / L) + t % L

private theorem enc_sum {L t₁ t₂ t₃ t₄ : ℕ} (hL : 0 < L)
    (h : enc L t₁ + enc L t₂ = enc L t₃ + enc L t₄) : t₁ + t₂ = t₃ + t₄ := by
  obtain ⟨hj, hi⟩ := binaryRows_sum_eq (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) (Nat.mod_lt _ hL)
    (Nat.mod_lt _ hL) h
  have e₁ := Nat.div_add_mod t₁ L
  have e₂ := Nat.div_add_mod t₂ L
  have e₃ := Nat.div_add_mod t₃ L
  have e₄ := Nat.div_add_mod t₄ L
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at e₁
    rw [h2] at e₂
    omega
  · rw [h1] at e₁
    rw [h2] at e₂
    omega

/-- Pullback: a Sidon set of integers in `[0, k L)` gives a Sidon subset of the binary rows
`{2 L 2^i + j : i < k, j < L}` of the same size. -/
theorem exists_sidon_binaryRows {k L : ℕ} (T : Finset ℕ) (hT : IsSidon (T : Set ℕ))
    (hTsub : ∀ t ∈ T, t < k * L) :
    ∃ S : Finset ℝ,
      (∀ a ∈ S, ∃ i : ℕ, i < k ∧ ∃ j : ℕ, j < L ∧ a = 2 * (L : ℝ) * 2 ^ i + (j : ℝ)) ∧
      IsSidon (S : Set ℝ) ∧ S.card = T.card := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨∅, by simp, by simp [IsSidon], ?_⟩
    rw [card_empty, eq_comm, card_eq_zero, eq_empty_iff_forall_notMem]
    intro t ht
    have := hTsub t ht
    omega
  have hinj : Set.InjOn (fun t : ℕ => ((enc L t : ℕ) : ℝ)) (T : Set ℕ) := by
    intro t _ t' _ htt
    have h1 : enc L t = enc L t' := Nat.cast_injective (R := ℝ) htt
    have := enc_sum hL (t₁ := t) (t₂ := t) (t₃ := t') (t₄ := t') (by omega)
    omega
  refine ⟨T.image fun t : ℕ => ((enc L t : ℕ) : ℝ), ?_, ?_, card_image_of_injOn hinj⟩
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
    refine ⟨t / L, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hTsub t ht), t % L,
      Nat.mod_lt _ hL, ?_⟩
    simp only [enc]
    push_cast
    ring
  · intro a₁ ha₁ a₃ ha₃ a₂ ha₂ a₄ ha₄ hsum
    obtain ⟨t₁, ht₁, rfl⟩ := mem_image.mp (mem_coe.mp ha₁)
    obtain ⟨t₂, ht₂, rfl⟩ := mem_image.mp (mem_coe.mp ha₂)
    obtain ⟨t₃, ht₃, rfl⟩ := mem_image.mp (mem_coe.mp ha₃)
    obtain ⟨t₄, ht₄, rfl⟩ := mem_image.mp (mem_coe.mp ha₄)
    have hnat : enc L t₁ + enc L t₂ = enc L t₃ + enc L t₄ := by exact_mod_cast hsum
    rcases hT t₁ (mem_coe.mpr ht₁) t₃ (mem_coe.mpr ht₃) t₂ (mem_coe.mpr ht₂) t₄ (mem_coe.mpr ht₄)
      (enc_sum hL hnat) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- The binary rows `{2 L 2^i + j : i < k, j < L}` have a Sidon subset of size `h (k L)`, where
`h N` is the largest size of a Sidon subset of `{1, …, N}`. -/
theorem exists_sidon_binaryRows_card_h (k L : ℕ) :
    ∃ S : Finset ℝ,
      (∀ a ∈ S, ∃ i : ℕ, i < k ∧ ∃ j : ℕ, j < L ∧ a = 2 * (L : ℝ) * 2 ^ i + (j : ℝ)) ∧
      IsSidon (S : Set ℝ) ∧ S.card = _root_.Erdos30.h (k * L) := by
  obtain ⟨F, hF, hS, hcard⟩ := ErdosSwarm.Erdos30.exists_eq_h (k * L)
  have hinj : Set.InjOn (fun t : ℕ => t - 1) (F : Set ℕ) := by
    intro t ht t' ht' htt
    have h1 := (mem_Icc.mp (hF (mem_coe.mp ht))).1
    have h2 := (mem_Icc.mp (hF (mem_coe.mp ht'))).1
    have htt' : t - 1 = t' - 1 := htt
    omega
  have hTS : IsSidon ((F.image fun t : ℕ => t - 1 : Finset ℕ) : Set ℕ) := by
    intro a₁ ha₁ a₃ ha₃ a₂ ha₂ a₄ ha₄ hsum
    obtain ⟨t₁, ht₁, rfl⟩ := mem_image.mp (mem_coe.mp ha₁)
    obtain ⟨t₂, ht₂, rfl⟩ := mem_image.mp (mem_coe.mp ha₂)
    obtain ⟨t₃, ht₃, rfl⟩ := mem_image.mp (mem_coe.mp ha₃)
    obtain ⟨t₄, ht₄, rfl⟩ := mem_image.mp (mem_coe.mp ha₄)
    have h1 := (mem_Icc.mp (hF ht₁)).1
    have h2 := (mem_Icc.mp (hF ht₂)).1
    have h3 := (mem_Icc.mp (hF ht₃)).1
    have h4 := (mem_Icc.mp (hF ht₄)).1
    rcases hS t₁ (mem_coe.mpr ht₁) t₃ (mem_coe.mpr ht₃) t₂ (mem_coe.mpr ht₂) t₄ (mem_coe.mpr ht₄)
      (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨by rw [e1], by rw [e2]⟩
    · exact Or.inr ⟨by rw [e1], by rw [e2]⟩
  have hTsub : ∀ a ∈ F.image fun t : ℕ => t - 1, a < k * L := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
    have := mem_Icc.mp (hF ht)
    omega
  obtain ⟨S, hcover, hSidon, hScard⟩ := exists_sidon_binaryRows _ hTS hTsub
  exact ⟨S, hcover, hSidon, by rw [hScard, card_image_of_injOn hinj, hcard]⟩

/-- The binary rows have a Sidon subset of size `p - 1` for every prime `p` with
`(p - 1)² ≤ k L` (the note's Ruzsa-type lower bound, through the accepted
`ErdosSwarm.Erdos30.pred_prime_le_h_sq`). -/
theorem exists_sidon_binaryRows_of_prime {k L p : ℕ} (hp : p.Prime) (hpk : (p - 1) ^ 2 ≤ k * L) :
    ∃ S : Finset ℝ,
      (∀ a ∈ S, ∃ i : ℕ, i < k ∧ ∃ j : ℕ, j < L ∧ a = 2 * (L : ℝ) * 2 ^ i + (j : ℝ)) ∧
      IsSidon (S : Set ℝ) ∧ S.card = p - 1 := by
  obtain ⟨S, hcover, hSidon, hScard⟩ := exists_sidon_binaryRows_card_h k L
  have hle : p - 1 ≤ S.card := by
    rw [hScard]
    exact (ErdosSwarm.Erdos30.pred_prime_le_h_sq p hp).trans (ErdosSwarm.Erdos30.h_mono hpk)
  obtain ⟨S', hS'sub, hS'card⟩ := exists_subset_card_eq hle
  exact ⟨S', fun a ha => hcover a (hS'sub ha),
    Set.IsSidon.subset hSidon (coe_subset.mpr hS'sub), hS'card⟩

/-- Theorem 1 for the binary rows, both sides: for a prime `p` with `(p - 1)² ≤ k L` there is a
Sidon subset `S` of `{2 L 2^i + j : i < k, j < L}` with `p - 1 ≤ |S|`, and every Sidon subset
has `|S| ≤ √(k L) + √(k |S|)`. -/
theorem binaryRows_two_sided {k L p : ℕ} (hp : p.Prime) (hpk : (p - 1) ^ 2 ≤ k * L) :
    (∃ S : Finset ℝ,
      (∀ a ∈ S, ∃ i : ℕ, i < k ∧ ∃ j : ℕ, j < L ∧ a = 2 * (L : ℝ) * 2 ^ i + (j : ℝ)) ∧
      IsSidon (S : Set ℝ) ∧ p - 1 ≤ S.card) ∧
    ∀ S : Finset ℝ,
      (∀ a ∈ S, ∃ i : ℕ, i < k ∧ ∃ j : ℕ, j < L ∧ a = 2 * (L : ℝ) * 2 ^ i + (j : ℝ)) →
      IsSidon (S : Set ℝ) → (S.card : ℝ) ≤ Real.sqrt (k * L) + Real.sqrt (k * S.card) := by
  refine ⟨?_, fun S hsub hS => sidon_card_le_of_binaryRows S hS hsub⟩
  obtain ⟨S, hcover, hSidon, hScard⟩ := exists_sidon_binaryRows_of_prime hp hpk
  exact ⟨S, hcover, hSidon, hScard.ge⟩

end ErdosSwarm.Erdos530RowWindows
