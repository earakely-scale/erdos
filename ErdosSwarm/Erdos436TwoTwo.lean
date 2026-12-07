import FormalConjectures.ErdosProblems.«436»
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Erdős Problem 436: `Λ(2, 2) = 9` (Lehmer–Lehmer)

`r 2 2 p` is the least `n ≥ 1` such that `n` and `n + 1` are both nonzero quadratic residues
modulo `p`, and `Λ(2, 2)` is its limsup over primes.

* Upper bound (`r_le_nine`). Let `p ≥ 11` be prime and write `L a` for the Legendre symbol.
  If `L 2 = 1`, then `(1, 2)` is a pair of residues. If `L 5 = 1`, then `(4, 5)` is one. Otherwise
  `L 10 = L 2 · L 5 = 1`, and `(9, 10)` is one. So `r 2 2 p ≤ 9`.
* Lower bound (`r_eq_nine`). Let `p ≡ 43 (mod 840)` be prime. Then `p ≡ 3 (mod 8)`, so `2` is
  not a residue. Also `p ≡ 3 (mod 4)` and `p ≡ 1 (mod 3)`, `p ≡ 1 (mod 7)`, so by reciprocity `3`
  and `7` are not residues. And `p ≡ 3 (mod 5)` is not a square mod `5`, so `5` is not a residue.
  Each of the pairs `(1,2), …, (8,9)` contains one of `2, 3, 5, 7` or `8 = 2 · 2²`, so
  `r 2 2 p = 9`.
* By Dirichlet's theorem there are infinitely many primes `p ≡ 43 (mod 840)`, so the limsup is `9`.
-/

open Filter

namespace ErdosSwarm.Erdos436

open _root_.Erdos436

/-- For `0 < a < p`, `a` is a quadratic residue mod `p` iff its Legendre symbol is `1`. -/
theorem isPowerResidue_two_iff {p a : ℕ} [Fact p.Prime] (ha0 : 0 < a) (hap : a < p) :
    IsPowerResidue 2 p a ↔ legendreSym p a = 1 := by
  have hne : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd ha0 h
    omega
  rw [legendreSym.eq_one_iff' p hne]
  unfold IsPowerResidue
  constructor
  · rintro ⟨-, x, hx⟩
    exact ⟨x, by rw [← hx, sq]⟩
  · rintro ⟨x, hx⟩
    exact ⟨hne, x, by rw [hx, sq]⟩

/-- A witness `n` for the pair `n, n + 1` bounds `r k 2 p`. -/
theorem r_le_of_pair {k p n : ℕ} (hn : 1 ≤ n) (h0 : IsPowerResidue k p n)
    (h1 : IsPowerResidue k p (n + 1)) : r k 2 p ≤ n := by
  refine iInf₂_le n ⟨hn, fun i hi => ?_⟩
  interval_cases i
  · simpa using h0
  · exact h1

/-- If no `n < b` with `n ≥ 1` starts a pair of residues, then `b ≤ r k 2 p`. -/
theorem le_r_of_forall {k p b : ℕ}
    (h : ∀ n, 1 ≤ n → IsPowerResidue k p n → IsPowerResidue k p (n + 1) → b ≤ n) :
    (b : ℕ∞) ≤ r k 2 p := by
  refine le_iInf₂ fun n hn => ?_
  have h0 := hn.2 0 (by norm_num)
  have h1 := hn.2 1 (by norm_num)
  simp only [add_zero] at h0
  exact_mod_cast h n hn.1 h0 h1

/-- The Legendre symbol of a nonzero residue class is `±1`. -/
theorem legendreSym_eq_one_or_neg_one {p a : ℕ} [Fact p.Prime] (ha0 : 0 < a) (hap : a < p) :
    legendreSym p a = 1 ∨ legendreSym p a = -1 := by
  apply legendreSym.eq_one_or_neg_one
  rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd ha0 h
  omega

/-- **Upper bound**: for every prime `p ≥ 11`, `r 2 2 p ≤ 9`. -/
theorem r_le_nine {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) : r 2 2 p ≤ 9 := by
  have := Fact.mk hp
  have res : ∀ a : ℕ, 0 < a → a < p → legendreSym p a = 1 → IsPowerResidue 2 p a :=
    fun a ha0 hap h => (isPowerResidue_two_iff ha0 hap).2 h
  have h1 : legendreSym p ((1 : ℕ) : ℤ) = 1 := by simp [legendreSym.at_one]
  rcases legendreSym_eq_one_or_neg_one (p := p) (a := 2) (by norm_num) (by omega) with h2 | h2
  · calc r 2 2 p ≤ (1 : ℕ) := r_le_of_pair le_rfl (res 1 one_pos (by omega) h1)
          (res 2 (by norm_num) (by omega) h2)
      _ ≤ 9 := by norm_num
  rcases legendreSym_eq_one_or_neg_one (p := p) (a := 5) (by norm_num) (by omega) with h5 | h5
  · have h4 : legendreSym p ((4 : ℕ) : ℤ) = 1 := by
      have := legendreSym.mul p 2 2
      push_cast at h2 ⊢
      rw [h2] at this
      norm_num at this
      exact this
    calc r 2 2 p ≤ (4 : ℕ) := r_le_of_pair (by norm_num) (res 4 (by norm_num) (by omega) h4)
          (res 5 (by norm_num) (by omega) h5)
      _ ≤ 9 := by norm_num
  have h9 : legendreSym p ((9 : ℕ) : ℤ) = 1 := by
    rcases legendreSym_eq_one_or_neg_one (p := p) (a := 3) (by norm_num) (by omega) with h3 | h3 <;>
    · have := legendreSym.mul p 3 3
      push_cast at h3 ⊢
      rw [h3] at this
      norm_num at this
      exact this
  have h10 : legendreSym p ((10 : ℕ) : ℤ) = 1 := by
    have := legendreSym.mul p 2 5
    push_cast at h2 h5 ⊢
    rw [h2, h5] at this
    norm_num at this
    exact this
  exact_mod_cast r_le_of_pair (by norm_num) (res 9 (by norm_num) (by omega) h9)
    (res 10 (by norm_num) (by omega) h10)

/-- `3` is not a square mod `5`. -/
theorem not_isSquare_three_zmod_five : ¬ IsSquare ((3 : ℕ) : ZMod 5) := by
  unfold IsSquare
  decide

/-- **Lower bound**: for a prime `p ≡ 43 (mod 840)`, `r 2 2 p = 9`. -/
theorem r_eq_nine {p : ℕ} (hp : p.Prime) (hmod : (p : ZMod 840) = 43) : r 2 2 p = 9 := by
  have := Fact.mk hp
  have h840 : p % 840 = 43 := by
    rw [← ZMod.val_natCast, hmod]
    rfl
  have h43 : 43 ≤ p := by omega
  -- the non-residues `2, 3, 5, 7`
  have n2 : ¬ IsSquare ((2 : ℕ) : ZMod p) := by
    rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have n3 : ¬ IsSquare ((3 : ℕ) : ZMod p) := by
    have := Fact.mk Nat.prime_three
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by norm_num) (by omega),
      not_not, ← ZMod.natCast_mod, show p % 3 = 1 by omega, Nat.cast_one]
    exact ⟨1, by ring⟩
  have n7 : ¬ IsSquare ((7 : ℕ) : ZMod p) := by
    have := Fact.mk (by norm_num : Nat.Prime 7)
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by norm_num) (by omega),
      not_not, ← ZMod.natCast_mod, show p % 7 = 1 by omega, Nat.cast_one]
    exact ⟨1, by ring⟩
  have n5 : ¬ IsSquare ((5 : ℕ) : ZMod p) := by
    have := Fact.mk (by norm_num : Nat.Prime 5)
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by norm_num) (by omega),
      ← ZMod.natCast_mod, show p % 5 = 3 by omega]
    exact not_isSquare_three_zmod_five
  have l2 : legendreSym p ((2 : ℕ) : ℤ) = -1 := (legendreSym.eq_neg_one_iff' p).2 n2
  have l3 : legendreSym p ((3 : ℕ) : ℤ) = -1 := (legendreSym.eq_neg_one_iff' p).2 n3
  have l5 : legendreSym p ((5 : ℕ) : ℤ) = -1 := (legendreSym.eq_neg_one_iff' p).2 n5
  have l7 : legendreSym p ((7 : ℕ) : ℤ) = -1 := (legendreSym.eq_neg_one_iff' p).2 n7
  have l8 : legendreSym p ((8 : ℕ) : ℤ) = -1 := by
    have e := legendreSym.mul p 2 4
    have e4 := legendreSym.mul p 2 2
    push_cast at l2 ⊢
    rw [l2] at e4
    norm_num at e4
    rw [e4, l2] at e
    norm_num at e
    exact e
  -- a residue below `p` has symbol `1`
  have sym : ∀ a : ℕ, 0 < a → a < p → IsPowerResidue 2 p a → legendreSym p a = 1 :=
    fun a ha0 hap h => (isPowerResidue_two_iff ha0 hap).1 h
  apply le_antisymm
  · exact r_le_nine hp (by omega)
  · refine le_r_of_forall fun n hn h0 h1 => ?_
    by_contra hlt
    push Not at hlt
    interval_cases n
    · have := sym 2 (by norm_num) (by omega) h1; rw [l2] at this; norm_num at this
    · have := sym 2 (by norm_num) (by omega) h0; rw [l2] at this; norm_num at this
    · have := sym 3 (by norm_num) (by omega) h0; rw [l3] at this; norm_num at this
    · have := sym 5 (by norm_num) (by omega) h1; rw [l5] at this; norm_num at this
    · have := sym 5 (by norm_num) (by omega) h0; rw [l5] at this; norm_num at this
    · have := sym 7 (by norm_num) (by omega) h1; rw [l7] at this; norm_num at this
    · have := sym 7 (by norm_num) (by omega) h0; rw [l7] at this; norm_num at this
    · have := sym 8 (by norm_num) (by omega) h0; rw [l8] at this; norm_num at this

/-- `43` is a unit mod `840` (`43 · 547 = 28 · 840 + 1`). -/
theorem isUnit_43 : IsUnit (43 : ZMod 840) := IsUnit.of_mul_eq_one 547 (by decide)

/-- **Erdős #436, `Λ(2, 2) = 9`** (Lehmer–Lehmer). -/
theorem runLimsup_two_two : runLimsup 2 2 = 9 := by
  apply le_antisymm
  · refine limsup_le_of_le (h := ?_)
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 11] with p hp hpr using r_le_nine hpr hp
  · apply le_limsup_of_frequently_le'
    rw [frequently_inf_principal, frequently_atTop]
    intro a
    obtain ⟨p, hpa, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod isUnit_43 a
    exact ⟨p, hpa.le, hp, (r_eq_nine hp hmod).ge⟩

/-- FC `erdos_436.variants.two_two`. -/
theorem two_two : type_of% @_root_.Erdos436.erdos_436.variants.two_two := runLimsup_two_two

end ErdosSwarm.Erdos436
