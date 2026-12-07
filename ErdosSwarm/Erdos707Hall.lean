import ErdosSwarm.Erdos707MianChowla

/-!
# Erdős #707: Hall's set `{1, 3, 9, 10, 13}` and `{1, 2, 4, 8}` for prime moduli

Two more forbidden Sidon subsets, from the Baer polarity count of `Erdos707MianChowla`
(`m t = #{d ∈ D | 2d + t ∈ D}`; `m (-f) = 1` for `f ∈ D`; otherwise `m t ∈ {0, 2}` for `#D` even
and `m t ∈ {1, #D}` for `#D` odd). The count is used through one consequence,
`odd_card_and_mapsTo_of_three_le_m`: if `m t ≥ 3`, then `#D` is odd and `d ↦ 2d + t` maps `D`
into itself.

* **Hall.** For `D ⊇ {1, 3, 9, 10, 13}` take `t = -17`: `d = 9, 10, 13` give `2d - 17 = 1, 3, 9`,
  so `m (-17) ≥ 3` and `d ↦ 2d - 17` maps `D` into `D`. Hence `-15, -11 ∈ D`, and
  `(-11) - (-15) = 4 = 13 - 9` forces `-11 = 13`, i.e. `24 = 0`. As `n` is odd, `12 = 0`, so
  `13 = 1`, contradicting injectivity on `B`.
* **Prime.** For `D ⊇ {1, 2, 4, 8}`, `d = 1, 2, 4` give `m 0 ≥ 3`, so `k = #D` is odd. With
  `n = p² + p + 1 = k(k - 1) + 1` we get `k = p + 1`, so `p` is even, `p = 2` and `n = 7`; but
  `8 ≡ 1 (mod 7)`, contradicting injectivity on `B`.

## Credits

* Hall's counterexample is from Marshall Hall, Jr., *Cyclic projective planes*, Duke Math. J. 14
  (1947), 1079–1090 (paragraph after Theorem 4.3, as `{-8, -6, 0, 1, 4}`); the shift to
  `{1, 3, 9, 10, 13}` and the `{1, 2, 4, 8}` example are discussed by Alexeev and Mixon,
  *Forbidden Sidon subsets of perfect difference sets* (arXiv:2510.19804).
* The Lean proofs here are the swarm's own, reusing the polarity count of `Erdos707MianChowla`;
  they were written without consulting the Lean formalisation that Formal Conjectures links.
-/

namespace ErdosSwarm.Erdos707.MianChowla

open Finset

section Three

variable {n : ℕ} {D : Finset (ZMod n)}

/-- The modulus of a perfect difference set is odd, so halving is possible in `ZMod n`. -/
theorem two_mul_eq_zero_of_card (hcard : D.card * (D.card - 1) + 1 = n) :
    ∀ x : ZMod n, 2 * x = 0 → x = 0 := by
  refine eq_zero_of_two_mul_eq_zero ?_
  have := Nat.even_mul_pred_self D.card
  rw [← hcard]; obtain ⟨j, hj⟩ := this; omega

variable [NeZero n]

/-- Baer's count with three absolute points: if `m t ≥ 3`, then `#D` is odd and `d ↦ 2d + t`
maps `D` into itself. -/
theorem odd_card_and_mapsTo_of_three_le_m (hP : IsPDS D)
    (hodd : ∀ x : ZMod n, 2 * x = 0 → x = 0) (hcard : D.card * (D.card - 1) + 1 = n)
    {t : ZMod n} (h3 : 3 ≤ m D t) : Odd D.card ∧ ∀ d ∈ D, 2 * d + t ∈ D := by
  have ht : -t ∉ D := by
    intro h; have := m_neg hP h; rw [neg_neg] at this; omega
  have hk := m_eq_of_neg_not_mem hP hodd hcard ht
  rcases Nat.even_or_odd D.card with he | ho
  · rcases hk.1 he with h | h <;> omega
  refine ⟨ho, ?_⟩
  rcases hk.2 ho with h | h
  · omega
  have hall : D.filter (fun d => 2 * d + t ∈ D) = D :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [m] at h; omega)
  intro d hd
  rw [← hall] at hd
  exact (mem_filter.mp hd).2

end Three

/-- **Hall (1947).** No perfect difference set modulo a positive integer contains
`{1, 3, 9, 10, 13}`. -/
theorem not_isPerfectDifferenceSet_of_hall_subset (B : Set ℕ) (n : ℕ) (hn : 0 < n)
    (hA : ({1, 3, 9, 10, 13} : Set ℕ) ⊆ B) : ¬ IsPerfectDifferenceSet B n := by
  intro hB
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hinj, D, hP, hcard, hmem⟩ := exists_isPDS_of_isPerfectDifferenceSet hB
  have hodd := two_mul_eq_zero_of_card hcard
  have mem : ∀ a ∈ ({1, 3, 9, 10, 13} : Set ℕ), (a : ZMod n) ∈ D := fun a ha => hmem a (hA ha)
  have h1 : (1 : ZMod n) ∈ D := by simpa using mem 1 (by simp)
  have h3 : (3 : ZMod n) ∈ D := by simpa using mem 3 (by simp)
  have h9 : (9 : ZMod n) ∈ D := by simpa using mem 9 (by simp)
  have h10 : (10 : ZMod n) ∈ D := by simpa using mem 10 (by simp)
  have h13 : (13 : ZMod n) ∈ D := by simpa using mem 13 (by simp)
  have hne : ∀ a ∈ ({1, 3, 9, 10, 13} : Set ℕ), ∀ b ∈ ({1, 3, 9, 10, 13} : Set ℕ), a ≠ b →
      (a : ZMod n) ≠ (b : ZMod n) := fun a ha b hb hab h => hab (hinj (hA ha) (hA hb) h)
  have n910 : (9 : ZMod n) ≠ 10 := by simpa using hne 9 (by simp) 10 (by simp) (by decide)
  have n913 : (9 : ZMod n) ≠ 13 := by simpa using hne 9 (by simp) 13 (by simp) (by decide)
  have n1013 : (10 : ZMod n) ≠ 13 := by simpa using hne 10 (by simp) 13 (by simp) (by decide)
  have n131 : (13 : ZMod n) ≠ 1 := by simpa using hne 13 (by simp) 1 (by simp) (by decide)
  -- `m (-17) ≥ 3` from `9, 10, 13`
  have hm : 3 ≤ m D (-17) := by
    have hsub : ({9, 10, 13} : Finset (ZMod n)) ⊆ D.filter fun d => 2 * d + -17 ∈ D := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [mem_filter]
      rcases hx with rfl | rfl | rfl
      · refine ⟨h9, ?_⟩
        have e : (2 : ZMod n) * 9 + -17 = 1 := by ring
        rw [e]; exact h1
      · refine ⟨h10, ?_⟩
        have e : (2 : ZMod n) * 10 + -17 = 3 := by ring
        rw [e]; exact h3
      · refine ⟨h13, ?_⟩
        have e : (2 : ZMod n) * 13 + -17 = 9 := by ring
        rw [e]; exact h9
    have := card_le_card hsub
    rwa [card_eq_three.mpr ⟨9, 10, 13, n910, n913, n1013, rfl⟩] at this
  -- `d ↦ 2d - 17` maps `D` into itself
  obtain ⟨-, hmaps⟩ := odd_card_and_mapsTo_of_three_le_m hP hodd hcard hm
  have h15 : (-15 : ZMod n) ∈ D := by
    have e : (2 : ZMod n) * 1 + -17 = -15 := by ring
    rw [← e]; exact hmaps 1 h1
  have h11 : (-11 : ZMod n) ∈ D := by
    have e : (2 : ZMod n) * 3 + -17 = -11 := by ring
    rw [← e]; exact hmaps 3 h3
  have hne' : (-11 : ZMod n) ≠ -15 := by
    intro h; apply n913; linear_combination -h
  -- `(-11) - (-15) = 13 - 9`
  have huniq := hP.unique_sub _ h11 _ h15 _ h13 _ h9 hne' (by ring)
  have h12 : (12 : ZMod n) = 0 := hodd 12 (by linear_combination -huniq.1)
  exact n131 (by linear_combination h12)

/-- No perfect difference set modulo `p ^ 2 + p + 1`, `p` prime, contains `{1, 2, 4, 8}`. -/
theorem not_isPerfectDifferenceSet_of_prime (B : Set ℕ) (p : ℕ) (hp : _root_.Prime p)
    (hA : ({1, 2, 4, 8} : Set ℕ) ⊆ B) : ¬ IsPerfectDifferenceSet B (p ^ 2 + p + 1) := by
  intro hB
  obtain ⟨n, hn⟩ : ∃ n, n = p ^ 2 + p + 1 := ⟨_, rfl⟩
  rw [← hn] at hB
  have : NeZero n := ⟨by rw [hn]; positivity⟩
  obtain ⟨hinj, D, hP, hcard, hmem⟩ := exists_isPDS_of_isPerfectDifferenceSet hB
  have hodd := two_mul_eq_zero_of_card hcard
  have mem : ∀ a ∈ ({1, 2, 4, 8} : Set ℕ), (a : ZMod n) ∈ D := fun a ha => hmem a (hA ha)
  have h1 : (1 : ZMod n) ∈ D := by simpa using mem 1 (by simp)
  have h2 : (2 : ZMod n) ∈ D := by simpa using mem 2 (by simp)
  have h4 : (4 : ZMod n) ∈ D := by simpa using mem 4 (by simp)
  have h8 : (8 : ZMod n) ∈ D := by simpa using mem 8 (by simp)
  have hne : ∀ a ∈ ({1, 2, 4, 8} : Set ℕ), ∀ b ∈ ({1, 2, 4, 8} : Set ℕ), a ≠ b →
      (a : ZMod n) ≠ (b : ZMod n) := fun a ha b hb hab h => hab (hinj (hA ha) (hA hb) h)
  have n12 : (1 : ZMod n) ≠ 2 := by simpa using hne 1 (by simp) 2 (by simp) (by decide)
  have n14 : (1 : ZMod n) ≠ 4 := by simpa using hne 1 (by simp) 4 (by simp) (by decide)
  have n24 : (2 : ZMod n) ≠ 4 := by simpa using hne 2 (by simp) 4 (by simp) (by decide)
  have n18 : (1 : ZMod n) ≠ 8 := by simpa using hne 1 (by simp) 8 (by simp) (by decide)
  -- `m 0 ≥ 3` from `1, 2, 4`
  have hm : 3 ≤ m D 0 := by
    have hsub : ({1, 2, 4} : Finset (ZMod n)) ⊆ D.filter fun d => 2 * d + 0 ∈ D := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [mem_filter, add_zero]
      rcases hx with rfl | rfl | rfl
      · exact ⟨h1, by simpa using h2⟩
      · exact ⟨h2, by norm_num; exact h4⟩
      · exact ⟨h4, by norm_num; exact h8⟩
    have := card_le_card hsub
    rwa [card_eq_three.mpr ⟨1, 2, 4, n12, n14, n24, rfl⟩] at this
  obtain ⟨hk, -⟩ := odd_card_and_mapsTo_of_three_le_m hP hodd hcard hm
  -- `k (k - 1) = p (p + 1)` gives `k = p + 1`
  have hkp : D.card = p + 1 := by
    have hk1 : 1 ≤ D.card := card_pos.mpr ⟨1, h1⟩
    obtain ⟨j, hj⟩ : ∃ j, D.card = j + 1 := ⟨D.card - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel, hn] at hcard
    have hjp : j = p := by
      rcases lt_trichotomy j p with h | h | h
      · have : j + 1 ≤ p := h
        nlinarith
      · exact h
      · have : p + 1 ≤ j := h
        nlinarith
    omega
  have hp2 : p = 2 := by
    rw [hkp] at hk
    obtain ⟨c, hc⟩ := hk
    exact ((Nat.prime_iff.mpr hp).even_iff).mp ⟨c, by omega⟩
  have h7 : ((7 : ℕ) : ZMod n) = 0 := by
    rw [CharP.cast_eq_zero_iff (ZMod n) n]
    exact ⟨1, by rw [hn, hp2]; norm_num⟩
  push_cast at h7
  exact n18 (by linear_combination -h7)

/-- `{1, 3, 9, 10, 13}` is a Sidon set. -/
theorem isSidon_hall : IsSidon ({1, 3, 9, 10, 13} : Set ℕ) := by
  have e : ({1, 3, 9, 10, 13} : Set ℕ) = ((({1, 3, 9, 10, 13} : Finset ℕ)) : Set ℕ) := by simp
  rw [e]
  unfold IsSidon
  simp only [Finset.mem_coe]
  decide

/-- `{1, 2, 4, 8}` is a Sidon set. -/
theorem isSidon_one_two_four_eight : IsSidon ({1, 2, 4, 8} : Set ℕ) := by
  have e : ({1, 2, 4, 8} : Set ℕ) = ((({1, 2, 4, 8} : Finset ℕ)) : Set ℕ) := by simp
  rw [e]
  unfold IsSidon
  simp only [Finset.mem_coe]
  decide

end ErdosSwarm.Erdos707.MianChowla
