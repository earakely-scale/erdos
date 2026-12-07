import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic
import FormalConjecturesForMathlib.Data.ZMod.PerfectDifferenceSet

/-!
# Erdős #707: `{1, 2, 4, 8, 13}` lies in no perfect difference set

Let `D ⊆ ZMod n` be a perfect difference set with `k` elements, so `k(k-1) = n - 1` and `n` is odd.
For `t : ZMod n` put `m t = #{d ∈ D | 2d + t ∈ D}`. In the cyclic projective plane with lines
`D + s`, the map `x ↦ D - x` is a polarity, and `m (2s)` is the number of its absolute points on the
line `D + s`. Baer's counting argument, done here directly in `ZMod n`:

* `∑ₜ m t = k²` and `∑ₜ (m t)² = k² + k(k-1)`;
* `m (-f) = 1` for `f ∈ D` (an absolute line carries one absolute point);
* if `-t ∉ D`, then `d ↦ d'` with `d + d' + t ∈ D` is an involution of `D` whose fixed points are
  counted by `m t`, so `m t ≡ k (mod 2)`;
* hence, for `-t ∉ D`: if `k` is even then `∑ m (m - 2) = 0` forces `m t ∈ {0, 2}`, and if `k` is
  odd then `∑ (m - 1)(m - k) = 0` forces `m t ∈ {1, k}`.

For `D ⊇ {1, 2, 4, 8, 13}`, `m 0 ≥ 3` (from `1, 2, 4`), so `0 ∉ D` and `m 0 = k`: `D` is closed
under doubling. Then `16 ∈ D` and `16 - 13 = 4 - 1`, contradicting unique differences.

## Credits

* The counterexample `{1, 2, 4, 8, 13}` and the statement that it lies in no perfect difference set
  are due to Alexeev and Mixon, *Forbidden Sidon subsets of perfect difference sets*
  (arXiv:2510.19804).
* The conjecture was first disproved by Marshall Hall, Jr., *Cyclic projective planes*, Duke Math.
  J. 14 (1947), 1079–1090, long before Erdős asked it (see the Formal Conjectures file for #707).
* The Lean proof in this file is the swarm's own. It formalises the polarity count above and was
  written without consulting the Lean formalisation that Formal Conjectures links for `erdos_707`.

`m_neg` and `m_eq_of_neg_not_mem` give the count for every `t`, so other forbidden subsets can use it.
-/

namespace ErdosSwarm.Erdos707.MianChowla

open Finset

variable {n : ℕ}

/-- A finset of `ZMod n` in which every nonzero residue is a difference of two of its elements,
in exactly one way. -/
structure IsPDS (D : Finset (ZMod n)) : Prop where
  exists_sub : ∀ x : ZMod n, x ≠ 0 → ∃ a ∈ D, ∃ b ∈ D, a - b = x
  unique_sub : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a ≠ b → a - b = c - d → a = c ∧ b = d

/-- Number of absolute points of the polarity `x ↦ D - x` on the line `D + t/2`. -/
def m (D : Finset (ZMod n)) (t : ZMod n) : ℕ := (D.filter fun d => 2 * d + t ∈ D).card

section Count

variable [NeZero n] {D : Finset (ZMod n)}

/-- Translates of `D` have `#D` elements. -/
theorem card_filter_add_mem (D : Finset (ZMod n)) (a : ZMod n) :
    (univ.filter fun t : ZMod n => a + t ∈ D).card = D.card := by
  have : (univ.filter fun t : ZMod n => a + t ∈ D) = D.image (fun e => e - a) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h; exact ⟨a + t, h, by ring⟩
    · rintro ⟨e, he, rfl⟩; simpa using he
  rw [this, card_image_of_injective _ (sub_left_injective)]

theorem sum_m (D : Finset (ZMod n)) : ∑ t, m D t = D.card * D.card := by
  calc ∑ t, m D t = ∑ t, ∑ d ∈ D, (if 2 * d + t ∈ D then 1 else 0) := by simp only [m, card_filter]
  _ = ∑ d ∈ D, ∑ t, (if 2 * d + t ∈ D then 1 else 0) := sum_comm
  _ = ∑ d ∈ D, D.card := by
      refine sum_congr rfl fun d _ => ?_
      rw [← card_filter]; exact card_filter_add_mem D (2 * d)
  _ = D.card * D.card := by rw [sum_const, smul_eq_mul]

theorem card_filter_pair (hP : IsPDS D) (hodd : ∀ x : ZMod n, 2 * x = 0 → x = 0)
    {d d' : ZMod n} (hne : d ≠ d') :
    (univ.filter fun t : ZMod n => 2 * d + t ∈ D ∧ 2 * d' + t ∈ D).card = 1 := by
  have h2 : 2 * d - 2 * d' ≠ 0 := by
    intro h; apply hne
    exact sub_eq_zero.mp (hodd (d - d') (by rw [mul_sub]; exact h))
  obtain ⟨e, he, e', he', hee⟩ := hP.exists_sub _ h2
  rw [card_eq_one]
  refine ⟨e - 2 * d, ?_⟩
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h1, h1'⟩
    have hne' : 2 * d + t ≠ 2 * d' + t := by
      intro h; apply h2; linear_combination h
    have := hP.unique_sub _ h1 _ h1' _ he _ he' hne' (by rw [hee]; ring)
    linear_combination this.1
  · rintro rfl
    refine ⟨by simpa using he, ?_⟩
    have : 2 * d' + (e - 2 * d) = e' := by linear_combination hee
    rw [this]; exact he'

theorem sum_m_sq (hP : IsPDS D) (hodd : ∀ x : ZMod n, 2 * x = 0 → x = 0) :
    ∑ t, m D t * m D t + D.card = 2 * (D.card * D.card) := by
  have hinner : ∀ d ∈ D, (∑ d' ∈ D, if d = d' then D.card else 1) + 1 = 2 * D.card := by
    intro d hd
    have hk : 1 ≤ D.card := card_pos.mpr ⟨d, hd⟩
    have : ∀ d' ∈ D, (if d = d' then D.card else 1) = 1 + (if d = d' then D.card - 1 else 0) := by
      intro d' _; split_ifs <;> omega
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq, if_pos hd, ← card_eq_sum_ones]
    omega
  have hmain : ∑ t, m D t * m D t = ∑ d ∈ D, ∑ d' ∈ D, (if d = d' then D.card else 1) := by
    calc ∑ t, m D t * m D t
        = ∑ t, ∑ d ∈ D, ∑ d' ∈ D, (if 2 * d + t ∈ D ∧ 2 * d' + t ∈ D then 1 else 0) := by
          refine sum_congr rfl fun t _ => ?_
          simp only [m, card_filter, sum_mul_sum]
          refine sum_congr rfl fun d _ => sum_congr rfl fun d' _ => ?_
          split_ifs <;> simp_all
      _ = ∑ d ∈ D, ∑ d' ∈ D, ∑ t, (if 2 * d + t ∈ D ∧ 2 * d' + t ∈ D then 1 else 0) := by
          rw [sum_comm]; refine sum_congr rfl fun d _ => ?_; rw [sum_comm]
      _ = ∑ d ∈ D, ∑ d' ∈ D, (if d = d' then D.card else 1) := by
          refine sum_congr rfl fun d _ => sum_congr rfl fun d' _ => ?_
          rw [← card_filter]
          split_ifs with h
          · subst h; simp only [and_self]; exact card_filter_add_mem D _
          · exact card_filter_pair hP hodd h
  rw [hmain, card_eq_sum_ones D, ← sum_add_distrib, ← card_eq_sum_ones D]
  rw [sum_congr rfl hinner, sum_const, smul_eq_mul]
  ring

end Count

section Polarity

variable {D : Finset (ZMod n)}

/-- An absolute line carries exactly one absolute point. -/
theorem m_neg (hP : IsPDS D) {f : ZMod n} (hf : f ∈ D) : m D (-f) = 1 := by
  rw [m, card_eq_one]
  refine ⟨f, ?_⟩
  ext d
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hd, he⟩
    by_contra hdf
    have hne : 2 * d + -f ≠ d := by intro h; apply hdf; linear_combination h
    exact hne (hP.unique_sub _ he _ hd _ hd _ hf hne (by ring)).1
  · rintro rfl
    refine ⟨hf, ?_⟩
    have : 2 * d + -d = d := by ring
    rw [this]; exact hf

/-- On a non-absolute line the absolute points are the fixed points of an involution of `D`. -/
theorem m_mod_two [NeZero n] (hP : IsPDS D) {t : ZMod n} (ht : -t ∉ D) : m D t % 2 = D.card % 2 := by
  have hpart : ∀ d ∈ D, (D.filter fun d' => d + d' + t ∈ D).card = 1 := by
    intro d hd
    have hdt : d + t ≠ 0 := by
      intro h; apply ht
      have : -t = d := by linear_combination -h
      rw [this]; exact hd
    obtain ⟨e, he, d', hd', hed⟩ := hP.exists_sub _ hdt
    rw [card_eq_one]; refine ⟨d', ?_⟩
    ext x; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, hxe⟩
      have hne : d + x + t ≠ x := by intro h; apply hdt; linear_combination h
      exact (hP.unique_sub _ hxe _ hx _ he _ hd' hne (by rw [hed]; ring)).2
    · rintro rfl
      refine ⟨hd', ?_⟩
      have : d + x + t = e := by linear_combination -hed
      rw [this]; exact he
  set P := (D ×ˢ D).filter fun p : ZMod n × ZMod n => p.1 + p.2 + t ∈ D with hPdef
  have hcardP : P.card = D.card := by
    rw [hPdef, card_filter, sum_product, card_eq_sum_ones D]
    refine sum_congr rfl fun d hd => ?_
    rw [← card_filter]; exact hpart d hd
  have hdiag : (P.filter fun p => p.1 = p.2).card = m D t := by
    rw [m]
    refine card_nbij' (fun p => p.1) (fun d => (d, d)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [hPdef, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := hp
      refine ⟨h1, ?_⟩
      rw [two_mul]; nth_rewrite 2 [h4]; exact h3
    · intro d hd
      simp only [hPdef, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hd ⊢
      refine ⟨⟨⟨hd.1, hd.1⟩, ?_⟩, trivial⟩
      rw [← two_mul]; exact hd.2
    · intro p hp
      simp only [hPdef, coe_filter, mem_filter, Set.mem_ofPred_eq] at hp
      ext
      · rfl
      · exact hp.2
    · intro d _; rfl
  have hoff : 2 ∣ (P.filter fun p => p.1 ≠ p.2).card := by
    set Q := P.filter fun p => p.1 ≠ p.2 with hQ
    have hswap : ∀ p ∈ Q, p.swap ∈ Q := by
      intro p hp
      simp only [hQ, hPdef, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
      refine ⟨⟨⟨h2, h1⟩, ?_⟩, Ne.symm h4⟩
      rw [add_comm p.2 p.1]; exact h3
    have hval : ∀ p ∈ Q, p.1.val ≠ p.2.val := by
      intro p hp h
      have := (mem_filter.mp hp).2
      exact this (ZMod.val_injective n h)
    rw [← card_filter_add_card_filter_not (s := Q)
      (fun p : ZMod n × ZMod n => p.1.val < p.2.val)]
    have : (Q.filter fun p => ¬ p.1.val < p.2.val).card
        = (Q.filter fun p => p.1.val < p.2.val).card := by
      refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
      · intro p hp
        simp only [coe_filter, Set.mem_ofPred_eq] at hp ⊢
        refine ⟨hswap p hp.1, ?_⟩
        have := hval p hp.1
        simp only [Prod.fst_swap, Prod.snd_swap]; omega
      · intro p hp
        simp only [coe_filter, Set.mem_ofPred_eq] at hp ⊢
        refine ⟨hswap p hp.1, ?_⟩
        simp only [Prod.fst_swap, Prod.snd_swap]; omega
      · intro p _; rfl
      · intro p _; rfl
    rw [this]; exact ⟨_, (two_mul _).symm⟩
  have hsplit := card_filter_add_card_filter_not (s := P)
    (fun p : ZMod n × ZMod n => p.1 = p.2)
  beta_reduce at hsplit
  rw [hdiag, hcardP] at hsplit
  obtain ⟨c, hc⟩ := hoff
  simp only [ne_eq] at hc
  omega

variable [NeZero n]

/-- Baer's count on a non-absolute line: if `-t ∉ D`, then `m t ∈ {0, 2}` when `#D` is even and
`m t ∈ {1, #D}` when `#D` is odd. -/
theorem m_eq_of_neg_not_mem (hP : IsPDS D) (hodd : ∀ x : ZMod n, 2 * x = 0 → x = 0)
    (hcard : D.card * (D.card - 1) + 1 = n) {t : ZMod n} (ht : -t ∉ D) :
    (Even D.card → m D t = 0 ∨ m D t = 2) ∧ (Odd D.card → m D t = 1 ∨ m D t = D.card) := by
  set k := D.card with hkdef
  have hm1 : ∀ s ∈ univ.filter (fun s : ZMod n => -s ∈ D), m D s = 1 := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have := m_neg hP hs; rwa [neg_neg] at this
  have hcardneg : (univ.filter fun s : ZMod n => -s ∈ D).card = k := by
    refine card_nbij' (fun s => -s) (fun s => -s) ?_ ?_ ?_ ?_ <;> intro s hs <;> simp_all
  have hsplit1 := sum_filter_add_sum_filter_not univ (fun s : ZMod n => -s ∈ D) (m D)
  have hsplit2 := sum_filter_add_sum_filter_not univ (fun s : ZMod n => -s ∈ D)
    (fun s => m D s * m D s)
  rw [sum_congr rfl hm1, sum_const, smul_eq_mul, mul_one, hcardneg, sum_m] at hsplit1
  rw [sum_congr rfl (fun s hs => by rw [hm1 s hs]), sum_const, smul_eq_mul, mul_one,
    hcardneg] at hsplit2
  have hsq := sum_m_sq hP hodd
  have hTcard := card_filter_add_card_filter_not (s := (univ : Finset (ZMod n)))
    (fun s : ZMod n => -s ∈ D)
  beta_reduce at hTcard
  rw [hcardneg, card_univ, ZMod.card] at hTcard
  set T := univ.filter fun s : ZMod n => ¬ -s ∈ D with hT
  have htT : t ∈ T := by simp [hT, ht]
  have hpar : ∀ s ∈ T, m D s % 2 = k % 2 := by
    intro s hs; simp only [hT, mem_filter, mem_univ, true_and] at hs; exact m_mod_two hP hs
  have hle : ∀ s, m D s ≤ k := fun s => card_filter_le _ _
  have h1 : ∑ s ∈ T, (m D s : ℤ) = (k : ℤ) * k - k := by
    have := congrArg (Nat.cast : ℕ → ℤ) hsplit1
    push_cast at this; linarith
  have h2 : ∑ s ∈ T, (m D s : ℤ) * m D s = 2 * ((k : ℤ) * k) - 2 * k := by
    have e := congrArg (Nat.cast : ℕ → ℤ) hsplit2
    have e2 := congrArg (Nat.cast : ℕ → ℤ) hsq
    push_cast at e e2; linarith
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hk2 : k % 2 = 0 := Nat.even_iff.mp hk
    have hsum : ∑ s ∈ T, (m D s : ℤ) * ((m D s : ℤ) - 2) = 0 := by
      have : ∀ s ∈ T, (m D s : ℤ) * ((m D s : ℤ) - 2) = (m D s : ℤ) * m D s - 2 * (m D s : ℤ) := by
        intro s _; ring
      rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, h1, h2]; ring
    have hnn : ∀ s ∈ T, 0 ≤ (m D s : ℤ) * ((m D s : ℤ) - 2) := by
      intro s hs
      have := hpar s hs
      rcases (by omega : m D s = 0 ∨ 2 ≤ m D s) with h | h
      · rw [h]; simp
      · have : (2 : ℤ) ≤ m D s := by exact_mod_cast h
        nlinarith
    have := (sum_eq_zero_iff_of_nonneg hnn).mp hsum t htT
    rcases mul_eq_zero.mp this with h | h
    · left; exact_mod_cast h
    · right
      have : (m D t : ℤ) = 2 := by linarith
      exact_mod_cast this
  · have hk1 : k % 2 = 1 := Nat.odd_iff.mp hk
    have hkpos : 1 ≤ k := by omega
    have hTz : (T.card : ℤ) = (k : ℤ) * k - 2 * k + 1 := by
      have e := congrArg (Nat.cast : ℕ → ℤ) hTcard
      have e2 := congrArg (Nat.cast : ℕ → ℤ) hcard
      push_cast [Nat.cast_sub hkpos] at e e2
      linarith
    have hsum : ∑ s ∈ T, ((m D s : ℤ) - 1) * ((m D s : ℤ) - k) = 0 := by
      have : ∀ s ∈ T, ((m D s : ℤ) - 1) * ((m D s : ℤ) - k)
          = (m D s : ℤ) * m D s - ((k : ℤ) + 1) * (m D s : ℤ) + k := by
        intro s _; ring
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, sum_const,
        nsmul_eq_mul, hTz]
      ring
    have hnp : ∀ s ∈ T, ((m D s : ℤ) - 1) * ((m D s : ℤ) - k) ≤ 0 := by
      intro s hs
      have := hpar s hs
      have hlo : (1 : ℤ) ≤ m D s := by exact_mod_cast (by omega : 1 ≤ m D s)
      have hhi : (m D s : ℤ) ≤ k := by exact_mod_cast hle s
      nlinarith
    have := (sum_eq_zero_iff_of_nonpos hnp).mp hsum t htT
    rcases mul_eq_zero.mp this with h | h
    · left
      have : (m D t : ℤ) = 1 := by linarith
      exact_mod_cast this
    · right
      have : (m D t : ℤ) = k := by linarith
      exact_mod_cast this

/-- Baer's count: every `m t` is at most two or equal to `#D`. -/
theorem m_le_two_or_eq_card (hP : IsPDS D) (hodd : ∀ x : ZMod n, 2 * x = 0 → x = 0)
    (hcard : D.card * (D.card - 1) + 1 = n) (t : ZMod n) : m D t ≤ 2 ∨ m D t = D.card := by
  by_cases ht : -t ∈ D
  · left; have := m_neg hP ht; rw [neg_neg] at this; omega
  have h := m_eq_of_neg_not_mem hP hodd hcard ht
  rcases Nat.even_or_odd D.card with hk | hk
  · left; rcases h.1 hk with h | h <;> omega
  · rcases h.2 hk with h | h
    · left; omega
    · right; exact h

end Polarity

section Transfer

/-- A perfect difference set modulo `n > 0` gives an `IsPDS` finset of `ZMod n` with
`k(k-1) + 1 = n`; distinct elements of `B` stay distinct modulo `n`. -/
theorem exists_isPDS_of_isPerfectDifferenceSet {B : Set ℕ} {n : ℕ} [NeZero n]
    (hB : IsPerfectDifferenceSet B n) :
    Set.InjOn (Nat.cast : ℕ → ZMod n) B ∧ ∃ D : Finset (ZMod n), IsPDS D ∧
      D.card * (D.card - 1) + 1 = n ∧ ∀ a ∈ B, (a : ZMod n) ∈ D := by
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod n) B := by
    intro a ha b hb hab
    by_contra hne
    have := hB.mapsTo (show (a, b) ∈ B.offDiag from ⟨ha, hb, hne⟩)
    exact this (sub_eq_zero.mpr hab)
  have hfin : B.Finite := Set.Finite.of_finite_image (Set.toFinite _) hinj
  set D : Finset (ZMod n) := hfin.toFinset.image (Nat.cast : ℕ → ZMod n) with hDdef
  have hmemD : ∀ x : ZMod n, x ∈ D ↔ ∃ a ∈ B, (a : ZMod n) = x := by
    intro x; simp [hDdef]
  have hPDS : IsPDS D := by
    constructor
    · intro x hx
      obtain ⟨⟨a, b⟩, hab, hx'⟩ := hB.surjOn hx
      exact ⟨a, (hmemD _).2 ⟨a, hab.1, rfl⟩, b, (hmemD _).2 ⟨b, hab.2.1, rfl⟩, hx'⟩
    · intro a ha b hb c hc d hd hne heq
      obtain ⟨a', ha', rfl⟩ := (hmemD a).1 ha
      obtain ⟨b', hb', rfl⟩ := (hmemD b).1 hb
      obtain ⟨c', hc', rfl⟩ := (hmemD c).1 hc
      obtain ⟨d', hd', rfl⟩ := (hmemD d).1 hd
      have hab : a' ≠ b' := fun h => hne (h ▸ rfl)
      have hcd : c' ≠ d' := by
        intro h; subst h; apply hne; rw [sub_self] at heq; exact sub_eq_zero.mp heq
      have := hB.injOn (show (a', b') ∈ B.offDiag from ⟨ha', hb', hab⟩)
        (show (c', d') ∈ B.offDiag from ⟨hc', hd', hcd⟩) heq
      simp only [Prod.mk.injEq] at this
      exact ⟨congrArg _ this.1, congrArg _ this.2⟩
  have hcardoff : D.offDiag.card = (univ.filter fun x : ZMod n => x ≠ 0).card := by
    refine card_bij (fun p _ => p.1 - p.2) ?_ ?_ ?_
    · intro p hp
      simp only [mem_offDiag] at hp
      simp only [mem_filter, mem_univ, true_and]
      exact sub_ne_zero.mpr hp.2.2
    · intro p hp q hq hpq
      simp only [mem_offDiag] at hp hq
      have := hPDS.unique_sub _ hp.1 _ hp.2.1 _ hq.1 _ hq.2.1 hp.2.2 hpq
      exact Prod.ext this.1 this.2
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      obtain ⟨a, ha, b, hb, hab⟩ := hPDS.exists_sub x hx
      refine ⟨(a, b), ?_, hab⟩
      simp only [mem_offDiag]
      refine ⟨ha, hb, ?_⟩
      rintro rfl; exact hx (by rw [← hab, sub_self])
  have hnz : (univ.filter fun x : ZMod n => x ≠ 0).card = n - 1 := by
    rw [filter_ne' univ (0 : ZMod n), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  rw [hnz, offDiag_card] at hcardoff
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨hinj, D, hPDS, ?_, fun a ha => (hmemD _).2 ⟨a, ha, rfl⟩⟩
  rw [Nat.mul_sub_one]
  omega

/-- In `ZMod n` with `n` odd, `2 * x = 0` forces `x = 0`. -/
theorem eq_zero_of_two_mul_eq_zero {n : ℕ} (hn : n % 2 = 1) (x : ZMod n) (hx : 2 * x = 0) :
    x = 0 := by
  have h : ((n / 2 + 1 : ℕ) : ZMod n) * 2 = 1 := by
    have e : (n / 2 + 1) * 2 = n + 1 := by omega
    have : (((n / 2 + 1) * 2 : ℕ) : ZMod n) = ((n + 1 : ℕ) : ZMod n) := by rw [e]
    push_cast [ZMod.natCast_self] at this
    simpa using this
  calc x = ((n / 2 + 1 : ℕ) : ZMod n) * 2 * x := by rw [h, one_mul]
    _ = ((n / 2 + 1 : ℕ) : ZMod n) * (2 * x) := by ring
    _ = 0 := by rw [hx, mul_zero]

end Transfer

/-- **Erdős #707.** No perfect difference set modulo a positive integer contains
`{1, 2, 4, 8, 13}`. -/
theorem not_isPerfectDifferenceSet_of_subset (B : Set ℕ) (n : ℕ) (hn : 0 < n)
    (hA : ({1, 2, 4, 8, 13} : Set ℕ) ⊆ B) : ¬ IsPerfectDifferenceSet B n := by
  intro hB
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hinj, D, hP, hcard, hmem⟩ := exists_isPDS_of_isPerfectDifferenceSet hB
  have hodd : ∀ x : ZMod n, 2 * x = 0 → x = 0 := by
    refine eq_zero_of_two_mul_eq_zero ?_
    have := Nat.even_mul_pred_self D.card
    rw [← hcard]; obtain ⟨j, hj⟩ := this; omega
  have mem : ∀ a ∈ ({1, 2, 4, 8, 13} : Set ℕ), (a : ZMod n) ∈ D := fun a ha => hmem a (hA ha)
  have h1 : (1 : ZMod n) ∈ D := by simpa using mem 1 (by simp)
  have h2 : (2 : ZMod n) ∈ D := by simpa using mem 2 (by simp)
  have h4 : (4 : ZMod n) ∈ D := by simpa using mem 4 (by simp)
  have h8 : (8 : ZMod n) ∈ D := by simpa using mem 8 (by simp)
  have h13 : (13 : ZMod n) ∈ D := by simpa using mem 13 (by simp)
  have hne : ∀ a ∈ ({1, 2, 4, 8, 13} : Set ℕ), ∀ b ∈ ({1, 2, 4, 8, 13} : Set ℕ), a ≠ b →
      (a : ZMod n) ≠ (b : ZMod n) := fun a ha b hb hab h => hab (hinj (hA ha) (hA hb) h)
  have n12 : (1 : ZMod n) ≠ 2 := by simpa using hne 1 (by simp) 2 (by simp) (by decide)
  have n14 : (1 : ZMod n) ≠ 4 := by simpa using hne 1 (by simp) 4 (by simp) (by decide)
  have n24 : (2 : ZMod n) ≠ 4 := by simpa using hne 2 (by simp) 4 (by simp) (by decide)
  have n131 : (13 : ZMod n) ≠ 1 := by simpa using hne 13 (by simp) 1 (by simp) (by decide)
  -- `m 0 ≥ 3` from `1, 2, 4`
  have h3 : 3 ≤ m D 0 := by
    have hsub : ({1, 2, 4} : Finset (ZMod n)) ⊆ D.filter fun d => 2 * d + 0 ∈ D := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [mem_filter, add_zero]
      rcases hx with rfl | rfl | rfl
      · exact ⟨h1, by simpa using h2⟩
      · exact ⟨h2, by norm_num; exact h4⟩
      · exact ⟨h4, by norm_num; exact h8⟩
    have := card_le_card hsub
    rw [card_eq_three.mpr ⟨1, 2, 4, n12, n14, n24, rfl⟩] at this
    exact this
  rcases m_le_two_or_eq_card hP hodd hcard 0 with h | h
  · omega
  -- `m 0 = #D`: `D` is closed under doubling
  have hall : D.filter (fun d => 2 * d + 0 ∈ D) = D :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [← h]; rfl)
  have h16 : (16 : ZMod n) ∈ D := by
    have := (mem_filter.mp (hall.symm ▸ h8 : (8 : ZMod n) ∈ D.filter _)).2
    norm_num at this; exact this
  have n161 : (16 : ZMod n) ≠ 13 := by
    intro h; apply n14
    have : (4 : ZMod n) - 1 = 0 := by linear_combination h
    linear_combination -this
  have := hP.unique_sub _ h16 _ h13 _ h4 _ h1 n161 (by norm_num)
  exact n131 this.2

/-- `{1, 2, 4, 8, 13}` is a Sidon set. -/
theorem isSidon_mian_chowla : IsSidon ({1, 2, 4, 8, 13} : Set ℕ) := by
  have e : ({1, 2, 4, 8, 13} : Set ℕ) = ((({1, 2, 4, 8, 13} : Finset ℕ)) : Set ℕ) := by simp
  rw [e]
  unfold IsSidon
  simp only [Finset.mem_coe]
  decide

end ErdosSwarm.Erdos707.MianChowla
