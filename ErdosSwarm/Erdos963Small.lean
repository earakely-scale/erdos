import FormalConjectures.ErdosProblems.«963»

/-!
# Erdős Problem 963: `⌊log₂ n⌋ ≤ f n` for `n < 16`

FC `Erdos963.erdos_963.parts.ii` (research open) asks whether every set of `n ≥ 1` reals has a
dissociated subset with at least `⌊log₂ n⌋` elements. This module proves it for `1 ≤ n < 16`
(`parts_ii_lt_16`), and the positive variant `Erdos963.erdos_963.variants.positive` for sets with
fewer than `16` elements (`positive_lt_16`), together with the stronger `⌊log₂ m⌋ + 1` bound for
positive sets with `1 ≤ m < 8` elements (`positive_succ_lt_8`).

Proof.
* Positive reals: one real `x > 0` is dissociated; two distinct positive reals are dissociated;
  three positive reals `a < b < c` are dissociated unless `c = a + b`, since the subset sums
  `0 < a < b < a + b < a + c < b + c < a + b + c` and `b < c < a + c` are otherwise distinct
  (`dissociated_three`). From four positive reals take the two smallest `a < b` and two more
  `c ≠ d`: `c = a + b` and `d = a + b` can't both hold (`pos_three`).
* All reals: drop `0`. The remaining `≥ 2^k - 1` reals contain `≥ 2^(k-1)` of one sign, and
  negation preserves dissociation (`addDissociated_neg`).
-/

open Finset

namespace ErdosSwarm.Erdos963

/-- One nonzero real is dissociated. -/
lemma dissociated_one {x : ℝ} (hx : x ≠ 0) : AddDissociated ({x} : Set ℝ) :=
  addDissociated_singleton.2 hx

/-- The sum over a subset `t` of `{a, b}` (with `a ≠ b`), by membership. -/
lemma sum_two {a b : ℝ} (hab : a ≠ b) (t : Finset ℝ) (ht : (t : Set ℝ) ⊆ {a, b}) :
    ∑ x ∈ t, x = (if a ∈ t then a else 0) + (if b ∈ t then b else 0) := by
  classical
  have ht' : t = ({a, b} : Finset ℝ).filter (· ∈ t) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have := ht hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      exact ⟨this, hx⟩
    · exact fun h ↦ h.2
  conv_lhs => rw [ht', Finset.sum_filter]
  rw [Finset.sum_pair hab]

/-- The sum over a subset `t` of `{a, b, c}` (pairwise distinct), by membership. -/
lemma sum_three {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (t : Finset ℝ)
    (ht : (t : Set ℝ) ⊆ {a, b, c}) :
    ∑ x ∈ t, x = (if a ∈ t then a else 0) + (if b ∈ t then b else 0) +
      (if c ∈ t then c else 0) := by
  classical
  have ht' : t = ({a, b, c} : Finset ℝ).filter (· ∈ t) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have := ht hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      exact ⟨this, hx⟩
    · exact fun h ↦ h.2
  conv_lhs => rw [ht', Finset.sum_filter]
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

/-- Two subsets of `{a, b}` with the same memberships are equal. -/
lemma eq_of_mem_two {a b : ℝ} {t u : Finset ℝ} (ht : (t : Set ℝ) ⊆ {a, b})
    (hu : (u : Set ℝ) ⊆ {a, b}) (ha : a ∈ t ↔ a ∈ u) (hb : b ∈ t ↔ b ∈ u) : t = u := by
  ext x
  constructor
  · intro hx
    rcases (by simpa using ht hx : x = a ∨ x = b) with rfl | rfl
    · exact ha.1 hx
    · exact hb.1 hx
  · intro hx
    rcases (by simpa using hu hx : x = a ∨ x = b) with rfl | rfl
    · exact ha.2 hx
    · exact hb.2 hx

/-- Two subsets of `{a, b, c}` with the same memberships are equal. -/
lemma eq_of_mem_three {a b c : ℝ} {t u : Finset ℝ} (ht : (t : Set ℝ) ⊆ {a, b, c})
    (hu : (u : Set ℝ) ⊆ {a, b, c}) (ha : a ∈ t ↔ a ∈ u) (hb : b ∈ t ↔ b ∈ u)
    (hc : c ∈ t ↔ c ∈ u) : t = u := by
  ext x
  constructor
  · intro hx
    rcases (by simpa using ht hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
    · exact ha.1 hx
    · exact hb.1 hx
    · exact hc.1 hx
  · intro hx
    rcases (by simpa using hu hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
    · exact ha.2 hx
    · exact hb.2 hx
    · exact hc.2 hx

/-- Two distinct positive reals are dissociated. -/
lemma dissociated_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    AddDissociated ({a, b} : Set ℝ) := by
  classical
  intro t ht u hu h
  simp only [Set.mem_ofPred_eq] at ht hu
  simp only at h
  rw [sum_two hab t ht, sum_two hab u hu] at h
  refine eq_of_mem_two ht hu ?_ ?_ <;>
  · split_ifs at h <;>
    first
    | tauto
    | (exfalso; rcases lt_or_gt_of_ne hab with h' | h' <;> linarith)

/-- Three positive reals `a < b < c` with `a + b ≠ c` are dissociated. -/
lemma dissociated_three {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hne : a + b ≠ c) : AddDissociated ({a, b, c} : Set ℝ) := by
  classical
  intro t ht u hu h
  simp only [Set.mem_ofPred_eq] at ht hu
  simp only at h
  rw [sum_three hab.ne (hab.trans hbc).ne hbc.ne t ht,
    sum_three hab.ne (hab.trans hbc).ne hbc.ne u hu] at h
  have key : (a ∈ t ↔ a ∈ u) ∧ (b ∈ t ↔ b ∈ u) ∧ (c ∈ t ↔ c ∈ u) := by
    by_cases h1 : a ∈ t <;> by_cases h2 : a ∈ u <;> by_cases h3 : b ∈ t <;>
      by_cases h4 : b ∈ u <;> by_cases h5 : c ∈ t <;> by_cases h6 : c ∈ u <;>
      simp [h1, h2, h3, h4, h5, h6] at h ⊢ <;>
      rcases lt_or_gt_of_ne hne with h' | h' <;> linarith
  exact eq_of_mem_three ht hu key.1 key.2.1 key.2.2

/-- A nonempty set of positive reals has a dissociated element. -/
lemma pos_one (P : Finset ℝ) (hP : ∀ x ∈ P, 0 < x) (hc : 1 ≤ P.card) :
    ∃ B ⊆ P, 1 ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hc
  exact ⟨{x}, by simpa using hx, by simp, by simpa using dissociated_one (hP x hx).ne'⟩

/-- Two positive reals form a dissociated pair. -/
lemma pos_two (P : Finset ℝ) (hP : ∀ x ∈ P, 0 < x) (hc : 2 ≤ P.card) :
    ∃ B ⊆ P, 2 ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hc
  refine ⟨{x, y}, ?_, by rw [Finset.card_pair hxy], ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · push_cast
    exact dissociated_two (hP x hx) (hP y hy) hxy

/-- Four positive reals contain a dissociated triple. -/
lemma pos_three (P : Finset ℝ) (hP : ∀ x ∈ P, 0 < x) (hc : 4 ≤ P.card) :
    ∃ B ⊆ P, 3 ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  classical
  have hP0 : P.Nonempty := Finset.card_pos.1 (by omega)
  set a := P.min' hP0 with ha_def
  have haP : a ∈ P := P.min'_mem hP0
  have h1c : 3 ≤ (P.erase a).card := by rw [Finset.card_erase_of_mem haP]; omega
  have hP1 : (P.erase a).Nonempty := Finset.card_pos.1 (by omega)
  set b := (P.erase a).min' hP1 with hb_def
  have hbP1 : b ∈ P.erase a := (P.erase a).min'_mem hP1
  have hbP : b ∈ P := Finset.mem_of_mem_erase hbP1
  have hba : b ≠ a := Finset.ne_of_mem_erase hbP1
  have hab : a < b := lt_of_le_of_ne (P.min'_le b hbP) hba.symm
  have h2c : 2 ≤ ((P.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hbP1]; omega
  obtain ⟨c, hc', d, hd', hcd⟩ := Finset.one_lt_card.1 h2c
  have hcP1 : c ∈ P.erase a := Finset.mem_of_mem_erase hc'
  have hdP1 : d ∈ P.erase a := Finset.mem_of_mem_erase hd'
  have hcP : c ∈ P := Finset.mem_of_mem_erase hcP1
  have hdP : d ∈ P := Finset.mem_of_mem_erase hdP1
  have hbc : b < c :=
    lt_of_le_of_ne ((P.erase a).min'_le c hcP1) (Finset.ne_of_mem_erase hc').symm
  have hbd : b < d :=
    lt_of_le_of_ne ((P.erase a).min'_le d hdP1) (Finset.ne_of_mem_erase hd').symm
  have ha0 : 0 < a := hP a haP
  have hcard : ∀ e, b < e → ({a, b, e} : Finset ℝ).card = 3 := fun e he ↦ by
    rw [Finset.card_insert_of_notMem (by simp; constructor <;> linarith),
      Finset.card_pair (by linarith)]
  by_cases hne : a + b = c
  · have hne' : a + b ≠ d := fun h ↦ hcd (hne.symm.trans h)
    refine ⟨{a, b, d}, ?_, (hcard d hbd).ge, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · push_cast
      exact dissociated_three ha0 hab hbd hne'
  · refine ⟨{a, b, c}, ?_, (hcard c hbc).ge, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · push_cast
      exact dissociated_three ha0 hab hbc hne

/-- A set of positive reals with at least `2^(k-1)` elements, `1 ≤ k ≤ 3`, has a dissociated
subset with at least `k` elements. -/
lemma pos_exists (P : Finset ℝ) (hP : ∀ x ∈ P, 0 < x) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 3)
    (hc : 2 ^ (k - 1) ≤ P.card) : ∃ B ⊆ P, k ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  interval_cases k
  · exact pos_one P hP hc
  · exact pos_two P hP hc
  · exact pos_three P hP hc

/-- A set of negative reals with at least `2^(k-1)` elements, `1 ≤ k ≤ 3`, has a dissociated
subset with at least `k` elements (negate, `pos_exists`, negate back). -/
lemma neg_exists (N : Finset ℝ) (hN : ∀ x ∈ N, x < 0) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 3)
    (hc : 2 ^ (k - 1) ≤ N.card) : ∃ B ⊆ N, k ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  classical
  obtain ⟨B', hB'N, hkB', hB'⟩ := pos_exists (N.image (fun x ↦ -x))
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      linarith [hN x hx])
    k hk1 hk (by rwa [Finset.card_image_of_injective _ neg_injective])
  refine ⟨B'.image (fun x ↦ -x), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hB'N hy)
    simpa using hx
  · rwa [Finset.card_image_of_injective _ neg_injective]
  · rw [Finset.coe_image, Set.image_neg_eq_neg]
    exact addDissociated_neg.2 hB'

/-- Every set of at least `2^k` reals, `k ≤ 3`, has a dissociated subset with at least `k`
elements. -/
lemma exists_dissociated (A : Finset ℝ) (k : ℕ) (hk : k ≤ 3) (hA : 2 ^ k ≤ A.card) :
    ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact ⟨∅, Finset.empty_subset _, le_rfl, by simp⟩
  set P := A.filter (fun x ↦ 0 < x)
  set N := A.filter (fun x ↦ x < 0)
  have hsub : A ⊆ insert 0 (P ∪ N) := by
    intro x hx
    rcases lt_trichotomy x 0 with h | h | h
    · simp [P, N, hx, h]
    · simp [h]
    · simp [P, N, hx, h]
  have hcard : A.card ≤ 1 + P.card + N.card := by
    calc A.card ≤ (insert 0 (P ∪ N)).card := Finset.card_le_card hsub
      _ ≤ (P ∪ N).card + 1 := Finset.card_insert_le _ _
      _ ≤ P.card + N.card + 1 := by gcongr; exact Finset.card_union_le _ _
      _ = 1 + P.card + N.card := by ring
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  by_cases hPc : 2 ^ (k - 1) ≤ P.card
  · obtain ⟨B, hBP, hkB, hB⟩ :=
      pos_exists P (fun x hx ↦ (Finset.mem_filter.1 hx).2) k hk1 hk hPc
    exact ⟨B, hBP.trans (Finset.filter_subset _ _), hkB, hB⟩
  · have hNc : 2 ^ (k - 1) ≤ N.card := by
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      omega
    obtain ⟨B, hBN, hkB, hB⟩ :=
      neg_exists N (fun x hx ↦ (Finset.mem_filter.1 hx).2) k hk1 hk hNc
    exact ⟨B, hBN.trans (Finset.filter_subset _ _), hkB, hB⟩

/-- **FC `erdos_963.parts.ii` for `n < 16`.** -/
theorem parts_ii_lt_16 : ∀ n : ℕ, 1 ≤ n → n < 16 → Nat.log 2 n ≤ Erdos963.f n := by
  intro n hn hn16
  refine Erdos963.le_f fun A hA ↦ exists_dissociated A (Nat.log 2 n) ?_ ?_
  · have : Nat.log 2 n < 4 := Nat.log_lt_of_lt_pow (by omega) (by simpa using hn16)
    omega
  · rw [hA]; exact Nat.pow_log_le_self 2 (by omega)

/-- **FC `erdos_963.variants.positive` for sets with fewer than `16` elements.** -/
theorem positive_lt_16 : ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) → A.card < 16 →
    ∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  intro A _ hA16
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · exact ⟨∅, Finset.empty_subset _, by simp [h0], by simp⟩
  refine exists_dissociated A (Nat.log 2 A.card) ?_ (Nat.pow_log_le_self 2 hpos.ne')
  have : Nat.log 2 A.card < 4 := Nat.log_lt_of_lt_pow hpos.ne' (by simpa using hA16)
  omega

/-- The stronger `⌊log₂ m⌋ + 1` for positive sets with `1 ≤ m < 8` elements (the form that
FC's docstring says `parts.ii` amounts to for positive reals). -/
theorem positive_succ_lt_8 : ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) → 1 ≤ A.card → A.card < 8 →
    ∃ B ⊆ A, Nat.log 2 A.card + 1 ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  intro A hA h1 h8
  have hlog : Nat.log 2 A.card < 3 := Nat.log_lt_of_lt_pow (by omega) (by simpa using h8)
  refine pos_exists A hA (Nat.log 2 A.card + 1) (by omega) (by omega) ?_
  simpa using Nat.pow_log_le_self 2 (by omega : A.card ≠ 0)

end ErdosSwarm.Erdos963
