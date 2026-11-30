import FormalConjectures.ErdosProblems.«770»

/-!
# Erdős Problem 770: `h n = n + 1 ↔ (n + 1).Prime`

Write `G n m` for the gcd of `2 ^ n - 1, …, m ^ n - 1`. A prime `q` divides `G n m` iff every
`i ∈ [2, m]` is an `n`-th root of unity mod `q`. Such a `q` cannot be `≤ m` (it would divide both
`q ^ n` and `q ^ n - 1`), so `q > m`, and then `1, …, m` are `m` distinct roots of `X ^ n = 1` in
`ZMod q`, forcing `m ≤ n`. Hence `G n m = 1` once `m > n`.

* If `n + 1 = p` is prime, Fermat gives `p ∣ G n m` for every `m ≤ n`, so `h n = n + 1`.
* If `n + 1 = a * b` with `2 ≤ a, b ≤ n`, any prime dividing `G n n` also divides
  `(a * b) ^ n - 1`, so `G n (n + 1) = 1` forces `G n n = 1` and `h n ≤ n`.
-/

open _root_.Erdos770

namespace ErdosSwarm.Erdos770

/-- The gcd of `2 ^ n - 1, …, m ^ n - 1`. -/
def G (n m : ℕ) : ℕ := ((Finset.Icc 2 m).image fun i => i ^ n - 1).gcd id

lemma dvd_G_iff {q n m : ℕ} :
    q ∣ G n m ↔ ∀ i ∈ Finset.Icc 2 m, ((i : ZMod q)) ^ n = 1 := by
  unfold G
  rw [Finset.dvd_gcd_iff, Finset.forall_mem_image]
  refine forall₂_congr fun i hi => ?_
  have h1 : 1 ≤ i ^ n := Nat.one_le_pow _ _ (by simp at hi; omega)
  rw [id, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, sub_eq_zero]
  simp

lemma G_ne_zero {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) : G n m ≠ 0 := by
  unfold G
  rw [Ne, Finset.gcd_eq_zero_iff]
  intro hall
  have h2 := hall (2 ^ n - 1) (Finset.mem_image.mpr ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, rfl⟩)
  have : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  simp only [id] at h2
  omega

/-- A prime divisor of `G n m` exceeds `m`, and then `m ≤ n`. -/
lemma le_of_prime_dvd_G {q n m : ℕ} (hq : q.Prime) (hn : 0 < n) (h : q ∣ G n m) :
    m < q ∧ m ≤ n := by
  have := Fact.mk hq
  have hroot := dvd_G_iff.mp h
  have hmq : m < q := by
    by_contra hle
    push Not at hle
    have := hroot q (Finset.mem_Icc.mpr ⟨hq.two_le, hle⟩)
    rw [ZMod.natCast_self, zero_pow hn.ne'] at this
    exact zero_ne_one this
  refine ⟨hmq, ?_⟩
  -- `1, …, m` are distinct `n`-th roots of unity in `ZMod q`.
  have hsub : (Finset.Icc 1 m).image (fun i : ℕ => (i : ZMod q)) ⊆
      Polynomial.nthRootsFinset n (1 : ZMod q) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Polynomial.mem_nthRootsFinset hn]
    rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
    rcases Nat.lt_or_ge i 2 with hlt | hge
    · obtain rfl : i = 1 := by omega
      simp
    · exact hroot i (Finset.mem_Icc.mpr ⟨hge, h2⟩)
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod q)) (Finset.Icc 1 m) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have := congrArg ZMod.val hab
    simp only [ZMod.val_natCast] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
  have hroots : (Polynomial.nthRootsFinset n (1 : ZMod q)).card ≤ n := by
    classical
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n 1)
  omega

lemma G_eq_one_of_lt {n m : ℕ} (hn : 0 < n) (hnm : n < m) : G n m = 1 := by
  by_contra hne
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have := le_of_prime_dvd_G hq hn hdvd
  omega

lemma h_eq_sInf (n : ℕ) :
    h n = sInf {m : ℕ∞ | 2 < m ∧ G n m.toNat = 1} := rfl

/-- `G n ⊤.toNat = G n 0 = 0`, so `⊤` is never in the defining set. -/
lemma ne_top_of_mem {n : ℕ} {m : ℕ∞} (hm : 2 < m ∧ G n m.toNat = 1) : m ≠ ⊤ := by
  rintro rfl
  simp [G] at hm

theorem h_eq_add_one {n : ℕ} (hn : 2 < n) : h n = n + 1 ↔ (n + 1).Prime := by
  have hn0 : 0 < n := by omega
  rw [h_eq_sInf]
  have ht : ((n : ℕ∞) + 1).toNat = n + 1 := by
    rw [← Nat.cast_succ, ENat.toNat_natCast]
  constructor
  · intro hh
    have hne : {m : ℕ∞ | 2 < m ∧ G n m.toNat = 1}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, sInf_empty] at hh
      exact ENat.top_ne_natCast (n + 1) (by exact_mod_cast hh)
    have hmem := csInf_mem hne
    rw [hh] at hmem
    have hG1 : G n (n + 1) = 1 := by rw [← ht]; exact hmem.2
    -- `n` itself is not in the set.
    have hnot : G n n ≠ 1 := by
      intro hGn
      have : sInf {m : ℕ∞ | 2 < m ∧ G n m.toNat = 1} ≤ (n : ℕ∞) :=
        csInf_le' ⟨by exact_mod_cast hn, by simpa using hGn⟩
      rw [hh] at this
      exact absurd this (by exact_mod_cast (Nat.lt_succ_self n).not_ge)
    by_contra hnp
    obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd hnot
    obtain ⟨a, hadvd, ha1, han⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    obtain ⟨b, hb⟩ := hadvd
    have hb2 : 2 ≤ b := by
      rcases Nat.lt_or_ge b 2 with h | h
      · interval_cases b <;> simp at hb; omega
      · exact h
    have hbn : b ≤ n := by
      by_contra hc
      push Not at hc
      have : 2 * (n + 1) ≤ a * b := Nat.mul_le_mul ha1 hc
      omega
    have hroot := dvd_G_iff.mp hdvd
    have hq' : q ∣ G n (n + 1) := by
      rw [dvd_G_iff]
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · exact hroot i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
      · obtain rfl : i = n + 1 := by omega
        rw [hb, Nat.cast_mul, mul_pow, hroot a (Finset.mem_Icc.mpr ⟨ha1, by omega⟩),
          hroot b (Finset.mem_Icc.mpr ⟨hb2, hbn⟩), one_mul]
    rw [hG1] at hq'
    exact hq.one_lt.ne' (Nat.dvd_one.mp hq')
  · intro hp
    have := Fact.mk hp
    apply IsLeast.csInf_eq
    refine ⟨⟨by exact_mod_cast (by omega : 2 < n + 1), ?_⟩, ?_⟩
    · rw [ht]; exact G_eq_one_of_lt hn0 (Nat.lt_succ_self n)
    · intro m hm
      have hmt := ne_top_of_mem hm
      lift m to ℕ using hmt
      obtain ⟨hm2, hG⟩ := hm
      simp only [ENat.toNat_natCast] at hG
      have hm2' : 2 < m := by exact_mod_cast hm2
      by_contra hlt
      push Not at hlt
      have hmn : m ≤ n := by
        have : m < n + 1 := by exact_mod_cast hlt
        omega
      have : n + 1 ∣ G n m := by
        rw [dvd_G_iff]
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
        have hne : (i : ZMod (n + 1)) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
        simpa using ZMod.pow_card_sub_one_eq_one hne
      rw [hG] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)

end ErdosSwarm.Erdos770
