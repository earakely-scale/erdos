import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 418: no odd `t` has `2t - φ(t) = 2 · 509203`

This is the odd-part certificate behind Browkin–Schinzel's non-cototients `2^k · 509203`.
Write `P = 509203` (a prime).

* **Squarefree.** If `q² ∣ t` for a prime `q`, then `q ∣ φ(t)` (`Nat.totient_mul_of_prime_of_dvd`),
  so `q ∣ 2t - φ(t) = 2P`. As `t` is odd, `q = P`. But `t ≤ 2P < P²`
  (`squarefree_of_two_mul_sub_totient_eq`).
* **Shape.** Then `t = s · p` with `p` the largest prime factor, `s` the product of the
  smaller ones, and `φ(t) = φ(s) (p - 1)` with `φ(s) = ∏ (q - 1)` (`totient_prod_of_pairwise`).
  The equation becomes `p · (2s - φ(s)) = 2P - φ(s)`.
* **Prime `t`** (`s = 1`): `p = 2P - 1 = 5 · 203681` is not prime.
* **Composite `t`:** every prime `q ∣ s` has `q² < q p ≤ t < 2P < 1010²`. So `s` is a product of
  distinct odd primes from `oddPrimes1010`. `dfs` enumerates every such `s` (pruning by
  `s q² < 2P`). At each node it checks that `(2P - φ(s)) / (2s - φ(s))` is not an integer prime
  `p` larger than the last prime used (`good`). `dfs_true` runs this search in the kernel, and
  `dfs_sound` turns it into the statement for every sublist of `oddPrimes1010`.

Main result: `two_mul_sub_totient_ne`, i.e. `∀ t, Odd t → 2 * t - t.totient ≠ 2 * 509203`.
-/

namespace ErdosSwarm.Erdos418

/-- The odd primes below `1010`, as a literal list. `oddPrimes1010_eq` checks it. -/
def oddPrimes1010 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
    311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
    431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
    557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
    809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
    937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009]

/-- Trial division: `q ≥ 3` is odd and no `2 ≤ d < q` divides it. -/
def isOddPrimeB (q : ℕ) : Bool :=
  decide (3 ≤ q) && q % 2 == 1 && (List.range' 2 (q - 2)).all fun d => q % d != 0

theorem oddPrimes1010_eq : oddPrimes1010 = (List.range 1010).filter isOddPrimeB := by
  decide +kernel

theorem mem_oddPrimes1010 {q : ℕ} (hq : q < 1010) (hp : q.Prime) (h2 : q ≠ 2) :
    q ∈ oddPrimes1010 := by
  rw [oddPrimes1010_eq, List.mem_filter, List.mem_range]
  refine ⟨hq, ?_⟩
  simp only [isOddPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range'_1, bne_iff_ne, ne_eq]
  refine ⟨⟨?_, Nat.odd_iff.1 (hp.odd_of_ne_two h2)⟩, ?_⟩
  · have := hp.two_le
    omega
  · intro d hd hmod
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

theorem oddPrimes1010_pairwise : oddPrimes1010.Pairwise (· < ·) := by
  rw [oddPrimes1010_eq]
  exact List.Pairwise.filter _ List.pairwise_lt_range

/-- Some `2 ≤ d < 1010` with `d < p` divides `p`; this certifies that `p` is not prime. -/
def hasSmallDivisor (p : ℕ) : Bool :=
  (List.range' 2 1008).any (fun d => decide (d < p) && p % d == 0)

theorem not_prime_of_hasSmallDivisor {p : ℕ} (h : hasSmallDivisor p = true) : ¬ p.Prime := by
  simp only [hasSmallDivisor, List.any_eq_true, List.mem_range'_1, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨d, ⟨hd2, -⟩, hdp, hmod⟩ := h
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1 <;> omega

/-- The node test: no prime `p > q` solves `p * (2s - f) = 2·509203 - f`. -/
def good (s f q : ℕ) : Bool :=
  !((2 * 509203 - f) % (2 * s - f) == 0 && decide (q < (2 * 509203 - f) / (2 * s - f)) &&
    !hasSmallDivisor ((2 * 509203 - f) / (2 * s - f)))

theorem good_sound {s f q : ℕ} (h : good s f q = true) (hden : 0 < 2 * s - f) {p : ℕ}
    (hqp : q < p) (hp : p.Prime) : p * (2 * s - f) ≠ 2 * 509203 - f := by
  intro he
  have hdiv : (2 * 509203 - f) / (2 * s - f) = p := by
    rw [← he, Nat.mul_div_cancel _ hden]
  have hmod : (2 * 509203 - f) % (2 * s - f) = 0 := by
    rw [← he, Nat.mul_mod_left]
  simp only [good, hdiv, hmod, beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at h
  rcases h with h | h
  · omega
  · exact not_prime_of_hasSmallDivisor (by simpa using h) hp

/-- Depth-first search over products `s` of increasing list elements with `s * q * q < 2·509203`
(on a sorted list the first failure ends the branch); `f` tracks `∏ (q - 1)`. -/
def dfs : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | q :: qs, s, f =>
    if s * q * q < 2 * 509203 then
      good (s * q) (f * (q - 1)) q && dfs qs (s * q) (f * (q - 1)) && dfs qs s f
    else true

theorem dfs_true : dfs oddPrimes1010 1 1 = true := by
  decide +kernel

/-- If the branch was cut at `q`, no nonempty sublist of `q :: qs` fits under the bound. -/
theorem bound_of_cut {q : ℕ} {qs L : List ℕ} {s p : ℕ} (hs : (q :: qs).Pairwise (· < ·))
    (hcut : ¬ s * q * q < 2 * 509203) (hL : L.Sublist (q :: qs)) (hne : L ≠ [])
    (hpos : ∀ x ∈ L, 0 < x) (hlt : ∀ x ∈ L, x < p) : ¬ s * L.prod * p < 2 * 509203 := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hne
  have hqx : q ≤ x := by
    rcases List.mem_cons.1 (hL.subset hx) with h | h
    · exact h.ge
    · exact (List.rel_of_pairwise_cons hs h).le
  have hxL : x ≤ L.prod := Nat.le_of_dvd (List.prod_pos hpos) (List.dvd_prod hx)
  have hxp := hlt x hx
  have : s * q * q ≤ s * L.prod * p :=
    Nat.mul_le_mul (Nat.mul_le_mul_left s (hqx.trans hxL)) (hqx.trans hxp.le)
  omega

theorem dfs_sound : ∀ (ps : List ℕ) (s f : ℕ), ps.Pairwise (· < ·) → dfs ps s f = true →
    ∀ L : List ℕ, L.Sublist ps → L ≠ [] → (∀ x ∈ L, 0 < x) → ∀ p : ℕ, p.Prime →
    (∀ q ∈ L, q < p) → s * L.prod * p < 2 * 509203 →
    0 < 2 * (s * L.prod) - f * (L.map (· - 1)).prod →
    p * (2 * (s * L.prod) - f * (L.map (· - 1)).prod) ≠ 2 * 509203 - f * (L.map (· - 1)).prod
  | [], _, _, _, _, L, hL, hne, _, _, _, _, _, _ => (hne (List.sublist_nil.1 hL)).elim
  | q :: qs, s, f, hs, hd, L, hL, hne, hpos, p, hp, hlt, hbound, hden => by
    by_cases hcut : s * q * q < 2 * 509203
    · simp only [dfs, hcut, if_true, Bool.and_eq_true] at hd
      obtain ⟨⟨hg, hd1⟩, hd2⟩ := hd
      have hs' := hs.of_cons
      rcases List.sublist_cons_iff.1 hL with hL' | ⟨r, rfl, hr⟩
      · exact dfs_sound qs s f hs' hd2 L hL' hne hpos p hp hlt hbound hden
      · have hq : q < p := hlt q List.mem_cons_self
        rcases r with _ | ⟨a, r'⟩
        · simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
            at hden ⊢
          exact good_sound hg hden hq hp
        · have key := dfs_sound qs (s * q) (f * (q - 1)) hs' hd1 (a :: r') hr
            (List.cons_ne_nil _ _) (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) p hp
            (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
          simp only [List.prod_cons, List.map_cons] at key hbound hden ⊢
          have e1 : s * (q * (a * r'.prod)) = s * q * (a * r'.prod) := by ring
          have e2 : f * ((q - 1) * ((a - 1) * (r'.map (· - 1)).prod)) =
              f * (q - 1) * ((a - 1) * (r'.map (· - 1)).prod) := by ring
          rw [e1, e2] at hden ⊢
          rw [e1] at hbound
          exact key hbound hden
    · exact absurd hbound (bound_of_cut hs hcut hL hne hpos hlt)

/-- `φ` of a product of distinct primes (listed increasingly) is `∏ (q - 1)`. -/
theorem totient_prod_of_pairwise : ∀ L : List ℕ, (∀ q ∈ L, q.Prime) → L.Pairwise (· < ·) →
    (L.prod).totient = (L.map (· - 1)).prod
  | [], _, _ => by simp
  | a :: L, hp, hs => by
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    have ha := hp a List.mem_cons_self
    have hcop : Nat.Coprime a L.prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro b hb
      exact (Nat.coprime_primes ha (hp b (List.mem_cons_of_mem _ hb))).2
        (ne_of_lt (List.rel_of_pairwise_cons hs hb))
    rw [Nat.totient_mul hcop, Nat.totient_prime ha,
      totient_prod_of_pairwise L (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hs.of_cons]

theorem prime_509203 : Nat.Prime 509203 := by norm_num

theorem le_of_two_mul_sub_totient_eq {t : ℕ} (he : 2 * t - t.totient = 2 * 509203) :
    t ≤ 2 * 509203 := by
  have := Nat.totient_le t
  omega

/-- A solution `t` is squarefree: a square prime factor `q` would divide `2t - φ(t) = 2P`. -/
theorem squarefree_of_two_mul_sub_totient_eq {t : ℕ} (ht : Odd t)
    (he : 2 * t - t.totient = 2 * 509203) : Squarefree t := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hqq
  obtain ⟨m, hm⟩ := hqq
  have htot : t.totient = q * (q * m).totient := by
    rw [hm, mul_assoc, Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q m)]
  have hqt : q ∣ t := ⟨q * m, by rw [hm, mul_assoc]⟩
  have h2P : q ∣ 2 * 509203 := by
    rw [← he]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hqt 2) ⟨_, htot⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 ht) (even_iff_two_dvd.2 hqt)
  have hP : q ∣ 509203 :=
    Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hq Nat.prime_two).2 hq2) h2P
  have hq509 : q = 509203 := (Nat.prime_dvd_prime_iff_eq hq prime_509203).1 hP
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at he
  have hle2 : q * q ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) ⟨m, hm⟩
  have := le_of_two_mul_sub_totient_eq he
  subst hq509
  omega

/-- **No odd `t` satisfies `2t - φ(t) = 2 · 509203`.** -/
theorem two_mul_sub_totient_ne : ∀ t : ℕ, Odd t → 2 * t - t.totient ≠ 2 * 509203 := by
  intro t ht he
  have hsq := squarefree_of_two_mul_sub_totient_eq ht he
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at he
  have htlt : t < 2 * 509203 := by
    rcases (le_of_two_mul_sub_totient_eq he).lt_or_eq with h | h
    · exact h
    · subst h
      exact absurd ht (by decide)
  have hFs : t.primeFactorsList.Pairwise (· < ·) :=
    ((Nat.primeFactorsList_sorted t).sortedLT_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList ht0).1 hsq)).pairwise
  have hFp : ∀ q ∈ t.primeFactorsList, q.Prime := fun q hq => Nat.prime_of_mem_primeFactorsList hq
  have hFprod : t.primeFactorsList.prod = t := Nat.prod_primeFactorsList ht0
  have htot : t.totient = (t.primeFactorsList.map (· - 1)).prod := by
    have := totient_prod_of_pairwise _ hFp hFs
    rwa [hFprod] at this
  have hFne : t.primeFactorsList ≠ [] := by
    intro h
    rw [h, List.prod_nil] at hFprod
    subst hFprod
    simp at he
  obtain ⟨L, p, hLp⟩ : ∃ L p, t.primeFactorsList = L ++ [p] :=
    ⟨_, _, (List.dropLast_append_getLast hFne).symm⟩
  rw [hLp] at hFs hFp hFprod htot
  rw [List.pairwise_append] at hFs
  obtain ⟨hLs, -, hLp'⟩ := hFs
  have hlt : ∀ q ∈ L, q < p := fun q hq => hLp' q hq p (List.mem_singleton_self p)
  have hp : p.Prime := hFp p (by simp)
  have hLprime : ∀ q ∈ L, q.Prime := fun q hq => hFp q (by simp [hq])
  simp only [List.prod_append, List.prod_singleton, List.map_append, List.map_cons,
    List.map_nil] at hFprod htot
  have hB : (L.prod).totient = (L.map (· - 1)).prod := totient_prod_of_pairwise L hLprime hLs
  have hBA : (L.map (· - 1)).prod ≤ L.prod := hB ▸ Nat.totient_le _
  have hApos : 0 < L.prod := List.prod_pos (fun x hx => (hLprime x hx).pos)
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [htot, ← hFprod] at he
  have key : p * (2 * L.prod - (L.map (· - 1)).prod) = 2 * 509203 - (L.map (· - 1)).prod := by
    have e1 : (L.map (· - 1)).prod * (p - 1) = (L.map (· - 1)).prod * p - (L.map (· - 1)).prod :=
      Nat.mul_sub_one _ p
    have e2 : p * (2 * L.prod - (L.map (· - 1)).prod) =
        2 * (L.prod * p) - (L.map (· - 1)).prod * p := by
      rw [Nat.mul_sub, mul_comm p (2 * L.prod), mul_assoc, mul_comm p]
    have h3 : (L.map (· - 1)).prod * p ≤ L.prod * p := Nat.mul_le_mul_right p hBA
    have h4 : (L.map (· - 1)).prod ≤ (L.map (· - 1)).prod * p := Nat.le_mul_of_pos_right _ hp1
    omega
  rcases L with _ | ⟨a, L'⟩
  · -- `t = p` is prime, so `p = 2 · 509203 - 1 = 5 · 203681`.
    simp only [List.prod_nil, List.map_nil] at key
    have hp' : p = 1018405 := by omega
    subst hp'
    norm_num at hp
  · have hsub : (a :: L').Sublist oddPrimes1010 := by
      refine List.sublist_of_subperm_of_sortedLE (List.Nodup.subperm (hLs.imp ne_of_lt) ?_)
        (hLs.imp le_of_lt).sortedLE (oddPrimes1010_pairwise.imp le_of_lt).sortedLE
      intro q hq
      have hqA : q ∣ (a :: L').prod := List.dvd_prod hq
      have hqle : q ≤ (a :: L').prod := Nat.le_of_dvd hApos hqA
      have hqp := hlt q hq
      have hqq : q * q < 1010 * 1010 := by
        have : q * q ≤ (a :: L').prod * p := Nat.mul_le_mul hqle hqp.le
        omega
      have hq1010 : q < 1010 := by nlinarith
      refine mem_oddPrimes1010 hq1010 (hLprime q hq) ?_
      rintro rfl
      have h2t : 2 ∣ t := hFprod ▸ dvd_mul_of_dvd_left hqA p
      exact (Nat.not_even_iff_odd.2 ht) (even_iff_two_dvd.2 h2t)
    have := dfs_sound oddPrimes1010 1 1 oddPrimes1010_pairwise dfs_true (a :: L') hsub
      (List.cons_ne_nil _ _) (fun x hx => (hLprime x hx).pos) p hp hlt
      (by rw [one_mul, hFprod]; exact htlt) (by rw [one_mul, one_mul]; omega)
    simp only [one_mul] at this
    exact this key

end ErdosSwarm.Erdos418
