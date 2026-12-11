import FormalConjectures.ErdosProblems.«1189»

/-!
# Erdős #1189: Simpson's bound `n ≤ 2^(k-1)` for irreducible covering sets

FC `Erdos1189.erdos_1189.variants.simpson` states that every modulus `n` of an irreducible
covering set `M` satisfies `n ≤ 2 ^ (M.card - 1)` [Si85].

The key lemma is `uncovered_card`: if `j` congruences `a i (mod n i)` with `2 ≤ n i ∣ L` miss
some integer, then they miss at least `L / 2^j` of the residues `0, …, L-1`, i.e.
`L ≤ 2^j · #uncovered`. The proof is a strong induction on `L`. Pick a prime `p ∣ L` that divides
some modulus and split `[0, L)` into the `p` cosets `r + p t`, `t < L / p`. On the coset `r`:

* a class with `p ∤ n` becomes the class `t ≡ u (a - r) (mod n)`, where `p u ≡ 1 (mod n)`;
* a class with `p ∣ n` and `a ≡ r (mod p)` becomes a class modulo `n / p`;
* a class with `p ∣ n` and `a ≢ r (mod p)` misses the coset.

If some coset `r` is *free* (no class with `p ∣ n` lies in it), shifting the uncovered integer by
the Chinese remainder theorem shows that every free coset keeps an uncovered point, and the
`f` free cosets give `#U ≥ f · (L / p) / 2^(j - (p - f))`, which is `≥ L / 2^j` because
`f · 2^(p-f) ≥ p`. If no coset is free, then there are at least `p - 1` classes with `p ∣ n`
outside the coset of the uncovered point `z`, and that coset alone gives
`#U ≥ (L / p) / 2^(j - (p-1)) ≥ L / 2^j` because `2^(p-1) ≥ p`.

Simpson's bound follows: if `M` is an irreducible covering set with residues `a` and `n ∈ M`,
then `M.erase n` misses some integer, and every integer it misses lies in the class
`a n (mod n)`. With `L = ∏ M`, this gives `L ≤ 2^(|M|-1) · (L / n)`, so `n ≤ 2^(|M|-1)`.
-/

namespace ErdosSwarm.Erdos1189

open Finset

/-- If `p` is coprime to `n`, the integers `t` with `r + p t ≡ a (mod n)` form one residue class
modulo `n`. -/
theorem exists_coset_class_of_coprime {p n : ℕ} (h : Nat.Coprime p n) (r a : ℤ) :
    ∃ a' : ℤ, ∀ t : ℤ, (r + p * t ≡ a [ZMOD n] ↔ t ≡ a' [ZMOD n]) := by
  have hg : ((p : ℤ).gcd (n : ℤ)) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact h
  have hb := Int.gcd_eq_gcd_ab (p : ℤ) (n : ℤ)
  rw [hg] at hb
  set u := Int.gcdA (p : ℤ) (n : ℤ)
  set v := Int.gcdB (p : ℤ) (n : ℤ)
  have hu : (p : ℤ) * u ≡ 1 [ZMOD n] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨v, by push_cast at hb; linarith⟩
  refine ⟨u * (a - r), fun t => ?_⟩
  constructor
  · intro ht
    have h1 : (p : ℤ) * t ≡ a - r [ZMOD n] := by
      have := Int.ModEq.sub_right r ht
      simpa using this
    have h2 := Int.ModEq.mul_left u h1
    have h3 : u * ((p : ℤ) * t) ≡ t [ZMOD n] := by
      have := Int.ModEq.mul_right t hu
      rw [← mul_assoc, mul_comm u]
      simpa using this
    exact h3.symm.trans h2
  · intro ht
    have h2 := Int.ModEq.mul_left (p : ℤ) ht
    have h3 : (p : ℤ) * (u * (a - r)) ≡ a - r [ZMOD n] := by
      have := Int.ModEq.mul_right (a - r) hu
      rw [← mul_assoc]
      simpa using this
    have h4 := (h2.trans h3).add_left r
    simpa using h4

/-- If `p ∣ n` and `a ≡ r (mod p)`, the integers `t` with `r + p t ≡ a (mod n)` form one residue
class modulo `n / p`. -/
theorem exists_coset_class_of_dvd {p n : ℕ} (hp : 0 < p) (hpn : p ∣ n) {r a : ℤ}
    (har : a ≡ r [ZMOD p]) :
    ∃ a' : ℤ, ∀ t : ℤ, (r + p * t ≡ a [ZMOD n] ↔ t ≡ a' [ZMOD (n / p : ℕ)]) := by
  obtain ⟨m, rfl⟩ := hpn
  rw [Nat.mul_div_cancel_left m hp]
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp har)
  refine ⟨-k, fun t => ?_⟩
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have : a - (r + p * t) = (p : ℤ) * (-k - t) := by linarith
  rw [this]
  push_cast
  exact Int.mul_dvd_mul_iff_left hp'

/-- If `p ∣ n` and `a ≢ r (mod p)`, no `r + p t` is `≡ a (mod n)`. -/
theorem not_coset_class_of_dvd {p n : ℕ} (hpn : p ∣ n) {r a : ℤ} (har : ¬ a ≡ r [ZMOD p])
    (t : ℤ) : ¬ r + p * t ≡ a [ZMOD n] := by
  intro h
  have h1 : r + p * t ≡ a [ZMOD p] := Int.ModEq.of_dvd (by exact_mod_cast hpn) h
  have h2 : r + p * t ≡ r [ZMOD p] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-t, by ring⟩
  exact har (h1.symm.trans h2)

/-- The coset `r + p t` (`t < L'`) of `[0, p L')` is in bijection with `[0, L')`. -/
theorem card_coset_filter {p L' r : ℕ} (hr : r < p) (P : ℕ → Prop) [DecidablePred P] :
    ((range (p * L')).filter (fun x => x % p = r ∧ P x)).card =
      ((range L').filter (fun t => P (r + p * t))).card := by
  symm
  apply Finset.card_bij (fun t _ => r + p * t)
  · intro t ht
    simp only [mem_filter, mem_range] at ht ⊢
    refine ⟨?_, ?_, ht.2⟩
    · nlinarith
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · intro t₁ _ t₂ _ h
    have hp : 0 < p := by omega
    have : p * t₁ = p * t₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hp this
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    refine ⟨x / p, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      have hx' := Nat.div_add_mod x p
      refine ⟨?_, ?_⟩
      · have hp : 0 < p := by omega
        exact (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm]; exact hx.1)
      · rw [hx.2.1] at hx'
        rw [show r + p * (x / p) = x by omega]
        exact hx.2.2
    · have hx' := Nat.div_add_mod x p
      rw [hx.2.1] at hx'
      omega

/-- Splitting a filter over `[0, p L')` along the residues modulo `p`. -/
theorem card_filter_eq_sum_coset {p L : ℕ} (hp : 0 < p) (P : ℕ → Prop) [DecidablePred P] :
    ((range L).filter P).card =
      ∑ r ∈ range p, ((range L).filter (fun x => x % p = r ∧ P x)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun x => x % p) (t := range p)]
  · refine sum_congr rfl fun r _ => ?_
    rw [filter_filter]
    congr 1
    ext x
    simp [and_comm]
  · intro x _
    exact Finset.mem_coe.mpr (mem_range.mpr (Nat.mod_lt x hp))

/-- `m + 1 ≤ 2^m`. -/
theorem succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; omega

/-- `p ≤ f · 2^(p - f)` for `1 ≤ f ≤ p`. -/
theorem le_mul_two_pow_sub {p f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ p) : p ≤ f * 2 ^ (p - f) := by
  have := succ_le_two_pow (p - f)
  have h3 : f * (p - f + 1) ≤ f * 2 ^ (p - f) := Nat.mul_le_mul_left f this
  have h4 : p ≤ f * (p - f + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, p = f + m := ⟨p - f, by omega⟩
    rw [show f + m - f = m by omega]
    nlinarith
  omega

/-- For `r < p`, `a ≡ r (mod p)` iff the least residue of `a` is `r`. -/
theorem modEq_natCast_iff {p r : ℕ} (hr : r < p) (a : ℤ) :
    a ≡ r [ZMOD p] ↔ (a % p).toNat = r := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have h1 : (r : ℤ) % p = r := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)
  have h2 : 0 ≤ a % p := Int.emod_nonneg _ hp.ne'
  unfold Int.ModEq
  rw [h1]
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [← h, Int.toNat_of_nonneg h2]

/-- One coset of the induction step: if `r + p z'` is uncovered, the coset `r` of `[0, p L')`
keeps at least `L' / 2^j'` uncovered points, where `j'` counts the classes that meet the coset
(those with `p ∤ n`, and those with `p ∣ n` and `a ≡ r (mod p)`). The hypothesis `ih` is the
induction hypothesis at `L'`. -/
theorem fiber_bound {ι : Type*} {p L' : ℕ} (hp : p.Prime)
    (ih : ∀ (S : Finset ι) (n : ι → ℕ) (a : ι → ℤ), (∀ i ∈ S, 2 ≤ n i) → (∀ i ∈ S, n i ∣ L') →
      ∀ z : ℤ, (∀ i ∈ S, ¬ z ≡ a i [ZMOD n i]) →
        L' ≤ 2 ^ S.card * ((range L').filter
          (fun x : ℕ => ∀ i ∈ S, ¬ (x : ℤ) ≡ a i [ZMOD n i])).card)
    (S : Finset ι) (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i ∈ S, 2 ≤ n i)
    (hdvd : ∀ i ∈ S, n i ∣ p * L') (r : ℕ) (z' : ℤ)
    (hz : ∀ i ∈ S, ¬ (r : ℤ) + p * z' ≡ a i [ZMOD n i]) :
    L' ≤ 2 ^ (S.filter (fun i => ¬ p ∣ n i ∨ a i ≡ r [ZMOD p])).card *
      ((range L').filter (fun t : ℕ => ∀ i ∈ S, ¬ ((r + p * t : ℕ) : ℤ) ≡ a i [ZMOD n i])).card := by
  set Sr := S.filter (fun i => ¬ p ∣ n i ∨ a i ≡ r [ZMOD p]) with hSr
  set n' : ι → ℕ := fun i => if p ∣ n i then n i / p else n i with hn'
  have hex : ∀ i ∈ Sr, ∃ a' : ℤ,
      ∀ t : ℤ, ((r : ℤ) + p * t ≡ a i [ZMOD n i] ↔ t ≡ a' [ZMOD n' i]) := by
    intro i hi
    rw [hSr, mem_filter] at hi
    by_cases hpn : p ∣ n i
    · have har : a i ≡ r [ZMOD p] := hi.2.resolve_left (not_not.mpr hpn)
      obtain ⟨a', ha'⟩ := exists_coset_class_of_dvd hp.pos hpn har
      exact ⟨a', fun t => by simp only [hn', if_pos hpn]; exact ha' t⟩
    · have hcop : Nat.Coprime p (n i) := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
      obtain ⟨a', ha'⟩ := exists_coset_class_of_coprime hcop r (a i)
      exact ⟨a', fun t => by simp only [hn', if_neg hpn]; exact ha' t⟩
  choose! a' ha' using hex
  have hfilt : ∀ t : ℕ, (∀ i ∈ S, ¬ ((r + p * t : ℕ) : ℤ) ≡ a i [ZMOD n i]) ↔
      (∀ i ∈ Sr, ¬ (t : ℤ) ≡ a' i [ZMOD n' i]) := by
    intro t
    constructor
    · intro h i hi
      rw [← ha' i hi]
      have := h i (mem_filter.mp hi).1
      push_cast at this
      exact this
    · intro h i hi
      by_cases hir : i ∈ Sr
      · have := h i hir
        rw [← ha' i hir] at this
        push_cast
        exact this
      · have h' : p ∣ n i ∧ ¬ a i ≡ r [ZMOD p] := by
          rw [hSr, mem_filter] at hir
          push Not at hir
          exact hir hi
        push_cast
        exact not_coset_class_of_dvd h'.1 h'.2 t
  rw [filter_congr (fun t _ => hfilt t)]
  have hzr : ∀ i ∈ S, p ∣ n i → (r : ℤ) + p * z' ≡ r [ZMOD p] := by
    intro i _ _
    rw [Int.modEq_iff_dvd]; exact ⟨-z', by ring⟩
  apply ih Sr n' a'
  · intro i hi
    have hi' := mem_filter.mp hi
    by_cases hpn : p ∣ n i
    · simp only [hn', if_pos hpn]
      have har : a i ≡ r [ZMOD p] := hi'.2.resolve_left (not_not.mpr hpn)
      obtain ⟨m, hm⟩ := hpn
      rw [hm, Nat.mul_div_cancel_left m hp.pos]
      by_contra hlt
      have h2 := hn i hi'.1
      rw [hm] at h2
      have hm1 : m = 1 := by
        rcases m with _ | _ | m
        · simp at h2
        · rfl
        · omega
      apply hz i hi'.1
      rw [hm, hm1, mul_one]
      exact (hzr i hi'.1 ⟨m, hm⟩).trans har.symm
    · simp only [hn', if_neg hpn]; exact hn i hi'.1
  · intro i hi
    have hi' := mem_filter.mp hi
    by_cases hpn : p ∣ n i
    · simp only [hn', if_pos hpn]
      obtain ⟨m, hm⟩ := hpn
      rw [hm, Nat.mul_div_cancel_left m hp.pos]
      have := hdvd i hi'.1
      rw [hm] at this
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp this
    · simp only [hn', if_neg hpn]
      have hcop : Nat.Coprime (n i) p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn).symm
      exact hcop.dvd_of_dvd_mul_left (hdvd i hi'.1)
  · intro i hi
    rw [← ha' i hi]
    exact hz i (mem_filter.mp hi).1

/-- **Uncovered residues.** If the congruences `a i (mod n i)`, `i ∈ S`, with `2 ≤ n i ∣ L`,
miss some integer `z`, then they miss at least `L / 2^|S|` of the residues `0, …, L - 1`. -/
theorem uncovered_card {ι : Type*} (L : ℕ) (hL : 0 < L) (S : Finset ι) (n : ι → ℕ) (a : ι → ℤ)
    (hn : ∀ i ∈ S, 2 ≤ n i) (hdvd : ∀ i ∈ S, n i ∣ L) (z : ℤ)
    (hz : ∀ i ∈ S, ¬ z ≡ a i [ZMOD n i]) :
    L ≤ 2 ^ S.card *
      ((range L).filter (fun x : ℕ => ∀ i ∈ S, ¬ (x : ℤ) ≡ a i [ZMOD n i])).card := by
  induction L using Nat.strong_induction_on generalizing S n a z with
  | _ L ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  have hn0 := hn i0 hi0
  have hp : (n i0).minFac.Prime := Nat.minFac_prime (by omega)
  set p := (n i0).minFac with hpdef
  obtain ⟨L', rfl⟩ : p ∣ L := (Nat.minFac_dvd _).trans (hdvd i0 hi0)
  have hL'pos : 0 < L' := by
    rcases Nat.eq_zero_or_pos L' with h | h
    · simp [h] at hL
    · exact h
  have hlt : L' < p * L' := by have := hp.two_le; nlinarith
  have ih' := fun S n a hn hd z hz => ih L' hlt hL'pos S n a hn hd z hz
  have hsplit : ((range (p * L')).filter
      (fun x : ℕ => ∀ i ∈ S, ¬ (x : ℤ) ≡ a i [ZMOD n i])).card =
      ∑ r ∈ range p, ((range L').filter
        (fun t : ℕ => ∀ i ∈ S, ¬ ((r + p * t : ℕ) : ℤ) ≡ a i [ZMOD n i])).card := by
    rw [card_filter_eq_sum_coset hp.pos]
    refine sum_congr rfl fun r hr => ?_
    exact card_coset_filter (mem_range.mp hr) _
  set U := (range (p * L')).filter (fun x : ℕ => ∀ i ∈ S, ¬ (x : ℤ) ≡ a i [ZMOD n i])
  set fib := fun r : ℕ => ((range L').filter
        (fun t : ℕ => ∀ i ∈ S, ¬ ((r + p * t : ℕ) : ℤ) ≡ a i [ZMOD n i])).card with hfib
  set P := S.filter (fun i => p ∣ n i) with hP
  set Q := S.filter (fun i => ¬ p ∣ n i) with hQ
  have hPQ : P.card + Q.card = S.card := card_filter_add_card_filter_not _
  set F := (range p).filter (fun r : ℕ => ∀ i ∈ P, ¬ a i ≡ r [ZMOD p]) with hF
  by_cases hFne : F.Nonempty
  · -- some coset is free of the classes with `p ∣ n`
    have hfree : ∀ r ∈ F, L' ≤ 2 ^ Q.card * fib r := by
      intro r hr
      have hrF := (mem_filter.mp hr).2
      have hSr : S.filter (fun i => ¬ p ∣ n i ∨ a i ≡ r [ZMOD p]) = Q := by
        apply filter_congr
        intro i hi
        constructor
        · rintro (h | h)
          · exact h
          · intro hpn
            exact hrF i (mem_filter.mpr ⟨hi, hpn⟩) h
        · exact Or.inl
      have hcopN : Nat.Coprime p (∏ i ∈ Q, n i) :=
        Nat.Coprime.prod_right fun i hi =>
          (Nat.Prime.coprime_iff_not_dvd hp).mpr (mem_filter.mp hi).2
      obtain ⟨z', hz'⟩ := exists_coset_class_of_coprime hcopN r z
      have hz'' : (r : ℤ) + p * z' ≡ z [ZMOD ((∏ i ∈ Q, n i : ℕ) : ℤ)] :=
        (hz' z').mpr (Int.ModEq.refl _)
      have hb := fiber_bound hp ih' S n a hn hdvd r z' ?_
      · rw [hSr] at hb; exact hb
      · intro i hi h
        by_cases hpn : p ∣ n i
        · exact not_coset_class_of_dvd hpn (hrF i (mem_filter.mpr ⟨hi, hpn⟩)) z' h
        · have hiQ : i ∈ Q := mem_filter.mpr ⟨hi, hpn⟩
          have hdN : (n i : ℤ) ∣ ((∏ i ∈ Q, n i : ℕ) : ℤ) := by
            exact_mod_cast dvd_prod_of_mem _ hiQ
          exact hz i hi ((hz''.of_dvd hdN).symm.trans h)
    have hsum : F.card * L' ≤ 2 ^ Q.card * U.card := by
      calc F.card * L' = ∑ _r ∈ F, L' := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ r ∈ F, 2 ^ Q.card * fib r := sum_le_sum hfree
        _ = 2 ^ Q.card * ∑ r ∈ F, fib r := (mul_sum _ _ _).symm
        _ ≤ 2 ^ Q.card * ∑ r ∈ range p, fib r :=
          Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
        _ = 2 ^ Q.card * U.card := by rw [hsplit]
    have hPF : p - F.card ≤ P.card := by
      have h1 : ((range p) \ F).card ≤ P.card := by
        apply card_le_card_of_surjOn (fun i => (a i % p).toNat)
        intro r hr
        rw [mem_coe, mem_sdiff, mem_range, hF, mem_filter] at hr
        have hr' : ∃ i ∈ P, a i ≡ r [ZMOD p] := by
          by_contra h
          push Not at h
          exact hr.2 ⟨mem_range.mpr hr.1, h⟩
        obtain ⟨i, hiP, hir⟩ := hr'
        exact ⟨i, mem_coe.mpr hiP, (modEq_natCast_iff hr.1 _).mp hir⟩
      rw [card_sdiff_of_subset (filter_subset _ _), card_range] at h1
      exact h1
    have hFp : F.card ≤ p := by simpa using Finset.card_filter_le (range p) _
    have hF1 : 1 ≤ F.card := card_pos.mpr hFne
    have hkey := le_mul_two_pow_sub hF1 hFp
    have hpow : 2 ^ (p - F.card) ≤ 2 ^ P.card := Nat.pow_le_pow_right (by norm_num) hPF
    calc p * L' ≤ F.card * 2 ^ (p - F.card) * L' := Nat.mul_le_mul_right _ hkey
      _ ≤ F.card * 2 ^ P.card * L' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = 2 ^ P.card * (F.card * L') := by ring
      _ ≤ 2 ^ P.card * (2 ^ Q.card * U.card) := Nat.mul_le_mul_left _ hsum
      _ = 2 ^ S.card * U.card := by rw [← hPQ, pow_add]; ring
  · -- every coset holds a class with `p ∣ n`: use the coset of `z`
    have hFe : ∀ r < p, ∃ i ∈ P, a i ≡ r [ZMOD p] := by
      intro r hr
      by_contra h
      push Not at h
      exact hFne ⟨r, mem_filter.mpr ⟨mem_range.mpr hr, h⟩⟩
    have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
    set r0 := (z % p).toNat with hr0
    have hr0z : (r0 : ℤ) = z % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpz.ne')
    have hr0p : r0 < p := by
      have := Int.emod_lt_of_pos z hpz
      omega
    have hb := fiber_bound hp ih' S n a hn hdvd r0 (z / p) (by
      rw [hr0z, Int.emod_add_mul_ediv]; exact hz)
    set S0 := S.filter (fun i => ¬ p ∣ n i ∨ a i ≡ r0 [ZMOD p]) with hS0
    have hcount : S0.card + (p - 1) ≤ S.card := by
      have h1 : ((range p).erase r0).card ≤
          (S.filter (fun i => ¬ (¬ p ∣ n i ∨ a i ≡ r0 [ZMOD p]))).card := by
        apply card_le_card_of_surjOn (fun i => (a i % p).toNat)
        intro r hr
        rw [mem_coe, mem_erase, mem_range] at hr
        obtain ⟨i, hiP, hir⟩ := hFe r hr.2
        refine ⟨i, ?_, (modEq_natCast_iff hr.2 _).mp hir⟩
        rw [mem_coe, mem_filter]
        refine ⟨(mem_filter.mp hiP).1, ?_⟩
        rintro (h | h)
        · exact h (mem_filter.mp hiP).2
        · have h1 := (modEq_natCast_iff hr.2 _).mp hir
          have h2 := (modEq_natCast_iff hr0p _).mp h
          exact hr.1 (h1.symm.trans h2)
      rw [card_erase_of_mem (mem_range.mpr hr0p), card_range] at h1
      have h2 : S0.card + (S.filter (fun i => ¬ (¬ p ∣ n i ∨ a i ≡ r0 [ZMOD p]))).card =
          S.card := card_filter_add_card_filter_not _
      omega
    have hfibU : fib r0 ≤ U.card := by
      rw [hsplit]
      exact single_le_sum (f := fib) (fun _ _ => Nat.zero_le _) (mem_range.mpr hr0p)
    have hpp : p ≤ 2 ^ (p - 1) := by
      have := succ_le_two_pow (p - 1)
      have := hp.two_le
      omega
    calc p * L' ≤ 2 ^ (p - 1) * L' := Nat.mul_le_mul_right _ hpp
      _ ≤ 2 ^ (p - 1) * (2 ^ S0.card * fib r0) := Nat.mul_le_mul_left _ hb
      _ = 2 ^ (S0.card + (p - 1)) * fib r0 := by rw [pow_add]; ring
      _ ≤ 2 ^ S.card * U.card :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hcount) hfibU

/-- The residues `x < n L'` with `x % n = c` number `L'`. -/
theorem card_filter_mod_eq {n L' c : ℕ} (hc : c < n) :
    ((range (n * L')).filter (fun x => x % n = c)).card = L' := by
  have h := card_coset_filter (L' := L') hc (fun _ => True)
  simp only [and_true] at h
  rw [h]
  simp

/-- **Simpson's bound** (FC `erdos_1189.variants.simpson`): every modulus of an irreducible
covering set `M` is at most `2 ^ (|M| - 1)`. -/
theorem simpson : type_of% @_root_.Erdos1189.erdos_1189.variants.simpson := by
  intro M hM n hnM
  obtain ⟨⟨hgt, a, ha⟩, hirr⟩ := hM
  have hnc := hirr _ (erase_ssubset hnM)
  have hex : ∃ z : ℤ, ∀ m ∈ M.erase n, ¬ z ≡ a m [ZMOD m] := by
    by_contra h
    push Not at h
    exact hnc ⟨fun m hm => hgt m (mem_of_mem_erase hm), a, h⟩
  obtain ⟨z, hz⟩ := hex
  have hn1 : 0 < n := by have := hgt n hnM; omega
  obtain ⟨L', hL'⟩ : n ∣ ∏ m ∈ M, m := dvd_prod_of_mem _ hnM
  have hLpos : 0 < ∏ m ∈ M, m := prod_pos fun m hm => by have := hgt m hm; omega
  have hL'pos : 0 < L' := by
    rcases Nat.eq_zero_or_pos L' with h | h
    · rw [hL', h, mul_zero] at hLpos; omega
    · exact h
  have hb := uncovered_card (∏ m ∈ M, m) hLpos (M.erase n) (fun m => m) a
    (fun m hm => hgt m (mem_of_mem_erase hm)) (fun m hm => dvd_prod_of_mem _ (mem_of_mem_erase hm))
    z hz
  rw [hL'] at hb
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn1
  set c := (a n % n).toNat with hc
  have hcn : c < n := by
    have h1 := Int.emod_lt_of_pos (a n) hnz
    have h2 := Int.emod_nonneg (a n) hnz.ne'
    omega
  have hsub : (range (n * L')).filter
      (fun x : ℕ => ∀ m ∈ M.erase n, ¬ (x : ℤ) ≡ a m [ZMOD m]) ⊆
      (range (n * L')).filter (fun x => x % n = c) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    obtain ⟨m, hm, hxm⟩ := ha x
    have hmn : m = n := by
      by_contra hne
      exact hx.2 m (mem_erase.mpr ⟨hne, hm⟩) hxm
    subst hmn
    have h1 : ((x % m : ℕ) : ℤ) = (x : ℤ) % m := by push_cast; rfl
    unfold Int.ModEq at hxm
    rw [hc, ← hxm, ← h1, Int.toNat_natCast]
  have hle := card_le_card hsub
  rw [card_filter_mod_eq hcn] at hle
  rw [card_erase_of_mem hnM] at hb
  have : n * L' ≤ 2 ^ (M.card - 1) * L' :=
    hb.trans (Nat.mul_le_mul_left _ hle)
  exact Nat.le_of_mul_le_mul_right this hL'pos

end ErdosSwarm.Erdos1189
