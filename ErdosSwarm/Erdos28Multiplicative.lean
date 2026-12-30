import Mathlib

/-!
# The multiplicative analogue of Erdős Problem 28

Problem 28 asks whether a set `A ⊆ ℕ` for which `A + A` misses only finitely many integers must
have unbounded representation counts. For products instead of sums the answer is yes, a theorem
of Erdős (1964). This file follows the idea of the short proof of Nešetřil and Rödl (1985).

* Infinite Ramsey theorem: a finite colouring of the finite subsets of `ℕ` is constant on the
  `k`-subsets of some infinite subset of any given infinite set.
* Set version: if every nonempty finite `S ⊆ X` splits as `T ∪ (S \ T)` with both parts in a
  family `F`, then some `S ⊆ X` has at least `k` such splittings.
* The theorem follows by taking for `X` a set of primes and for `S` the product of its elements.

The proof uses that a product of distinct primes splits as freely as a set does, and sums have
no such structure. It gives no new bound for the limsup in Problem 28.
-/

namespace ErdosSwarm.Erdos28

open Filter
open scoped Pointwise

/-- **Infinite Ramsey theorem** for `k`-subsets of an infinite set of natural numbers. -/
theorem exists_infinite_subset_forall_card_eq {κ : Type*} [Finite κ] (k : ℕ) :
    ∀ (c : Finset ℕ → κ) (X : Set ℕ), X.Infinite → ∃ Y ⊆ X, Y.Infinite ∧
      ∃ i, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ Y → s.card = k → c s = i := by
  classical
  induction k with
  | zero =>
    intro c X hX
    exact ⟨X, subset_rfl, hX, c ∅, fun s _ hs => by rw [Finset.card_eq_zero.1 hs]⟩
  | succ k ih =>
    intro c X hX
    -- remove the least element and make the colour of the sets starting there constant
    have step : ∀ Z : {Z : Set ℕ // Z.Infinite}, ∃ W : {W : Set ℕ // W.Infinite},
        W.1 ⊆ Z.1 ∩ Set.Ioi (sInf Z.1) ∧ ∃ i, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ W.1 →
          s.card = k → c (insert (sInf Z.1) s) = i := by
      rintro ⟨Z, hZ⟩
      have hinf : (Z ∩ Set.Ioi (sInf Z)).Infinite := by
        refine (hZ.sdiff (Set.finite_Iic (sInf Z))).mono fun x hx => ⟨hx.1, ?_⟩
        simpa using hx.2
      obtain ⟨W, hW, hWi, i, hi⟩ := ih (fun s => c (insert (sInf Z) s)) _ hinf
      exact ⟨⟨W, hWi⟩, hW, i, hi⟩
    choose next hsub col hcol using step
    let Z : ℕ → {Z : Set ℕ // Z.Infinite} := fun n => next^[n] ⟨X, hX⟩
    have hZs : ∀ n, Z (n + 1) = next (Z n) := fun n => Function.iterate_succ_apply' _ _ _
    let a : ℕ → ℕ := fun n => sInf (Z n).1
    have hanti : Antitone fun n => (Z n).1 := antitone_nat_of_succ_le fun n => by
      rw [hZs]; exact (hsub _).trans Set.inter_subset_left
    have ha : ∀ n, a n ∈ (Z n).1 := fun n => Nat.sInf_mem (Z n).2.nonempty
    have hlater : ∀ {m n}, m < n → a n ∈ (next (Z m)).1 := fun {m n} h => by
      rw [← hZs]; exact hanti (Nat.succ_le_of_lt h) (ha n)
    have hmono : StrictMono a := fun m n h => (hsub _ (hlater h)).2
    obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber fun n => col (Z n)
    refine ⟨a '' {n | col (Z n) = i}, ?_,
      (Set.infinite_coe_iff.1 hi).image hmono.injective.injOn, i, ?_⟩
    · rintro _ ⟨n, -, rfl⟩
      exact hanti (Nat.zero_le n) (ha n)
    · intro s hs hcard
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨n, hn, hmin⟩ := hs (s.min'_mem hne)
      have hins : insert (a n) (s.erase (a n)) = s :=
        Finset.insert_erase (hmin ▸ s.min'_mem hne)
      rw [← hins, ← (hn : col (Z n) = i)]
      refine hcol (Z n) _ ?_ ?_
      · intro x hx
        obtain ⟨hxn, hxs⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hx)
        obtain ⟨m, -, rfl⟩ := hs hxs
        refine hlater (hmono.lt_iff_lt.1 (lt_of_le_of_ne ?_ (Ne.symm hxn)))
        rw [hmin]; exact s.min'_le _ hxs
      · rw [Finset.card_erase_of_mem (hmin ▸ s.min'_mem hne), hcard]; rfl

/-- For a family `F` of finite sets, some infinite `Y ⊆ X` has, for every `j ≤ k`, all its
`j`-subsets in `F` or none. -/
theorem exists_infinite_subset_forall_mem_or_notMem (F : Set (Finset ℕ)) {X : Set ℕ}
    (hX : X.Infinite) (k : ℕ) : ∃ Y ⊆ X, Y.Infinite ∧ ∀ j ≤ k,
      (∀ s : Finset ℕ, (s : Set ℕ) ⊆ Y → s.card = j → s ∈ F) ∨
        ∀ s : Finset ℕ, (s : Set ℕ) ⊆ Y → s.card = j → s ∉ F := by
  have one : ∀ (j : ℕ) (Z : Set ℕ), Z.Infinite → ∃ Y ⊆ Z, Y.Infinite ∧
      ((∀ s : Finset ℕ, (s : Set ℕ) ⊆ Y → s.card = j → s ∈ F) ∨
        ∀ s : Finset ℕ, (s : Set ℕ) ⊆ Y → s.card = j → s ∉ F) := by
    intro j Z hZ
    obtain ⟨Y, hYZ, hY, i, hi⟩ := exists_infinite_subset_forall_card_eq j (fun s => s ∈ F) Z hZ
    refine ⟨Y, hYZ, hY, ?_⟩
    by_cases h : i
    · exact Or.inl fun s hs hj => (hi s hs hj).symm ▸ h
    · exact Or.inr fun s hs hj hF => h ((hi s hs hj) ▸ hF)
  induction k with
  | zero =>
    obtain ⟨Y, hYX, hY, h⟩ := one 0 X hX
    exact ⟨Y, hYX, hY, fun j hj => by rwa [Nat.le_zero.1 hj]⟩
  | succ k ih =>
    obtain ⟨Y, hYX, hY, h⟩ := ih
    obtain ⟨W, hWY, hW, h'⟩ := one (k + 1) Y hY
    refine ⟨W, hWY.trans hYX, hW, fun j hj => ?_⟩
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · exact (h j hj).imp (fun g s hs => g s (hs.trans hWY)) fun g s hs => g s (hs.trans hWY)
    · exact h'

/-- `n ≤ n.choose a` unless `a` is `0` or at least `n`. -/
theorem le_choose_of_pos_of_lt {n a : ℕ} (ha : 0 < a) (h : a < n) : n ≤ n.choose a := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    have hpos : 0 < n.choose b := Nat.choose_pos (by omega)
    rcases Nat.lt_or_ge (b + 1) n with hb | hb
    · have := ih hb
      omega
    · obtain rfl : n = b + 1 := by omega
      simp

/-- **Set version.** If every nonempty finite subset of the infinite set `X` splits into two
parts in `F`, then some nonempty finite subset of `X` has at least `k` such splittings. -/
theorem exists_le_card_splittings (F : Set (Finset ℕ))
    [DecidablePred (· ∈ F)] {X : Set ℕ} (hX : X.Infinite)
    (h : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ X → S.Nonempty → ∃ T ⊆ S, T ∈ F ∧ S \ T ∈ F) (k : ℕ) :
    ∃ S : Finset ℕ, (S : Set ℕ) ⊆ X ∧ S.Nonempty ∧
      k ≤ (S.powerset.filter fun T => T ∈ F ∧ S \ T ∈ F).card := by
  obtain ⟨Y, hYX, hY, hhom⟩ := exists_infinite_subset_forall_mem_or_notMem F hX (k + 1)
  -- sizes `a` and `b` for which all subsets of `Y` lie in `F`
  obtain ⟨a, b, ha, hb, hk, haF, hbF⟩ : ∃ a b, 0 < a ∧ 0 < b ∧ k ≤ a + b ∧
      (∀ s : Finset ℕ, (s : Set ℕ) ⊆ Y → s.card = a → s ∈ F) ∧
        ∀ s : Finset ℕ, (s : Set ℕ) ⊆ Y → s.card = b → s ∈ F := by
    obtain ⟨S, hSY, hS⟩ := hY.exists_subset_card_eq (k + 1)
    obtain ⟨T, hTS, hT, hT'⟩ := h S (hSY.trans hYX) (Finset.card_pos.1 (by omega))
    have hall : ∀ U : Finset ℕ, U ⊆ S → U ∈ F →
        ∀ s : Finset ℕ, (s : Set ℕ) ⊆ Y → s.card = U.card → s ∈ F := fun U hU hUF =>
      (hhom U.card (by have := Finset.card_le_card hU; omega)).resolve_right fun g =>
        g U ((Finset.coe_subset.2 hU).trans hSY) rfl hUF
    have h1 := hall T hTS hT
    have h2 := hall (S \ T) Finset.sdiff_subset hT'
    have hsum := Finset.card_sdiff_add_card_eq_card hTS
    rcases Nat.eq_zero_or_pos T.card with h0 | h0
    · exact ⟨(S \ T).card, (S \ T).card, by omega, by omega, by omega, h2, h2⟩
    rcases Nat.eq_zero_or_pos (S \ T).card with h0' | h0'
    · exact ⟨T.card, T.card, h0, h0, by omega, h1, h1⟩
    · exact ⟨T.card, (S \ T).card, h0, h0', by omega, h1, h2⟩
  obtain ⟨S, hSY, hS⟩ := hY.exists_subset_card_eq (a + b)
  refine ⟨S, hSY.trans hYX, Finset.card_pos.1 (by omega), ?_⟩
  calc k ≤ a + b := hk
    _ ≤ (a + b).choose a := le_choose_of_pos_of_lt ha (by omega)
    _ = (S.powersetCard a).card := by rw [Finset.card_powersetCard, hS]
    _ ≤ _ := Finset.card_le_card fun T hT => by
      obtain ⟨hTS, hTa⟩ := Finset.mem_powersetCard.1 hT
      have hsum := Finset.card_sdiff_add_card_eq_card hTS
      have hTY : (T : Set ℕ) ⊆ Y := (Finset.coe_subset.2 hTS).trans hSY
      have hTY' : ((S \ T : Finset ℕ) : Set ℕ) ⊆ Y :=
        (Finset.coe_subset.2 Finset.sdiff_subset).trans hSY
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTS, haF T hTY hTa,
        hbF _ hTY' (by omega)⟩

open Classical in
/-- **Erdős (1964).** If `A * A` contains all but finitely many natural numbers, then beyond
every `N` some `n` is a product `a * b` for at least `k` ordered pairs in `A × A`. -/
theorem exists_lt_le_card_mul_eq (A : Set ℕ) (hA : (A * A)ᶜ.Finite) (k N : ℕ) :
    ∃ n, N < n ∧ k ≤ (n.divisorsAntidiagonal.filter fun p => p.1 ∈ A ∧ p.2 ∈ A).card := by
  obtain ⟨B, hB⟩ := hA.bddAbove
  let X : Set ℕ := {p | p.Prime} \ Set.Iic (max B N)
  have hX : X.Infinite := Nat.infinite_setOfPred_prime.sdiff (Set.finite_Iic _)
  have hprime : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ X → ∀ p ∈ S, p.Prime := fun S hS p hp => (hS hp).1
  have hlarge : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ X → S.Nonempty → max B N < ∏ p ∈ S, p := by
    rintro S hS ⟨p, hp⟩
    refine (not_le.1 (hS hp).2).trans_le (Nat.le_of_dvd ?_ (Finset.dvd_prod_of_mem _ hp))
    exact Finset.prod_pos fun q hq => (hprime S hS q hq).pos
  let F : Set (Finset ℕ) := {T | ∏ p ∈ T, p ∈ A}
  obtain ⟨S, hSX, hSne, hS⟩ := exists_le_card_splittings F hX (fun S hSX hSne => by
    have hmem : ∏ p ∈ S, p ∈ A * A := by
      by_contra hn
      exact absurd (hB hn) (not_le.2 ((le_max_left _ _).trans_lt (hlarge S hSX hSne)))
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.1 hmem
    have hsq : Squarefree (∏ p ∈ S, p) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
        fun p hp => (hprime S hSX p hp).squarefree
      exact Nat.coprime_iff_isRelPrime.1
        ((Nat.coprime_primes (hprime S hSX p hp) (hprime S hSX q hq)).2 hpq)
    have h0 : a * b ≠ 0 := hab ▸ hsq.ne_zero
    have hpf : a.primeFactors ∪ b.primeFactors = S := by
      rw [← Nat.primeFactors_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), hab,
        Nat.primeFactors_prod (hprime S hSX)]
    have hcop : a.Coprime b := Nat.coprime_of_squarefree_mul (hab ▸ hsq)
    have hdiff : S \ a.primeFactors = b.primeFactors := by
      rw [← hpf, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint]
      exact hcop.disjoint_primeFactors.symm
    refine ⟨a.primeFactors, hpf ▸ Finset.subset_union_left, ?_, ?_⟩
    · change ∏ p ∈ a.primeFactors, p ∈ A
      rwa [Nat.prod_primeFactors_of_squarefree (hab ▸ hsq).of_mul_left]
    · change ∏ p ∈ S \ a.primeFactors, p ∈ A
      rwa [hdiff, Nat.prod_primeFactors_of_squarefree (hab ▸ hsq).of_mul_right]) k
  refine ⟨∏ p ∈ S, p, (le_max_right _ _).trans_lt (hlarge S hSX hSne), hS.trans ?_⟩
  refine Finset.card_le_card_of_injOn (fun T => (∏ p ∈ T, p, ∏ p ∈ S \ T, p)) ?_ ?_
  · intro T hT
    obtain ⟨hTS, h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hT)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Nat.mem_divisorsAntidiagonal.2 ⟨?_, ?_⟩, h1, h2⟩)
    · rw [mul_comm]; exact Finset.prod_sdiff (Finset.mem_powerset.1 hTS)
    · exact (Nat.zero_le _).trans_lt (hlarge S hSX hSne) |>.ne'
  · intro T hT U hU hTU
    have hsub : ∀ V : Finset ℕ, V ⊆ S → Nat.primeFactors (∏ p ∈ V, p) = V := fun V hV =>
      Nat.primeFactors_prod fun p hp => hprime S hSX p (hV hp)
    have hT' := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hT)).1
    have hU' := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hU)).1
    rw [← hsub T hT', ← hsub U hU']
    exact congrArg Nat.primeFactors (Prod.ext_iff.1 hTU).1

open Classical in
/-- **Problem 28 for products.** If `A * A` contains all but finitely many natural numbers, then
the number of ordered pairs in `A × A` with product `n` has limsup `∞`. -/
theorem limsup_card_mul_eq_top (A : Set ℕ) (hA : (A * A)ᶜ.Finite) :
    limsup (fun n : ℕ => ((n.divisorsAntidiagonal.filter
      fun p => p.1 ∈ A ∧ p.2 ∈ A).card : ℕ∞)) atTop = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.2 fun k => le_limsup_of_frequently_le' ?_
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨n, hn, hk⟩ := exists_lt_le_card_mul_eq A hA k N
  exact ⟨n, hn.le, by exact_mod_cast hk⟩

end ErdosSwarm.Erdos28
