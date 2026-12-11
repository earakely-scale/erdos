import ErdosSwarm.Erdos650Two

/-!
# Erdős Problem 650: the Erdős–Surányi lower bound `√m ≤ f(m)`

Fix `A ⊆ {1, …, N}` with `|A| = m` and `x ≥ 1`. Let `B` be the integers in `(x, x + 2N)`, and let
`P ⊆ A × B` be a matching (`a ∣ b`, injective in both coordinates) of maximum size `k`.

* If `a ∈ A` is unmatched, every multiple of `a` in `B` is already used by `P` (`blocked`).
* For `a < N` the first two multiples `c, c + a` of `a` above `x` both lie in `B`, so an unmatched
  `a < N` gives a 2-set `{c, c + a}` of used values, and `a ↦ {c, c + a}` is injective.
  Hence `m ≤ k + C(k, 2) + 1` (`card_le_matching`), the `+ 1` for `a = N`.
* This gives `m ≤ k²` except at `m = 2`, which is the accepted `good_two_two`. So `⌈√m⌉` is
  admissible (`good_ceil_sqrt`), and `erdos_suranyi : √m ≤ f m` follows.
-/

namespace ErdosSwarm.Erdos650.Suranyi

open _root_.Erdos650 ErdosSwarm.Erdos650

/-- The integers in the open interval `(x, x + 2N)`. -/
noncomputable def win (N : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range (⌈x⌉₊ + 2 * N + 1)).filter fun b : ℕ => x < b ∧ (b : ℝ) < x + 2 * N

theorem mem_win {N : ℕ} {x : ℝ} {b : ℕ} :
    b ∈ win N x ↔ x < b ∧ (b : ℝ) < x + 2 * N := by
  unfold win
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h2 : (b : ℝ) < (⌈x⌉₊ : ℝ) + 2 * N := by linarith [h.2]
    have h3 : (b : ℝ) < ((⌈x⌉₊ + 2 * N + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3

/-- A matching between `A` and `win N x`. -/
def Valid (A W : Finset ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  P ⊆ A ×ˢ W ∧ (∀ p ∈ P, p.1 ∣ p.2) ∧ Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) ∧
    Set.InjOn Prod.snd (P : Set (ℕ × ℕ))

/-- A maximum matching exists. -/
theorem exists_max (A W : Finset ℕ) :
    ∃ P, Valid A W P ∧ ∀ Q, Valid A W Q → Q.card ≤ P.card := by
  classical
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image
    ((A ×ˢ W).powerset.filter (Valid A W)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _,
      Finset.empty_subset _, by simp, by simp, by simp⟩⟩
  refine ⟨P, (Finset.mem_filter.1 hP).2, fun Q hQ => hmax Q ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hQ.1, hQ⟩

/-- In a maximum matching, every multiple in `W` of an unmatched `a ∈ A` is used. -/
theorem blocked {A W : Finset ℕ} {P : Finset (ℕ × ℕ)} (hP : Valid A W P)
    (hmax : ∀ Q, Valid A W Q → Q.card ≤ P.card) {a b : ℕ} (ha : a ∈ A)
    (hna : a ∉ P.image Prod.fst) (hb : b ∈ W) (hab : a ∣ b) : b ∈ P.image Prod.snd := by
  classical
  by_contra hnb
  have hnotin : (a, b) ∉ P := fun h => hna (Finset.mem_image.2 ⟨_, h, rfl⟩)
  have hQ : Valid A W (insert (a, b) P) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset (Finset.mem_product.2 ⟨ha, hb⟩) hP.1
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hab
      · exact hP.2.1 p hp
    · rw [Finset.coe_insert, Set.injOn_insert (by exact_mod_cast hnotin)]
      refine ⟨hP.2.2.1, ?_⟩
      rintro ⟨p, hp, hpa⟩
      exact hna (Finset.mem_image.2 ⟨p, hp, hpa⟩)
    · rw [Finset.coe_insert, Set.injOn_insert (by exact_mod_cast hnotin)]
      refine ⟨hP.2.2.2, ?_⟩
      rintro ⟨p, hp, hpb⟩
      exact hnb (Finset.mem_image.2 ⟨p, hp, hpb⟩)
  have := hmax _ hQ
  rw [Finset.card_insert_of_notMem hnotin] at this
  omega

/-- The first multiple of `a` above `x`. -/
noncomputable def first (x : ℝ) (a : ℕ) : ℕ := a * (⌊x / a⌋₊ + 1)

/-- The key count: `|A| ≤ k + C(k, 2) + 1` for a maximum matching of size `k`. -/
theorem card_le_matching {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) {x : ℝ}
    (hx : 1 ≤ x) {P : Finset (ℕ × ℕ)} (hP : Valid A (win N x) P)
    (hmax : ∀ Q, Valid A (win N x) Q → Q.card ≤ P.card) :
    A.card ≤ P.card + P.card.choose 2 + 1 ∧ (A.Nonempty → 1 ≤ P.card) := by
  classical
  have hx0 : (0 : ℝ) ≤ x := by linarith
  set U := P.image Prod.snd with hU
  set MA := P.image Prod.fst with hMA
  have hUc : U.card = P.card := Finset.card_image_of_injOn hP.2.2.2
  have hMAc : MA.card = P.card := Finset.card_image_of_injOn hP.2.2.1
  -- facts about `first`
  have hfirst : ∀ a ∈ A, x < (first x a : ℝ) ∧ (first x a : ℝ) ≤ x + a ∧ 1 ≤ a ∧ a ≤ N := by
    intro a ha
    have h := Finset.mem_Icc.1 (hA ha)
    obtain ⟨h1, h2⟩ := first_multiple h.1 hx0
    exact ⟨h1, h2, h.1, h.2⟩
  have hfirst_win : ∀ a ∈ A, first x a ∈ win N x := by
    intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := hfirst a ha
    have : (a : ℝ) ≤ N := by exact_mod_cast h4
    have : (1 : ℝ) ≤ a := by exact_mod_cast h3
    exact mem_win.2 ⟨h1, by linarith⟩
  have hsecond_win : ∀ a ∈ A, a < N → first x a + a ∈ win N x := by
    intro a ha haN
    obtain ⟨h1, h2, h3, h4⟩ := hfirst a ha
    have : (a : ℝ) + 1 ≤ N := by exact_mod_cast haN
    refine mem_win.2 ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hdvd1 : ∀ a, a ∣ first x a := fun a => Dvd.intro _ rfl
  -- unmatched elements below `N` inject into the 2-subsets of `U`
  set Bl := (A \ MA).filter (· < N) with hBl
  have hBl_card : Bl.card ≤ P.card.choose 2 := by
    rw [← hUc, ← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun a => ({first x a, first x a + a} : Finset ℕ))
      ?_ ?_
    · intro a ha
      obtain ⟨ha, haN⟩ := Finset.mem_filter.1 ha
      obtain ⟨haA, haM⟩ := Finset.mem_sdiff.1 ha
      have h1 := (hfirst a haA).2.2.1
      refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact blocked hP hmax haA haM (hfirst_win a haA) (hdvd1 a)
        · rw [Finset.mem_singleton.1 hb]
          exact blocked hP hmax haA haM (hsecond_win a haA haN)
            (Dvd.dvd.add (hdvd1 a) dvd_rfl)
      · exact Finset.card_pair (by omega)
    · intro a ha a' ha' h
      have ha1 := (hfirst a (Finset.mem_sdiff.1 (Finset.mem_filter.1 ha).1).1).2.2.1
      have ha1' := (hfirst a' (Finset.mem_sdiff.1 (Finset.mem_filter.1 ha').1).1).2.2.1
      simp only at h
      have e1 : first x a ∈ ({first x a', first x a' + a'} : Finset ℕ) := by
        rw [← h]; simp
      have e2 : first x a + a ∈ ({first x a', first x a' + a'} : Finset ℕ) := by
        rw [← h]; simp
      have e3 : first x a' ∈ ({first x a, first x a + a} : Finset ℕ) := by
        rw [h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2 e3
      omega
  -- the unmatched elements not below `N` are at most `{N}`
  have hrest : ((A \ MA).filter (fun a => ¬ a < N)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    have ha' := (Finset.mem_filter.1 ha)
    have hb' := (Finset.mem_filter.1 hb)
    have := (hfirst a (Finset.mem_sdiff.1 ha'.1).1).2.2.2
    have := (hfirst b (Finset.mem_sdiff.1 hb'.1).1).2.2.2
    omega
  have hsplit : Bl.card + ((A \ MA).filter (fun a => ¬ a < N)).card = (A \ MA).card :=
    Finset.card_filter_add_card_filter_not _
  have hsd : A.card ≤ MA.card + (A \ MA).card := by
    have := Finset.card_sdiff_add_card_inter A MA
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := MA))
    omega
  refine ⟨by omega, fun hne => ?_⟩
  obtain ⟨a, ha⟩ := hne
  by_cases haM : a ∈ MA
  · rw [← hMAc]; exact Finset.card_pos.2 ⟨a, haM⟩
  · have := blocked hP hmax ha haM (hfirst_win a ha) (hdvd1 a)
    rw [← hUc]; exact Finset.card_pos.2 ⟨_, this⟩

/-- A matching with at least `r` pairs gives the data in `Good`. -/
theorem good_of_matching {N r : ℕ} {A : Finset ℕ} {x : ℝ} {P : Finset (ℕ × ℕ)}
    (hP : Valid A (win N x) P) (hr : r ≤ P.card) :
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i) := by
  classical
  let e : Fin r → P := fun i => P.equivFin.symm (Fin.castLE hr i)
  have he : Function.Injective e := fun i j h =>
    Fin.castLE_injective hr (P.equivFin.symm.injective h)
  have hmem : ∀ i, ((e i : ℕ × ℕ)) ∈ P := fun i => (e i).2
  refine ⟨fun i => (e i : ℕ × ℕ).1, fun i => (e i : ℕ × ℕ).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact he (Subtype.ext (hP.2.2.1 (hmem i) (hmem j) h))
  · intro i j h
    exact he (Subtype.ext (hP.2.2.2 (hmem i) (hmem j) h))
  · intro i
    exact (Finset.mem_product.1 (hP.1 (hmem i))).1
  · intro i
    exact mem_win.1 (Finset.mem_product.1 (hP.1 (hmem i))).2
  · intro i
    exact hP.2.1 _ (hmem i)

/-- `m ≤ k + C(k, 2) + 1` with `m ≠ 2` and `k ≥ 1` when `m ≥ 1` gives `m ≤ k²`. -/
theorem le_sq_of_count {m k : ℕ} (h : m ≤ k + k.choose 2 + 1) (h2 : m ≠ 2)
    (hk : 1 ≤ m → 1 ≤ k) : m ≤ k ^ 2 := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · simp at h
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [hm]
      · exact absurd (hk hm) (by norm_num)
    · simp at h
      omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hc : (j + 2).choose 2 * 2 ≤ (j + 2) * (j + 2 - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_le_self _ 2
    have : j + 2 - 1 = j + 1 := by omega
    rw [this] at hc
    nlinarith

/-- `⌈√m⌉` is admissible for `f m`. -/
theorem good_ceil_sqrt (m : ℕ) : Good m ⌈Real.sqrt m⌉₊ := by
  rcases eq_or_ne m 2 with rfl | h2
  · have : ⌈Real.sqrt ((2 : ℕ) : ℝ)⌉₊ = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      push_cast
      constructor
      · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [this]
    exact good_two_two
  · intro N A hA hcard x hx
    obtain ⟨P, hP, hmax⟩ := exists_max A (win N x)
    obtain ⟨hc, hne⟩ := card_le_matching hA hx hP hmax
    rw [hcard] at hc
    have hsq : m ≤ P.card ^ 2 := le_sq_of_count hc h2 fun hm =>
      hne (Finset.card_pos.1 (by omega))
    refine good_of_matching hP (Nat.ceil_le.2 ?_)
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast hsq

/-- **Erdős–Surányi.** `√m ≤ f(m)`. -/
theorem f_ge_ceil_sqrt (m : ℕ) : ⌈Real.sqrt m⌉₊ ≤ f m := by
  rw [f_eq]
  exact le_csSup ⟨m, fun r hr => le_of_good hr⟩ (good_ceil_sqrt m)

/-- **Erdős #650, Erdős–Surányi.** The FC statement `√m ≤ f m`. -/
theorem erdos_suranyi : type_of% @_root_.Erdos650.erdos_650.variants.erdos_suranyi := by
  intro m
  exact (Nat.le_ceil _).trans (by exact_mod_cast f_ge_ceil_sqrt m)

end ErdosSwarm.Erdos650.Suranyi
