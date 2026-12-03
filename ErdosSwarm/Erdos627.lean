import Mathlib
import FormalConjectures.ErdosProblems.«627»

/-!
# Erdős Problem 627: basic facts about chromatic number and independence number
-/

namespace ErdosSwarm.Erdos627

open SimpleGraph

/-- `n ≤ χ(G) · α(G)`: every colour class of an optimal colouring is independent, so has at most
`α(G)` vertices. -/
theorem card_le_chromaticNumber_mul_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.chromaticNumber.toNat * G.indepNum := by
  classical
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  have hfib : ∀ c : Fin G.chromaticNumber.toNat,
      (Finset.univ.filter fun v => C v = c).card ≤ G.indepNum := by
    intro c
    apply IsIndepSet.card_le_indepNum
    have := C.isIndepSet_colorClass c
    simpa [Coloring.colorClass] using this
  calc Fintype.card V
      = ∑ c : Fin G.chromaticNumber.toNat, (Finset.univ.filter fun v => C v = c).card := by
        rw [← Finset.card_univ]
        exact Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ (C v))
    _ ≤ ∑ _c : Fin G.chromaticNumber.toNat, G.indepNum := Finset.sum_le_sum fun c _ => hfib c
    _ = G.chromaticNumber.toNat * G.indepNum := by simp

section binomial_estimate

open Nat

/-! ## A binomial estimate

For `k ≥ 3` and `n² ≤ 2^k`, `2 * C(n, k) < 2 ^ C(k, 2)`. Proof idea: `k! * C(n, k) = n.descFactorial k ≤ n ^ k`, so
`(k! * C(n, k))² ≤ n ^ (2k) ≤ 2 ^ (k * k)`. Since `4 * 2 ^ k < (k!)²` for `k ≥ 3`, we get
`4 * C(n, k)² * 2 ^ k < 2 ^ (k * k)`, that is `(2 * C(n, k))² < (2 ^ C(k, 2))²`. -/


/-- `4 * 2 ^ k < (k !) ^ 2` for `k ≥ 3`. -/
theorem four_mul_two_pow_lt_factorial_sq (k : ℕ) (hk : 3 ≤ k) : 4 * 2 ^ k < (k !) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 1 ≤ k ! := Nat.factorial_pos k
    have hk1 : 4 ≤ (k + 1) ^ 2 := by nlinarith
    calc 4 * 2 ^ (k + 1) = 2 * (4 * 2 ^ k) := by ring
      _ < 2 * (k !) ^ 2 := by omega
      _ ≤ (k + 1) ^ 2 * (k !) ^ 2 := by nlinarith [Nat.zero_le ((k !) ^ 2)]
      _ = ((k + 1) !) ^ 2 := by rw [Nat.factorial_succ]; ring

/-- `2 * C(k, 2) = k * (k - 1)`. -/
theorem two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rcases k with _ | k
  · simp
  · rw [Nat.choose_two_right]
    have : Even ((k + 1) * (k + 1 - 1)) := by simpa using Nat.even_mul_pred_self (k + 1)
    obtain ⟨m, hm⟩ := this
    rw [hm]; omega

theorem two_mul_choose_lt (n k : ℕ) (hk : 3 ≤ k) (hn : n ^ 2 ≤ 2 ^ k) :
    2 * n.choose k < 2 ^ k.choose 2 := by
  set c := n.choose k with hc
  have h1 : k ! * c ≤ n ^ k := by
    rw [hc, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have h2 : (k ! * c) ^ 2 ≤ 2 ^ (k * k) := by
    calc (k ! * c) ^ 2 ≤ (n ^ k) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (n ^ 2) ^ k := by ring
      _ ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left hn k
      _ = 2 ^ (k * k) := by rw [← pow_mul]
  have h3 := four_mul_two_pow_lt_factorial_sq k hk
  have hkk : k * k = k * (k - 1) + k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [Nat.mul_succ]
  have h4 : 4 * c ^ 2 * 2 ^ k < 2 ^ (k * k) ∨ c = 0 := by
    rcases Nat.eq_zero_or_pos c with h | h
    · exact Or.inr h
    · left
      calc 4 * c ^ 2 * 2 ^ k = c ^ 2 * (4 * 2 ^ k) := by ring
        _ < c ^ 2 * (k !) ^ 2 := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (k ! * c) ^ 2 := by ring
        _ ≤ 2 ^ (k * k) := h2
  rcases h4 with h4 | h0
  · have e : (2 ^ k.choose 2) ^ 2 = 2 ^ (k * (k - 1)) := by
      rw [← pow_mul, mul_comm, two_mul_choose_two]
    have h4' : 2 ^ k * (4 * c ^ 2) < 2 ^ k * 2 ^ (k * (k - 1)) := by
      calc 2 ^ k * (4 * c ^ 2) = 4 * c ^ 2 * 2 ^ k := by ring
        _ < 2 ^ (k * k) := h4
        _ = 2 ^ k * 2 ^ (k * (k - 1)) := by rw [hkk]; ring
    have h5 : 4 * c ^ 2 < (2 ^ k.choose 2) ^ 2 := by
      rw [e]; exact lt_of_mul_lt_mul_left h4' (Nat.zero_le _)
    by_contra hcon
    have h6 := Nat.pow_le_pow_left (not_lt.mp hcon) 2
    nlinarith [h5, h6]
  · rw [h0]; positivity

end binomial_estimate

/-- Greedy colouring: if every set of at least `m` vertices contains an independent set of size `t`, remove
independent sets of size `t` one colour at a time; fewer than `m` vertices remain, and each takes its own colour. -/
theorem colorable_of_large_indep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {t m : ℕ}
    (ht : 0 < t)
    (h : ∀ s : Finset V, m ≤ s.card → ∃ u ⊆ s, G.IsIndepSet (u : Set V) ∧ t ≤ u.card) :
    G.Colorable (Fintype.card V / t + m) := by
  have key : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ∃ f : V → ℕ, (∀ x ∈ S, f x < S.card / t + m) ∧
        ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS
      by_cases hm : S.card < m
      · refine ⟨fun x => if hx : x ∈ S then (S.equivFin ⟨x, hx⟩ : ℕ) else 0, ?_, ?_⟩
        · intro x hx
          simp only [hx, dite_true]
          have := (S.equivFin ⟨x, hx⟩).isLt
          have := Nat.zero_le (S.card / t)
          omega
        · intro x hx y hy hxy heq
          simp only [hx, hy, dite_true] at heq
          have := S.equivFin.injective (Fin.ext heq)
          exact G.ne_of_adj hxy (congrArg Subtype.val this)
      · have hm' : m ≤ S.card := not_lt.mp hm
        obtain ⟨u, huS, hind, htu⟩ := h S hm'
        have hupos : 0 < u.card := lt_of_lt_of_le ht htu
        have hule : u.card ≤ S.card := Finset.card_le_card huS
        have hsd : (S \ u).card = S.card - u.card := Finset.card_sdiff_of_subset huS
        have hlt : (S \ u).card < n := by omega
        obtain ⟨f', hf'b, hf'p⟩ := ih _ hlt (S \ u) rfl
        have hcard : (S \ u).card + t ≤ S.card := by omega
        have hdiv : (S \ u).card / t + 1 ≤ S.card / t := by
          calc (S \ u).card / t + 1 = ((S \ u).card + t) / t := (Nat.add_div_right _ ht).symm
            _ ≤ S.card / t := Nat.div_le_div_right hcard
        refine ⟨fun x => if x ∈ u then (S \ u).card / t + m else f' x, ?_, ?_⟩
        · intro x hx
          by_cases hxu : x ∈ u
          · simp only [hxu, if_true]; omega
          · simp only [hxu, if_false]
            have := hf'b x (Finset.mem_sdiff.mpr ⟨hx, hxu⟩)
            omega
        · intro x hx y hy hxy
          by_cases hxu : x ∈ u <;> by_cases hyu : y ∈ u
          · exact absurd hxy (hind (Finset.mem_coe.mpr hxu) (Finset.mem_coe.mpr hyu) (G.ne_of_adj hxy))
          · have := hf'b y (Finset.mem_sdiff.mpr ⟨hy, hyu⟩)
            simp only [hxu, hyu, if_true, if_false]
            omega
          · have := hf'b x (Finset.mem_sdiff.mpr ⟨hx, hxu⟩)
            simp only [hxu, hyu, if_true, if_false]
            omega
          · simp only [hxu, hyu, if_false]
            exact hf'p x (Finset.mem_sdiff.mpr ⟨hx, hxu⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyu⟩) hxy
  obtain ⟨f, hb, hp⟩ := key _ Finset.univ rfl
  rw [Finset.card_univ] at hb
  exact ⟨SimpleGraph.Coloring.mk (fun x => ⟨f x, hb x (Finset.mem_univ x)⟩)
    (fun {x y} hxy heq => hp x (Finset.mem_univ x) y (Finset.mem_univ y) hxy (Fin.mk.inj heq))⟩

section ramsey

open Classical in
/-- Finset form of the Erdős–Szekeres bound. -/
theorem exists_indep_aux {V : Type*} (G : SimpleGraph V) : ∀ (k t : ℕ) (s : Finset V),
    (∀ T ⊆ s, G.IsClique (T : Set V) → T.card ≤ k) → (k + t).choose k ≤ s.card →
    ∃ I ⊆ s, G.IsIndepSet (I : Set V) ∧ t + 1 ≤ I.card := by
  intro k
  induction k with
  | zero =>
    intro t s hcl hc
    simp only [Nat.zero_add, Nat.choose_zero_right] at hc
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hc
    have := hcl {v} (by simpa using hv) (by simp)
    simp at this
  | succ k ihk =>
    intro t
    induction t with
    | zero =>
      intro s hcl hc
      have : 0 < s.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hc
      obtain ⟨v, hv⟩ := Finset.card_pos.mp this
      exact ⟨{v}, by simpa using hv, by simp, by simp⟩
    | succ t iht =>
      intro s hcl hc
      have : 0 < s.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hc
      obtain ⟨v, hv⟩ := Finset.card_pos.mp this
      set N := s.filter (fun w => G.Adj v w) with hN
      set M := (s.erase v).filter (fun w => ¬ G.Adj v w) with hM
      have hcard : N.card + M.card = s.card - 1 := by
        have h1 : N.card + M.card = (s.erase v).card := by
          have hN' : N = (s.erase v).filter (fun w => G.Adj v w) := by
            ext w; simp only [hN, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨⟨(G.ne_of_adj h2).symm, h1⟩, h2⟩
            · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
          rw [hN', hM]; exact Finset.card_filter_add_card_filter_not _
        rw [h1, Finset.card_erase_of_mem hv]
      have hsplit : (k + 1 + (t + 1)).choose (k + 1) =
          (k + (t + 1)).choose k + (k + 1 + t).choose (k + 1) := by
        have : k + 1 + (t + 1) = (k + (t + 1)) + 1 := by omega
        rw [this, Nat.choose_succ_succ]
        congr 2; omega
      by_cases h : (k + (t + 1)).choose k ≤ N.card
      · obtain ⟨I, hI, hIi, hIc⟩ := ihk (t + 1) N (by
          intro T hT hTc
          have hvT : v ∉ T := fun hvT => by
            have := hT hvT
            simp [hN] at this
          have hcl' := hcl (insert v T) (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hv
            · exact (Finset.mem_filter.mp (hT hx)).1) (by
            rw [Finset.coe_insert]
            refine hTc.insert fun b hb _ => ?_
            exact (Finset.mem_filter.mp (hT hb)).2)
          rw [Finset.card_insert_of_notMem hvT] at hcl'
          omega) h
        exact ⟨I, hI.trans (Finset.filter_subset _ _), hIi, hIc⟩
      · have h2 : (k + 1 + t).choose (k + 1) ≤ M.card := by omega
        obtain ⟨I, hI, hIi, hIc⟩ := iht M (fun T hT hTc =>
          hcl T (hT.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))) hTc) h2
        have hvI : v ∉ I := fun hvI => by
          have := hI hvI
          simp [hM] at this
        refine ⟨insert v I, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hv
          · exact (Finset.mem_erase.mp ((Finset.mem_filter.mp (hI hx)).1)).2
        · rw [Finset.coe_insert]
          refine hIi.insert fun b hb _ => ?_
          have := (Finset.mem_filter.mp (hI hb)).2
          exact ⟨this, fun h' => this h'.symm⟩
        · rw [Finset.card_insert_of_notMem hvI]; omega

/-- Erdős–Szekeres: `R(k+1, t+1) ≤ C(k+t, k)`. -/
theorem indepNum_ge_of_cliqueNum_le {V : Type*} [Fintype V] (G : SimpleGraph V) {k t : ℕ}
    (hω : G.cliqueNum ≤ k) (hn : Nat.choose (k + t) k ≤ Fintype.card V) : t + 1 ≤ G.indepNum := by
  classical
  obtain ⟨I, -, hI, hc⟩ := exists_indep_aux G k t Finset.univ
    (fun T _ hT => (hT.card_le_cliqueNum (t := T)).trans hω) (by simpa using hn)
  exact hc.trans (hI.card_le_indepNum)

end ramsey


section binomial_choice

open Nat

/-! ## Choosing `t` and `m`: `C(k+t-1,k) ≤ exp(5√(k(t-1)))`, then the estimate. -/

theorem choose_add_le_exp_aux (a b : ℕ) (h : a ≤ b) :
    (((a + b).choose a : ℕ) : ℝ) ≤ Real.exp (5 * √((a : ℝ) * b)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (a : ℝ) ≤ b := by exact_mod_cast h
  set y : ℝ := 2 * b / a with hy
  have hbpos : (0 : ℝ) < b := lt_of_lt_of_le haR hbR
  have hy0 : 0 < y := by positivity
  have h1 : (((a + b).choose a : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ a / (a ! : ℝ) :=
    Nat.choose_le_pow_div a (a + b)
  have h2 := Real.pow_div_factorial_le_exp (a : ℝ) haR.le a
  have hfac : (0 : ℝ) < (a ! : ℝ) := by exact_mod_cast Nat.factorial_pos a
  have h3 : ((a + b : ℕ) : ℝ) ^ a / (a ! : ℝ) ≤ y ^ a * Real.exp a := by
    have e1 : (a : ℝ) ^ a / (a ! : ℝ) ≤ Real.exp a := h2
    rw [div_le_iff₀ hfac] at e1
    have hap : (0 : ℝ) < (a : ℝ) ^ a := by positivity
    have : ((a + b : ℕ) : ℝ) ^ a ≤ (2 * b : ℝ) ^ a := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast; linarith
    rw [div_le_iff₀ hfac]
    calc ((a + b : ℕ) : ℝ) ^ a ≤ (2 * b : ℝ) ^ a := this
      _ = y ^ a * (a : ℝ) ^ a := by rw [hy, div_pow, div_mul_cancel₀ _ hap.ne']
      _ ≤ y ^ a * (Real.exp a * (a ! : ℝ)) := by gcongr
      _ = y ^ a * Real.exp a * (a ! : ℝ) := by ring
  have hs : Real.sqrt y ≤ Real.exp (Real.sqrt y - 1) := by
    have := Real.add_one_le_exp (Real.sqrt y - 1); linarith
  have hy1 : y ≤ Real.exp (2 * (Real.sqrt y - 1)) := by
    have hsq : y = Real.sqrt y ^ 2 := (Real.sq_sqrt hy0.le).symm
    calc y = Real.sqrt y ^ 2 := hsq
      _ ≤ Real.exp (Real.sqrt y - 1) ^ 2 := by gcongr
      _ = Real.exp (2 * (Real.sqrt y - 1)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h4 : y ^ a ≤ Real.exp (a * (2 * (Real.sqrt y - 1))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hy0.le hy1 a
  have h5 : (a : ℝ) * Real.sqrt y ≤ 2 * √((a : ℝ) * b) := by
    have : (a : ℝ) * Real.sqrt y = Real.sqrt (2 * ((a : ℝ) * b)) := by
      have : 2 * ((a : ℝ) * b) = (a : ℝ) ^ 2 * y := by rw [hy]; field_simp
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq haR.le]
    rw [this, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    gcongr
  calc (((a + b).choose a : ℕ) : ℝ) ≤ y ^ a * Real.exp a := h1.trans h3
    _ ≤ Real.exp (a * (2 * (Real.sqrt y - 1))) * Real.exp a := by gcongr
    _ = Real.exp (a * (2 * (Real.sqrt y - 1)) + a) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (5 * √((a : ℝ) * b)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_nonneg ((a : ℝ) * b)]

theorem choose_add_le_exp (a b : ℕ) :
    (((a + b).choose a : ℕ) : ℝ) ≤ Real.exp (5 * √((a : ℝ) * b)) := by
  rcases le_total a b with h | h
  · exact choose_add_le_exp_aux a b h
  · have := choose_add_le_exp_aux b a h
    rw [add_comm b a, mul_comm (b : ℝ) a] at this
    rwa [Nat.choose_symm_add]

theorem exists_t_m : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ, 1 ≤ k →
    ∃ t m : ℕ, 0 < t ∧ Nat.choose (k + t - 1) k ≤ m ∧
      ((n / t + m : ℕ) : ℝ) ≤ C * k * ((n : ℝ) / Real.logb 2 n ^ 2) := by
  refine ⟨1024, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn k hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set L : ℝ := Real.logb 2 n with hLdef
  have hL1 : 1 ≤ L := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hn2
    simpa [hLdef] using this
  have hL0 : 0 < L := by linarith
  have hnexp : (n : ℝ) = Real.exp (Real.log 2 * L) := by
    have h := Real.rpow_logb (b := 2) (x := n) (by norm_num) (by norm_num) hnpos
    rw [← h, Real.rpow_def_of_pos (by norm_num)]
  have hl2 := Real.log_two_gt_d9
  -- key estimate
  have hkey : Real.exp (5 * L / 16) * L ^ 2 ≤ 256 * n := by
    have h1 : Real.exp (Real.log 2 * L) = Real.exp (5 * L / 16) * Real.exp (L * (Real.log 2 - 5 / 16)) := by
      rw [← Real.exp_add]; ring_nf
    have hd : 0 ≤ Real.log 2 - 5 / 16 - 0.38 := by linarith
    have hmd := mul_nonneg hL0.le hd
    have hxn : 0 ≤ L * (Real.log 2 - 5 / 16) := by linarith
    have h2 := Real.quadratic_le_exp_of_nonneg hxn
    have h3 : L ^ 2 ≤ 256 * Real.exp (L * (Real.log 2 - 5 / 16)) := by
      have hx : 0.38 * L ≤ L * (Real.log 2 - 5 / 16) := by linarith
      have hx2 : (0.38 * L) ^ 2 ≤ (L * (Real.log 2 - 5 / 16)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx 2
      nlinarith [mul_pos hL0 hL0]
    rw [hnexp, h1]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (5 * L / 16)).le
    linarith
  have hexp1 : 1 ≤ Real.exp (5 * L / 16) := Real.one_le_exp (by linarith)
  have hL2n : L ^ 2 ≤ 256 * n := by
    have := mul_le_mul_of_nonneg_right hexp1 (sq_nonneg L)
    linarith
  set Q : ℝ := (n : ℝ) / L ^ 2 with hQ
  have hL2pos : 0 < L ^ 2 := by positivity
  have hQpos : 0 < Q := by positivity
  have hQ1 : 1 ≤ 256 * Q := by
    rw [hQ, mul_div_assoc', le_div_iff₀ hL2pos]; linarith
  have hQexp : Real.exp (5 * L / 16) ≤ 256 * Q := by
    rw [hQ, mul_div_assoc', le_div_iff₀ hL2pos]; exact hkey
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set s : ℝ := L ^ 2 / (256 * k) with hs
  have hs0 : 0 < s := by positivity
  have hns : (n : ℝ) / s = 256 * k * Q := by
    rw [hs, hQ]; field_simp
  set t : ℕ := max 1 ⌈s⌉₊ with ht
  have ht1 : 1 ≤ t := le_max_left _ _
  have hst : s ≤ t := (Nat.le_ceil s).trans (by exact_mod_cast le_max_right _ _)
  have hy : ((t - 1 : ℕ) : ℝ) ≤ s := by
    rw [Nat.cast_sub ht1]
    have := Nat.ceil_lt_add_one hs0.le
    rcases max_cases 1 ⌈s⌉₊ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [ht, h]; simp; exact hs0.le
    · rw [ht, h]; push_cast; linarith
  set m : ℕ := ⌈(n : ℝ) / s⌉₊ with hm
  refine ⟨t, m, by omega, ?_, ?_⟩
  · have hkt : k + t - 1 = k + (t - 1) := by omega
    rw [hkt]
    have hc := choose_add_le_exp k (t - 1)
    have hky : (k : ℝ) * ((t - 1 : ℕ) : ℝ) ≤ L ^ 2 / 256 := by
      have := mul_le_mul_of_nonneg_left hy hk0.le
      have e : (k : ℝ) * s = L ^ 2 / 256 := by rw [hs]; field_simp
      linarith
    have hsq : √((k : ℝ) * ((t - 1 : ℕ) : ℝ)) ≤ L / 16 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have : (L / 16) ^ 2 = L ^ 2 / 256 := by ring
      linarith
    have h5 : (((k + (t - 1)).choose k : ℕ) : ℝ) ≤ (m : ℝ) := by
      calc (((k + (t - 1)).choose k : ℕ) : ℝ) ≤ Real.exp (5 * √((k : ℝ) * ((t - 1 : ℕ) : ℝ))) := hc
        _ ≤ Real.exp (5 * L / 16) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 256 * Q := hQexp
        _ ≤ 256 * k * Q := by nlinarith
        _ = (n : ℝ) / s := hns.symm
        _ ≤ m := Nat.le_ceil _
    exact_mod_cast h5
  · have h1 : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / s := by
      calc ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) := Nat.cast_div_le
        _ ≤ (n : ℝ) / s := div_le_div_of_nonneg_left hnpos.le hs0 hst
    have h2 : (m : ℝ) < (n : ℝ) / s + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 := mul_le_mul_of_nonneg_right hkR hQpos.le
    push_cast
    rw [hns] at h1 h2
    linarith

end binomial_choice

open Filter
open scoped Asymptotics

/-- Greedy colouring bounds the maximum ratio if each graph admits parameters
`t,m` for which every induced subgraph on at least `m` vertices has independence number ≥ `t`. -/
theorem maxChromaticCliqueRatio_le_of_induced_indepNum {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hchoice : ∀ G : SimpleGraph (Fin n), 0 < G.cliqueNum → ∃ t m : ℕ, 0 < t ∧
      (∀ s : Finset (Fin n), m ≤ s.card → t ≤ (G.induce (s : Set (Fin n))).indepNum) ∧
      ((n / t + m : ℕ) : ℝ) ≤ B * G.cliqueNum) :
    _root_.Erdos627.maxChromaticCliqueRatio n ≤ B := by
  classical
  unfold _root_.Erdos627.maxChromaticCliqueRatio
  refine ciSup_le fun G => ?_
  by_cases hk : G.cliqueNum = 0
  · simpa [hk] using hB
  have hkpos : 0 < G.cliqueNum := Nat.pos_of_ne_zero hk
  obtain ⟨t, m, ht, hind, hbound⟩ := hchoice G hkpos
  have hcolor : G.Colorable (n / t + m) := by
    have hset : ∀ s : Finset (Fin n), m ≤ s.card →
        ∃ u ⊆ s, G.IsIndepSet (u : Set (Fin n)) ∧ t ≤ u.card := by
      intro s hs
      obtain ⟨u, hu, hcard⟩ := (G.induce (s : Set (Fin n))).exists_isNIndepSet_indepNum
      refine ⟨u.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
        exact v.property
      · intro x hx y hy hxy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
        exact hu hv hw (fun h => hxy (congrArg Subtype.val h))
      · rw [Finset.card_map, hcard]
        exact hind s hs
    simpa only [Fintype.card_fin] using colorable_of_large_indep G ht hset
  have hχ : G.chromaticNumber.toNat ≤ n / t + m := by
    exact ENat.toNat_le_of_le_natCast (chromaticNumber_le_iff_colorable.mpr hcolor)
  apply (div_le_iff₀ (by exact_mod_cast hkpos : (0 : ℝ) < G.cliqueNum)).2
  exact (Nat.cast_le.mpr hχ).trans hbound

/-- If the Ramsey and greedy colouring parameters give at most `B * k` colours
for every positive clique size `k`, the maximum chromatic-to-clique ratio is at most `B`. -/
theorem maxChromaticCliqueRatio_le_of_parameters {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hchoice : ∀ k : ℕ, 1 ≤ k → ∃ t m : ℕ, 0 < t ∧ Nat.choose (k + t - 1) k ≤ m ∧
      ((n / t + m : ℕ) : ℝ) ≤ B * k) :
    _root_.Erdos627.maxChromaticCliqueRatio n ≤ B := by
  refine maxChromaticCliqueRatio_le_of_induced_indepNum hB fun G hk => ?_
  obtain ⟨t, m, ht, hm, hbound⟩ := hchoice G.cliqueNum hk
  refine ⟨t, m, ht, ?_, hbound⟩
  intro s hs
  have hchoose : (G.cliqueNum + (t - 1)).choose G.cliqueNum ≤ Fintype.card s := by
    rw [← Nat.add_sub_assoc ht, Fintype.card_coe]
    exact hm.trans hs
  simpa only [Nat.sub_add_cancel ht] using
    indepNum_ge_of_cliqueNum_le (G.induce (s : Set (Fin n))) (G.cliqueNum_induce_le _) hchoose

/-- The maximum chromatic-to-clique ratio is `O(n / (log₂ n)^2)`. -/
theorem isBigO_upper :
    (fun n : ℕ ↦ _root_.Erdos627.maxChromaticCliqueRatio n) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 n ^ 2) := by
  classical
  obtain ⟨C, hC, hchoice⟩ := exists_t_m
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hchoice] with n hn
  have hscale : 0 ≤ (n : ℝ) / Real.logb 2 n ^ 2 := by positivity
  let ratio (G : SimpleGraph (Fin n)) : ℝ :=
    (G.chromaticNumber.toNat : ℝ) / (G.cliqueNum : ℝ)
  have hratio : 0 ≤ ⨆ G, ratio G :=
    (by positivity : 0 ≤ ratio ⊥).trans (le_ciSup (Finite.bddAbove_range ratio) ⊥)
  change ‖⨆ G, ratio G‖ ≤ _
  rw [Real.norm_of_nonneg hscale, Real.norm_of_nonneg hratio]
  refine maxChromaticCliqueRatio_le_of_parameters (mul_nonneg hC.le hscale) ?_
  simpa only [mul_right_comm C] using hn

end ErdosSwarm.Erdos627
