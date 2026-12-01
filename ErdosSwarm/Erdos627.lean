import Mathlib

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

end ErdosSwarm.Erdos627
