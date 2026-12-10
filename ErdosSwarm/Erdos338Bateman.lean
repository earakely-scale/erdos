import Mathlib
import FormalConjectures.ErdosProblems.«338»
import ErdosSwarm.Erdos338Squares

/-!
# Erdős #338: Bateman's basis `{1} ∪ hℕ⁺` has order `h` and no restricted order

This proves the Formal Conjectures statement `erdos_338.variants.bateman` (FC 338.lean:165): for
`h ≥ 3` the set `A = {1} ∪ {x > 0 : h ∣ x}` has `basisOrder A = h`, and no `t` gives
`HasRestrictedOrder A t`.

* `sum_eq_ones_add_mul`: a multiset `S` of elements of `A` has `S.sum = c + h * t`, where `c ≤ S.card`
  counts the ones, and `t = 0` when every element is `1`.
* `hasOrder_bateman`: for `m = q * h + r` with `q ≥ 1` and `r < h`, the multiset of `r` ones and
  `q * h` has at most `h` elements.
* `not_hasOrder_bateman_pred`: `m = h * (N + 1) + (h - 1)` needs `h - 1` ones (mod `h`), so with at
  most `h - 1` summands it would be `h - 1` itself.
* `not_hasRestrictedOrder_bateman`: distinct summands use `1` at most once, so their sum is `0` or
  `1` mod `h`, never `2`.
-/

namespace ErdosSwarm.Erdos338

open Filter

/-- Bateman's set `{1} ∪ {x > 0 : h ∣ x}`. -/
abbrev batemanSet (h : ℕ) : Set ℕ := insert 1 {x : ℕ | 0 < x ∧ h ∣ x}

/-- A multiset of elements of `batemanSet h` sums to `c + h * t` with `c ≤ S.card`, and `t = 0` if
`c = S.card` (all summands are `1`). -/
theorem sum_eq_ones_add_mul {h : ℕ} (S : Multiset ℕ) (hS : ∀ x ∈ S, x ∈ batemanSet h) :
    ∃ c t : ℕ, c ≤ S.card ∧ S.sum = c + h * t ∧ (c < S.card ∨ t = 0) := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, by simp, Or.inr rfl⟩
  | cons a S ih =>
    obtain ⟨c, t, hc, hs, hct⟩ := ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)
    have ha := hS a (Multiset.mem_cons_self a S)
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq] at ha
    rcases ha with rfl | ⟨-, u, rfl⟩
    · refine ⟨c + 1, t, by simp [hc], by simp [hs]; ring, ?_⟩
      rcases hct with hct | hct
      · exact Or.inl (by simp; omega)
      · exact Or.inr hct
    · refine ⟨c, t + u, by simp; omega, by simp [hs]; ring, Or.inl (by simp; omega)⟩

/-- Every `m ≥ h` is `r` ones plus one positive multiple of `h`, with `r < h`. -/
theorem hasOrder_bateman {h : ℕ} (hh : 0 < h) : Erdos338.HasOrder (batemanSet h) h := by
  refine eventually_atTop.2 ⟨h, fun m hm => ?_⟩
  have hq : 0 < m / h := Nat.div_pos hm hh
  refine ⟨Multiset.replicate (m % h) 1 + {m / h * h}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hx
    rcases hx with ⟨-, rfl⟩ | rfl
    · exact Set.mem_insert 1 _
    · exact Set.mem_insert_of_mem 1 ⟨Nat.mul_pos hq hh, dvd_mul_left h _⟩
  · simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]
    have := Nat.mod_lt m hh
    omega
  · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
      Multiset.sum_singleton]
    exact Nat.mod_add_div' m h

/-- `h * (N + 1) + (h - 1)` is not a sum of at most `h - 1` elements of `batemanSet h`. -/
theorem not_hasOrder_bateman_pred {h : ℕ} (hh : 3 ≤ h) :
    ¬ Erdos338.HasOrder (batemanSet h) (h - 1) := by
  intro hA
  obtain ⟨N, hN⟩ := eventually_atTop.1 hA
  obtain ⟨S, hS, hcard, hsum⟩ := hN (h * (N + 1) + (h - 1)) (by nlinarith)
  obtain ⟨c, t, hc, hs, hct⟩ := sum_eq_ones_add_mul S hS
  have hmod : c = h - 1 := by
    have h1 : (c + h * t) % h = c := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have h2 : (h * (N + 1) + (h - 1)) % h = h - 1 := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [← hs, hsum] at h1
    omega
  have ht : t = 0 := by
    rcases hct with hct | hct
    · omega
    · exact hct
  subst ht
  have : h * (N + 1) = 0 := by omega
  have : 0 < h * (N + 1) := Nat.mul_pos (by omega) (Nat.succ_pos N)
  omega

/-- A sum of distinct elements of `batemanSet h` is `0` or `1` mod `h`. -/
theorem finset_sum_mod {h : ℕ} (S : Finset ℕ) (hS : ∀ x ∈ S, x ∈ batemanSet h) :
    h ∣ ∑ x ∈ S, x ∨ h ∣ ∑ x ∈ S, x - 1 ∧ 1 ≤ ∑ x ∈ S, x := by
  have hdvd : h ∣ ∑ x ∈ S.erase 1, x := by
    refine Finset.dvd_sum fun x hx => ?_
    obtain ⟨hx1, hxS⟩ := Finset.mem_erase.1 hx
    have := hS x hxS
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq] at this
    rcases this with rfl | ⟨-, hd⟩
    · exact absurd rfl hx1
    · exact hd
  by_cases h1 : 1 ∈ S
  · right
    rw [← Finset.add_sum_erase S _ h1]
    exact ⟨by simpa using hdvd, by omega⟩
  · left
    rwa [Finset.erase_eq_of_notMem h1] at hdvd

/-- Bateman's set has no restricted order: `h * (N + 1) + 2` is never a sum of distinct elements. -/
theorem not_hasRestrictedOrder_bateman {h : ℕ} (hh : 3 ≤ h) :
    ¬ ∃ t, Erdos338.HasRestrictedOrder (batemanSet h) t := by
  rintro ⟨t, hA⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hA
  obtain ⟨S, hS, -, hsum⟩ := hN (h * (N + 1) + 2) (by nlinarith)
  have h2 : (h * (N + 1) + 2) % h = 2 := by
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rcases finset_sum_mod S hS with hd | ⟨hd, hpos⟩
  · rw [hsum, Nat.dvd_iff_mod_eq_zero, h2] at hd
    exact absurd hd (by norm_num)
  · rw [hsum, Nat.dvd_iff_mod_eq_zero] at hd
    have h1 : (h * (N + 1) + 2 - 1) % h = 1 := by
      rw [show h * (N + 1) + 2 - 1 = 1 + h * (N + 1) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    omega

/-- FC `erdos_338.variants.bateman`: for `h ≥ 3`, `{1} ∪ {x > 0 : h ∣ x}` has basis order `h` and
no restricted order. -/
theorem bateman (h : ℕ) (hh : 3 ≤ h) :
    Erdos338.basisOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) = h ∧
      ¬ ∃ t, Erdos338.HasRestrictedOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) t := by
  refine ⟨le_antisymm (iInf₂_le h (hasOrder_bateman (by omega))) (le_iInf₂ fun k hk => ?_),
    not_hasRestrictedOrder_bateman hh⟩
  have : h ≤ k := by
    by_contra hlt
    exact not_hasOrder_bateman_pred hh (hasOrder_mono hk (by omega))
  exact_mod_cast this

end ErdosSwarm.Erdos338
