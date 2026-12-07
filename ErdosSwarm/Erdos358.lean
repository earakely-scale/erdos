import FormalConjectures.ErdosProblems.«358»

/-!
# Erdős problem 358: interval representations by consecutive integers

For `A = id`, `Erdos358.f id n` counts the pairs `(u, v)` of positive integers with
`n = u + (u + 1) + ⋯ + v`. This file proves the textbook identity behind the pinned
`Erdos358.f_id`: that count equals the number of odd divisors of `n`.

* `n = 0`: every `(k + 2, 1)` is a representation with an empty sum, so the set is infinite and
  `Nat.card` is `0`, as is the number of divisors of `0`.
* `n > 0`: a representation has `u ≤ v` and `2n = (v - u + 1)(u + v)`. The two factors have
  opposite parity. `oddPart` sends `(u, v)` to the odd one, an odd divisor of `n`, and
  `ofOddDivisor n` is its inverse.
-/

namespace ErdosSwarm.Erdos358

open Finset

/-- Gauss: twice the sum of `u, u + 1, …, u + t` is `(t + 1)(2u + t)`. -/
theorem sum_Icc_mul_two (u t : ℕ) :
    (∑ i ∈ Icc u (u + t), i) * 2 = (t + 1) * (2 * u + t) := by
  induction t with
  | zero => simp; ring
  | succ t ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), add_mul, ih]
    ring

/-- The representation attached to an odd divisor `d = 2j + 1` of `n`, with `q = n / d`:
`d` consecutive integers centred at `q` when `d < 2q`, and otherwise `2q` consecutive integers
with sum of ends `d`. -/
def ofOddDivisor (n d : ℕ) : ℕ × ℕ :=
  if d < 2 * (n / d) then (n / d - d / 2, n / d + d / 2)
  else (d / 2 + 1 - n / d, d / 2 + n / d)

/-- The odd one of the two factors `v - u + 1` and `u + v`. -/
def oddPart (p : ℕ × ℕ) : ℕ :=
  if Even (p.2 - p.1) then p.2 + 1 - p.1 else p.1 + p.2

theorem ofOddDivisor_mem {n d : ℕ} (hd : d ∈ n.divisors.filter Odd) :
    ofOddDivisor n d ∈ _root_.Erdos358.intervalRepresentations id n := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨⟨q, rfl⟩, hn⟩, ⟨j, rfl⟩⟩ := hd
  have hq : (2 * j + 1) * q / (2 * j + 1) = q := Nat.mul_div_cancel_left q (by omega)
  have hj : (2 * j + 1) / 2 = j := by omega
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  simp only [_root_.Erdos358.intervalRepresentations, ofOddDivisor, hq, hj, id_eq,
    Set.mem_ofPred_eq]
  split_ifs with h
  · obtain ⟨u, rfl⟩ : ∃ u, q = j + u := ⟨q - j, by omega⟩
    have hu : j + u - j = u := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [hu, show j + u + j = u + 2 * j by omega]
    have := sum_Icc_mul_two u (2 * j)
    nlinarith
  · obtain ⟨u, rfl⟩ : ∃ u, j = q + u := ⟨j - q, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
    have hu : s + 1 + u + 1 - (s + 1) = u + 1 := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [hu, show s + 1 + u + (s + 1) = (u + 1) + (2 * s + 1) by omega]
    have := sum_Icc_mul_two (u + 1) (2 * s + 1)
    nlinarith

/-- A representation of `n > 0` has `u ≤ v`. -/
theorem le_of_mem {n : ℕ} (hn : 0 < n) {p : ℕ × ℕ}
    (hp : p ∈ _root_.Erdos358.intervalRepresentations id n) : p.1 ≤ p.2 := by
  obtain ⟨-, -, h⟩ := hp
  by_contra hc
  rw [Finset.Icc_eq_empty hc, Finset.sum_empty] at h
  omega

theorem oddPart_mem {n : ℕ} (hn : 0 < n) {p : ℕ × ℕ}
    (hp : p ∈ _root_.Erdos358.intervalRepresentations id n) :
    oddPart p ∈ n.divisors.filter Odd := by
  have hle := le_of_mem hn hp
  obtain ⟨u, v⟩ := p
  obtain ⟨hu, -, h⟩ := hp
  simp only at hle hu h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hsum := sum_Icc_mul_two u t
  simp only [id_eq] at h
  rw [← h] at hsum
  simp only [oddPart, Nat.add_sub_cancel_left, Finset.mem_filter, Nat.mem_divisors]
  rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [if_pos ⟨s, rfl⟩, show u + (s + s) + 1 - u = 2 * s + 1 by omega]
    refine ⟨⟨⟨u + s, by nlinarith⟩, by omega⟩, ⟨s, by omega⟩⟩
  · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨s, rfl⟩)]
    refine ⟨⟨⟨s + 1, by nlinarith⟩, by omega⟩, ⟨u + s, by omega⟩⟩

theorem oddPart_ofOddDivisor {n d : ℕ} (hd : d ∈ n.divisors.filter Odd) :
    oddPart (ofOddDivisor n d) = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨⟨q, rfl⟩, hn⟩, ⟨j, rfl⟩⟩ := hd
  have hq : (2 * j + 1) * q / (2 * j + 1) = q := Nat.mul_div_cancel_left q (by omega)
  have hj : (2 * j + 1) / 2 = j := by omega
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  simp only [ofOddDivisor, hq, hj]
  split_ifs with h
  · simp only [oddPart]
    rw [if_pos ⟨j, by omega⟩]
    omega
  · simp only [oddPart]
    rw [if_neg (Nat.not_even_iff_odd.mpr ⟨q - 1, by omega⟩)]
    omega

theorem ofOddDivisor_oddPart {n : ℕ} (hn : 0 < n) {p : ℕ × ℕ}
    (hp : p ∈ _root_.Erdos358.intervalRepresentations id n) :
    ofOddDivisor n (oddPart p) = p := by
  have hle := le_of_mem hn hp
  obtain ⟨u, v⟩ := p
  obtain ⟨hu, -, h⟩ := hp
  simp only at hle hu h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hsum := sum_Icc_mul_two u t
  simp only [id_eq] at h
  rw [← h] at hsum
  simp only [oddPart, Nat.add_sub_cancel_left]
  rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [if_pos ⟨s, rfl⟩]
    have hn' : n = (2 * s + 1) * (u + s) := by nlinarith
    have hd : u + (s + s) + 1 - u = 2 * s + 1 := by omega
    rw [hd, hn', ofOddDivisor, Nat.mul_div_cancel_left _ (by omega)]
    rw [if_pos (by omega)]
    ext <;> simp <;> omega
  · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨s, rfl⟩)]
    have hn' : n = (u + (u + (2 * s + 1))) * (s + 1) := by nlinarith
    rw [ofOddDivisor, hn', Nat.mul_div_cancel_left _ (by omega)]
    rw [if_neg (by omega)]
    ext <;> simp <;> omega

/-- `f id n` is the number of odd divisors of `n`. -/
theorem f_id_eq_card_odd_divisors :
    _root_.Erdos358.f id = fun n ↦ #{d ∈ n.divisors | Odd d} := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hinf : (_root_.Erdos358.intervalRepresentations id 0).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k + 2, 1)) ?_ ?_
      · intro a b hab
        simpa using hab
      · intro k
        refine ⟨by omega, by omega, ?_⟩
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have := hinf.to_subtype
    simp [_root_.Erdos358.f, Nat.card_eq_zero_of_infinite]
  · have hset : _root_.Erdos358.intervalRepresentations id n =
        ↑((n.divisors.filter Odd).image (ofOddDivisor n)) := by
      ext p
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · intro hp
        exact ⟨oddPart p, oddPart_mem hn hp, ofOddDivisor_oddPart hn hp⟩
      · rintro ⟨d, hd, rfl⟩
        exact ofOddDivisor_mem hd
    rw [_root_.Erdos358.f, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_image_of_injOn]
    intro a ha b hb hab
    have := congrArg oddPart hab
    rwa [oddPart_ofOddDivisor ha, oddPart_ofOddDivisor hb] at this

end ErdosSwarm.Erdos358
