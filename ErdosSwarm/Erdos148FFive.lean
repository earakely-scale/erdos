import FormalConjectures.ErdosProblems.«148»

/-!
# Erdős #148: `F 5 = 72`

FC `Erdos148.F_first_values` (category `test`) lists `F 1, …, F 8`; FC proves `F 1`, `F 2` and
`F 3`, and `ErdosSwarm.Erdos148.F_four` proves `F 4 = 6`. This module proves `F 5 = 72` for FC's
`F` by a verified search.

`sols k p q m` lists the increasing lists of `k` integers above `m` whose reciprocals sum to
`p / q`. The first entry `x` satisfies `1 / x ≤ p / q ≤ k / x`, so `⌈q / p⌉ ≤ x ≤ ⌊k q / p⌋`,
and the rest sum to `(p x - q) / (q x)`. `mem_sols` shows by induction on `k`, removing the
least element, that every set counted by `F k` is `l.toFinset` for some `l ∈ sols k 1 1 0`. The
kernel then checks that the `72` lists of `sols 5 1 1 0` are strictly increasing solutions, in
strictly increasing order of a numeric key, so they give `72` distinct sets.
-/

namespace ErdosSwarm.Erdos148

/-- The increasing lists of `k` integers above `m` whose reciprocals sum to `p / q`. -/
def sols : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, p, _, _ => if p = 0 then [[]] else []
  | k + 1, p, q, m =>
    if p = 0 then [] else
      let lo := max (m + 1) ((q + p - 1) / p)
      (List.range' lo ((k + 1) * q / p + 1 - lo)).flatMap fun x =>
        (sols k (p * x - q) (q * x) x).map (x :: ·)

/-- Every set of `k` integers above `m` with reciprocal sum `p / q` comes from `sols k p q m`. -/
theorem mem_sols (k : ℕ) : ∀ (p q m : ℕ) (S : Finset ℕ), 0 < q → S.card = k →
    (∀ n ∈ S, m < n) → ∑ n ∈ S, (1 : ℚ) / n = p / q → ∃ l ∈ sols k p q m, l.toFinset = S := by
  induction k with
  | zero =>
    intro p q m S hq hS _ hsum
    rw [Finset.card_eq_zero] at hS
    subst hS
    have hp : p = 0 := by
      have : (p : ℚ) / q = 0 := by rw [← hsum]; simp
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · exact_mod_cast h
      · exact absurd h (by positivity)
    exact ⟨[], by simp [sols, hp], by simp⟩
  | succ k ih =>
    intro p q m S hq hS hm hsum
    have hne : S.Nonempty := by rw [← Finset.card_pos, hS]; omega
    set x := S.min' hne with hx
    have hxS : x ∈ S := S.min'_mem hne
    have hxle : ∀ n ∈ S, x ≤ n := fun n hn => S.min'_le n hn
    have hx0 : 0 < x := by have := hm x hxS; omega
    set S' := S.erase x with hS'
    have hS'card : S'.card = k := by rw [Finset.card_erase_of_mem hxS, hS]; rfl
    have hS'gt : ∀ n ∈ S', x < n := by
      intro n hn
      rw [Finset.mem_erase] at hn
      exact lt_of_le_of_ne (hxle n hn.2) (Ne.symm hn.1)
    have hsplit : ∑ n ∈ S, (1 : ℚ) / n = 1 / x + ∑ n ∈ S', (1 : ℚ) / n :=
      (Finset.add_sum_erase S _ hxS).symm
    have hS'nn : 0 ≤ ∑ n ∈ S', (1 : ℚ) / n := Finset.sum_nonneg fun _ _ => by positivity
    have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
    have hxQ : (0 : ℚ) < x := by exact_mod_cast hx0
    -- `1 / x ≤ p / q`, so `q ≤ p x`
    have hlow : q ≤ p * x := by
      have h1 : (1 : ℚ) / x ≤ p / q := by rw [← hsum, hsplit]; linarith
      rw [div_le_div_iff₀ hxQ hqQ] at h1
      exact_mod_cast (by linarith : (q : ℚ) ≤ p * x)
    have hp : p ≠ 0 := by
      rintro rfl
      simp at hlow
      omega
    -- `p / q ≤ (k + 1) / x`, so `p x ≤ (k + 1) q`
    have hhigh : p * x ≤ (k + 1) * q := by
      have h1 : ∑ n ∈ S, (1 : ℚ) / n ≤ ∑ _n ∈ S, (1 : ℚ) / x := by
        apply Finset.sum_le_sum
        intro n hn
        have : (x : ℚ) ≤ n := by exact_mod_cast hxle n hn
        exact one_div_le_one_div_of_le hxQ this
      rw [hsum, Finset.sum_const, hS, nsmul_eq_mul] at h1
      have h2 : (p : ℚ) * x ≤ (k + 1) * q := by
        rw [div_le_iff₀ hqQ] at h1
        push_cast at h1
        calc (p : ℚ) * x ≤ ((k + 1) * (1 / x) * q) * x := by gcongr
          _ = (k + 1) * q := by field_simp
      exact_mod_cast h2
    -- the remainder
    have hrest : ∑ n ∈ S', (1 : ℚ) / n = ((p * x - q : ℕ) : ℚ) / ((q * x : ℕ) : ℚ) := by
      have h1 : ∑ n ∈ S', (1 : ℚ) / n = p / q - 1 / x := by rw [← hsum, hsplit]; ring
      rw [h1, Nat.cast_sub hlow]
      push_cast
      field_simp
    obtain ⟨l, hl, hlS⟩ := ih (p * x - q) (q * x) x S' (Nat.mul_pos hq hx0) hS'card hS'gt hrest
    refine ⟨x :: l, ?_, ?_⟩
    · rw [sols, if_neg hp]
      simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1]
      refine ⟨x, ⟨?_, ?_⟩, l, hl, rfl⟩
      · have h1 : m + 1 ≤ x := hm x hxS
        have h2 : (q + p - 1) / p < x + 1 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hp), Nat.add_mul, one_mul, mul_comm x p]
          omega
        omega
      · have h3 : x ≤ (k + 1) * q / p := by
          rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hp)]
          rw [mul_comm] at hhigh
          linarith
        omega
    · rw [List.toFinset_cons, hlS, hS', Finset.insert_erase hxS]

/-- A numeric key for a list; on the lists of `sols k 1 1 0` (entries below `2 ^ 22`) it follows
their order, so an increasing chain of keys shows the lists are distinct. -/
def key (l : List ℕ) : ℕ := l.foldl (fun a x => a * 2 ^ 22 + x) 0

/-- If the kernel checks that the lists of `sols k 1 1 0` are increasing solutions of length `k`,
then FC's set of `k`-element representations of `1` is the set of their `toFinset`s. -/
theorem set_eq_sols (k : ℕ)
    (h : ∀ l ∈ sols k 1 1 0, l.Pairwise (· < ·) ∧ l.length = k ∧ 0 ∉ l ∧
      (l.map fun n : ℕ => (1 : ℚ) / n).sum = 1) :
    {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} =
      ↑((sols k 1 1 0).map List.toFinset).toFinset := by
  ext S
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hS, h0, hsum⟩
    have hpos : ∀ n ∈ S, 0 < n := fun n hn => Nat.pos_of_ne_zero fun h => h0 (h ▸ hn)
    exact mem_sols k 1 1 0 S one_pos hS hpos (by rw [hsum]; norm_num)
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hlt, hlen, h0, hsum⟩ := h l hl
    have hnd : l.Nodup := hlt.nodup
    refine ⟨?_, ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup hnd, hlen]
    · rwa [List.mem_toFinset]
    · rw [List.sum_toFinset _ hnd, hsum]

/-- If the kernel checks the lists of `sols k 1 1 0` and that their keys increase, then `F k` is
their number. -/
theorem F_eq_length (k : ℕ)
    (h : ∀ l ∈ sols k 1 1 0, l.Pairwise (· < ·) ∧ l.length = k ∧ 0 ∉ l ∧
      (l.map fun n : ℕ => (1 : ℚ) / n).sum = 1)
    (hc : ((sols k 1 1 0).map key).IsChain (· < ·)) :
    Erdos148.F k = (sols k 1 1 0).length := by
  have hnd : (sols k 1 1 0).Nodup := by
    apply List.Nodup.of_map key
    exact (List.isChain_iff_pairwise.mp hc).nodup
  have hinj : ∀ a ∈ sols k 1 1 0, ∀ b ∈ sols k 1 1 0, a.toFinset = b.toFinset → a = b := by
    intro a ha b hb hab
    refine List.Pairwise.eq_of_mem_iff (h a ha).1 (h b hb).1 fun n => ?_
    rw [← List.mem_toFinset, hab, List.mem_toFinset]
  rw [Erdos148.F, set_eq_sols k h, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (hnd.map_on hinj), List.length_map]

/-- `F 5 = 72`: the number of `5`-element sets of positive integers whose reciprocals sum to `1`. -/
theorem F_five : Erdos148.F 5 = 72 := by
  rw [F_eq_length 5 (by decide +kernel) (by decide +kernel)]
  decide +kernel

end ErdosSwarm.Erdos148
