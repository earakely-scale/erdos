import FormalConjectures.ErdosProblems.«318»

/-!
# Erdős #318: the positive integers have property `P₁` (Erdős–Straus)

FC's `P₁ A` asks that for every nonconstant `±1`-valued `f` on `A \ {0}` some nonempty finite
`S ⊆ A \ {0}` has `∑_{n ∈ S} f n / n = 0`. Here `A = ℕ`.

Suppose `f` has no such zero sum.

* `apply_two_mul`: then `f (2 m) = f m` for every `m ≠ 0`. The scaled set
  `m · {1, 2, 3, 4, 6, 12}` has reciprocals `w / (12 m)` with `w ∈ {12, 6, 4, 3, 2, 1}`, and
  `coloring_check` (a kernel `decide` over all `2⁶` colourings) finds a signed zero sum of these
  weights whenever `1` and `2` get different colours.
* `sum_binSet`: for `u ≠ 0` and `u < 2 ^ a`, the set `{u · 2^(a - i) : i a binary digit of u}`
  has reciprocal sum `1 / 2 ^ a`, since `∑ 2^i = u`.
* `P₁_univ`: take `u` with `f u = -1` and `v` with `f v = 1`. By `apply_two_mul`, `f` is `-1` on the
  binary set of `u` and `1` on that of `v`; both have reciprocal sum `1 / 2 ^ (u + v)`, so their
  union is a zero sum.
-/

open Finset

namespace ErdosSwarm.Erdos318

/-- The multipliers `1, 2, 3, 4, 6, 12`. -/
def univMults : Fin 6 → ℕ := ![1, 2, 3, 4, 6, 12]

/-- The weights `12 / d` for the multipliers `d`. -/
def univWts : Fin 6 → ℤ := ![12, 6, 4, 3, 2, 1]

lemma univMults_mul_univWts (s : Fin 6) : (univMults s : ℝ) * univWts s = 12 := by
  fin_cases s <;> norm_num [univMults, univWts]

lemma univMults_injective : Function.Injective univMults := by decide

lemma univMults_pos (s : Fin 6) : 0 < univMults s := by
  fin_cases s <;> decide

/-- Every two-colouring of `{1, 2, 3, 4, 6, 12}` that separates `1` and `2` has a signed zero sum
of the weights `12 / d`, i.e. of the reciprocals `1 / d`. -/
lemma coloring_check : ∀ c : Fin 6 → Bool, c 0 ≠ c 1 →
    ∃ S : Finset (Fin 6), S.Nonempty ∧
      ∑ s ∈ S, (if c s then univWts s else -univWts s) = 0 := by
  decide +kernel

/-- `f` has no signed zero sum on the positive integers. -/
def ZeroSumFree (f : ℕ → ℝ) : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → (∀ n ∈ S, n ≠ 0) → ∑ n ∈ S, f n / n ≠ 0

/-- A `±1` colouring of the positive integers without signed zero sums satisfies
`f (2 m) = f m`. -/
lemma apply_two_mul {f : ℕ → ℝ} (hf : ∀ n, f n = 1 ∨ f n = -1) (h0 : ZeroSumFree f)
    {m : ℕ} (hm : m ≠ 0) : f (2 * m) = f m := by
  by_contra hne
  set c : Fin 6 → Bool := fun s => decide (f (m * univMults s) = 1) with hc
  have hc01 : c 0 ≠ c 1 := by
    have e0 : c 0 = decide (f (m * 1) = 1) := rfl
    have e1 : c 1 = decide (f (m * 2) = 1) := rfl
    rw [e0, e1, mul_one, mul_comm m 2]
    rcases hf m with h1 | h1 <;> rcases hf (2 * m) with h2 | h2 <;>
      first | exact absurd (h2.trans h1.symm) hne | norm_num [h1, h2]
  obtain ⟨S, hS, hsum⟩ := coloring_check c hc01
  have hinj : Function.Injective (fun s => m * univMults s) := fun a b hab =>
    univMults_injective (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) hab)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have key : ∀ s, f (m * univMults s) / ((m * univMults s : ℕ) : ℝ) =
      ((if c s then univWts s else -univWts s : ℤ) : ℝ) / (12 * m) := by
    intro s
    have hd : (univMults s : ℝ) ≠ 0 := by exact_mod_cast (univMults_pos s).ne'
    have hw := univMults_mul_univWts s
    have hw0 : (univWts s : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hw
      norm_num at hw
    rcases hf (m * univMults s) with h | h
    · have : c s = true := by simp [hc, h]
      rw [h, this, if_pos rfl, Nat.cast_mul, ← hw]
      field_simp
    · have : c s = false := by simp [hc, h]; norm_num
      rw [h, this, if_neg (by simp), Nat.cast_mul, ← hw]
      push_cast
      field_simp
  apply h0 (S.map ⟨_, hinj⟩) (hS.map) ?_ ?_
  · intro n hn
    obtain ⟨s, -, rfl⟩ := mem_map.1 hn
    exact mul_ne_zero hm (univMults_pos s).ne'
  · rw [sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [sum_congr rfl fun s _ => key s, ← sum_div, ← Int.cast_sum, hsum]
    simp

lemma apply_two_pow_mul {f : ℕ → ℝ} (hf : ∀ n, f n = 1 ∨ f n = -1) (h0 : ZeroSumFree f)
    {m : ℕ} (hm : m ≠ 0) (k : ℕ) : f (2 ^ k * m) = f m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc,
      apply_two_mul hf h0 (mul_ne_zero (pow_ne_zero _ two_ne_zero) hm), ih]

/-- The binary set of `u` at scale `2 ^ a`: `{u · 2^(a - i) : i a binary digit of u}`. -/
def binSet (u a : ℕ) : Finset ℕ := u.bitIndices.toFinset.image (fun i => u * 2 ^ (a - i))

lemma lt_of_mem_bitIndices {u a i : ℕ} (ha : u < 2 ^ a) (hi : i ∈ u.bitIndices) : i < a :=
  (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
    (lt_of_le_of_lt (Nat.two_pow_le_of_mem_bitIndices hi) ha)

lemma mem_binSet {u a n : ℕ} (hn : n ∈ binSet u a) : ∃ k, n = 2 ^ k * u := by
  obtain ⟨i, -, rfl⟩ := mem_image.1 hn
  exact ⟨a - i, mul_comm _ _⟩

/-- The reciprocal sum of the binary set of `u` at scale `2 ^ a` is `1 / 2 ^ a`. -/
lemma sum_binSet {u a : ℕ} (hu : u ≠ 0) (ha : u < 2 ^ a) :
    ∑ n ∈ binSet u a, (1 / n : ℝ) = 1 / 2 ^ a := by
  have hinj : Set.InjOn (fun i => u * 2 ^ (a - i)) u.bitIndices.toFinset := by
    intro i hi j hj hij
    have hi' := lt_of_mem_bitIndices ha (List.mem_toFinset.1 hi)
    have hj' := lt_of_mem_bitIndices ha (List.mem_toFinset.1 hj)
    have := Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hu) hij)
    omega
  have hN : ∑ i ∈ u.bitIndices.toFinset, 2 ^ i = u := by
    rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices]
  have hR : ∑ i ∈ u.bitIndices.toFinset, (2 : ℝ) ^ i = u := by exact_mod_cast hN
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  unfold binSet
  rw [sum_image hinj]
  have term : ∀ i ∈ u.bitIndices.toFinset,
      (1 / ((u * 2 ^ (a - i) : ℕ) : ℝ)) = (2 : ℝ) ^ i / (u * 2 ^ a) := by
    intro i hi
    have hia := lt_of_mem_bitIndices ha (List.mem_toFinset.1 hi)
    have hp : (2 : ℝ) ^ (a - i) * 2 ^ i = 2 ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hia.le]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hp]
    field_simp
  rw [sum_congr rfl term, ← sum_div, hR]
  field_simp

/-- **Erdős–Straus.** The positive integers have property `P₁`. -/
theorem P₁_univ : _root_.Erdos318.P₁ Set.univ := by
  intro f hne1 hne2 hrange
  have hf : ∀ n, f n = 1 ∨ f n = -1 := fun n => by
    simpa using hrange (Set.mem_range_self n)
  by_contra hcon
  have h0 : ZeroSumFree f := by
    intro S hS hS0 hsum
    exact hcon ⟨S, hS, fun n hn => ⟨Set.mem_univ n, by simpa using hS0 n hn⟩, hsum⟩
  have hex : ∀ e : ℝ, e = 1 ∨ e = -1 →
      (fun x : ↥(Set.univ \ {0} : Set ℕ) => f x) ≠ (fun _ => e) → ∃ u, u ≠ 0 ∧ f u = -e := by
    intro e he hne
    by_contra! H
    apply hne
    funext ⟨n, hn⟩
    have hn0 : n ≠ 0 := by simpa using hn
    rcases hf n with h | h <;> rcases he with rfl | rfl
    · exact h
    · exact absurd h (by simpa using H n hn0)
    · exact absurd h (H n hn0)
    · exact h
  obtain ⟨u, hu0, hu⟩ := hex 1 (Or.inl rfl) hne1
  obtain ⟨v, hv0, hv⟩ := hex (-1) (Or.inr rfl) hne2
  rw [neg_neg] at hv
  set a := u + v with ha
  have hua : u < 2 ^ a := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hva : v < 2 ^ a := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have fX : ∀ n ∈ binSet u a, f n = -1 := fun n hn => by
    obtain ⟨k, rfl⟩ := mem_binSet hn
    rw [apply_two_pow_mul hf h0 hu0, hu]
  have fY : ∀ n ∈ binSet v a, f n = 1 := fun n hn => by
    obtain ⟨k, rfl⟩ := mem_binSet hn
    rw [apply_two_pow_mul hf h0 hv0, hv]
  have hdisj : Disjoint (binSet u a) (binSet v a) := by
    rw [disjoint_left]
    intro n hX hY
    have := (fX n hX).symm.trans (fY n hY)
    norm_num at this
  have hX := sum_binSet hu0 hua
  have hXne : (binSet u a).Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty.1 hE, sum_empty] at hX
    exact (one_div_pos.2 (pow_pos (by norm_num : (0 : ℝ) < 2) a)).ne hX
  apply h0 (binSet u a ∪ binSet v a) (hXne.mono subset_union_left)
  · intro n hn
    rcases mem_union.1 hn with h | h
    · obtain ⟨k, rfl⟩ := mem_binSet h
      exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hu0
    · obtain ⟨k, rfl⟩ := mem_binSet h
      exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hv0
  · rw [sum_union hdisj,
      sum_congr rfl fun n hn => show f n / n = -(1 / n : ℝ) by rw [fX n hn]; ring,
      sum_congr rfl fun n hn => show f n / n = (1 / n : ℝ) by rw [fY n hn],
      sum_neg_distrib, hX, sum_binSet hv0 hva]
    ring

end ErdosSwarm.Erdos318
