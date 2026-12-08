import FormalConjectures.ErdosProblems.«494»

/-!
# Erdős #494: for `k = 2` and `|A| = 2^l`, pair sums do not determine `A` (Selfridge–Straus)

FC `Erdos494.erdos_494.variants.k_eq_2_card_pow_two` (category `research solved`): if `card` is a
power of two, `Erdos494Unique 2 card` fails.

We use the Thue–Morse pair in `ℕ`: `a₀ = {0}`, `b₀ = {1}`, and
`a_{l+1} = a_l ∪ (b_l + 2^{l+1})`, `b_{l+1} = b_l ∪ (a_l + 2^{l+1})` (`tm`). Everything stays
below `2^{l+1}`, so the unions are disjoint and both sets have `2^l` elements. Also `0 ∈ a_l` and
`0 ∉ b_l`, so the sets differ.

Equal pair sums. Let `O(m)` be the multiset of ordered sums `x + y` over `m ×ˢ m` and `D(m)` the
doubles `x + x`. Then `O(m) = S₂(m) + S₂(m) + D(m)` (`osums_eq`), so `S₂(a) = S₂(b)` gives
`O(a) + D(b) = O(b) + D(a)`. For `a' = a + (b + c)` and `b' = b + (a + c)`, both
`O(a') + D(b')` and `O(b') + D(a')` are the old common value, plus the cross terms `(a ×ˢ b) + c`
twice, plus the old relation shifted by `2c` (`pairSums_step`). Cancelling `M + M = N + N` in
`Multiset ℕ` recovers `S₂(a') = S₂(b')`. Casting to `ℂ` maps the pair-sum multiset along
(`sumMultiset_cast`).
-/

namespace ErdosSwarm.Erdos494.PowTwo

open Multiset

/-- The multiset of sums of two-element submultisets. -/
def pairSums (m : Multiset ℕ) : Multiset ℕ := (m.powersetCard 2).map Multiset.sum

/-- The multiset of ordered sums `x + y`, `x, y ∈ m` (including `x = y` positions). -/
def osums (m : Multiset ℕ) : Multiset ℕ := (m ×ˢ m).map fun p => p.1 + p.2

/-- The multiset of doubles `x + x`. -/
def dbl (m : Multiset ℕ) : Multiset ℕ := m.map fun x => x + x

theorem pairSums_cons (a : ℕ) (s : Multiset ℕ) :
    pairSums (a ::ₘ s) = pairSums s + s.map (a + ·) := by
  rw [pairSums, show (2 : ℕ) = 1 + 1 from rfl, powersetCard_cons, map_add, powersetCard_one,
    map_map, map_map]
  rfl

theorem osums_cons (a : ℕ) (s : Multiset ℕ) :
    osums (a ::ₘ s) = (a + a) ::ₘ (s.map (a + ·) + (s.map (· + a) + osums s)) := by
  simp only [osums, cons_product, product_cons, map_add, map_cons, map_map, Function.comp_def]
  rw [cons_add]
  congr 1
  exact add_left_comm _ _ _

/-- Ordered sums are two copies of the pair sums plus the doubles. -/
theorem osums_eq (m : Multiset ℕ) : osums m = pairSums m + pairSums m + dbl m := by
  induction m using Multiset.induction_on with
  | empty =>
    have : powersetCard 2 (0 : Multiset ℕ) = 0 := powersetCard_eq_empty _ (by simp)
    simp [osums, pairSums, dbl, this]
  | cons a s ih =>
    have hc : s.map (· + a) = s.map (a + ·) := map_congr rfl fun x _ => add_comm x a
    rw [osums_cons, pairSums_cons, ih, hc]
    simp only [dbl, map_cons]
    rw [← singleton_add, ← singleton_add]
    abel

theorem eq_of_add_self_eq {m n : Multiset ℕ} (h : m + m = n + n) : m = n := by
  ext x
  have := congrArg (count x) h
  simp only [count_add] at this
  omega

theorem osums_comm (s t : Multiset ℕ) :
    ((s ×ˢ t).map fun p => p.1 + p.2) = (t ×ˢ s).map fun p => p.1 + p.2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [cons_product, product_cons, map_add, map_add, ih, map_map, map_map]
    congr 1
    exact map_congr rfl fun y _ => add_comm x y

theorem prod_shift_right (s t : Multiset ℕ) (c : ℕ) :
    ((s ×ˢ t.map (· + c)).map fun p => p.1 + p.2) =
      ((s ×ˢ t).map fun p => p.1 + p.2).map (· + c) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [cons_product, cons_product, map_add, map_add, map_add, ih]
    simp [map_map, add_assoc]

theorem osums_shift (t : Multiset ℕ) (c : ℕ) :
    osums (t.map (· + c)) = (osums t).map (· + (c + c)) := by
  rw [osums, prod_shift_right, osums_comm, prod_shift_right, osums_comm, map_map, osums]
  exact map_congr rfl fun _ _ => by simp only [Function.comp_apply]; ring

theorem dbl_add (s t : Multiset ℕ) : dbl (s + t) = dbl s + dbl t := map_add _ _ _

theorem dbl_shift (t : Multiset ℕ) (c : ℕ) :
    dbl (t.map (· + c)) = (dbl t).map (· + (c + c)) := by
  simp only [dbl, map_map]
  exact map_congr rfl fun _ _ => by simp only [Function.comp_apply]; ring

theorem osums_add_shift (a b : Multiset ℕ) (c : ℕ) :
    osums (a + b.map (· + c)) =
      osums a + ((a ×ˢ b).map fun p => p.1 + p.2).map (· + c) +
        ((a ×ˢ b).map fun p => p.1 + p.2).map (· + c) + (osums b).map (· + (c + c)) := by
  rw [osums, add_product, product_add, product_add, map_add, map_add, map_add, ← osums,
    ← osums, osums_shift, prod_shift_right, osums_comm (b.map _), prod_shift_right]
  abel

/-- The doubling step: if `a, b` have equal pair sums, so do `a ∪ (b + c)` and `b ∪ (a + c)`. -/
theorem pairSums_step {a b : Multiset ℕ} (h : pairSums a = pairSums b) (c : ℕ) :
    pairSums (a + b.map (· + c)) = pairSums (b + a.map (· + c)) := by
  have E : osums a + dbl b = osums b + dbl a := by
    rw [osums_eq, osums_eq, h]; abel
  have E2 : (osums a).map (· + (c + c)) + (dbl b).map (· + (c + c)) =
      (osums b).map (· + (c + c)) + (dbl a).map (· + (c + c)) := by
    rw [← map_add, ← map_add, E]
  have key : osums (a + b.map (· + c)) + dbl (b + a.map (· + c)) =
      osums (b + a.map (· + c)) + dbl (a + b.map (· + c)) := by
    rw [osums_add_shift, osums_add_shift, osums_comm b a]
    rw [dbl_add, dbl_add, dbl_shift, dbl_shift]
    calc _ = (osums a + dbl b) + (((a ×ˢ b).map fun p => p.1 + p.2).map (· + c) +
            ((a ×ˢ b).map fun p => p.1 + p.2).map (· + c)) +
            ((osums b).map (· + (c + c)) + (dbl a).map (· + (c + c))) := by abel
      _ = (osums b + dbl a) + (((a ×ˢ b).map fun p => p.1 + p.2).map (· + c) +
            ((a ×ˢ b).map fun p => p.1 + p.2).map (· + c)) +
            ((osums a).map (· + (c + c)) + (dbl b).map (· + (c + c))) := by rw [E, E2]
      _ = _ := by abel
  rw [osums_eq, osums_eq] at key
  apply eq_of_add_self_eq
  have key' : pairSums (a + b.map (· + c)) + pairSums (a + b.map (· + c)) +
      (dbl (a + b.map (· + c)) + dbl (b + a.map (· + c))) =
      pairSums (b + a.map (· + c)) + pairSums (b + a.map (· + c)) +
      (dbl (a + b.map (· + c)) + dbl (b + a.map (· + c))) := by
    calc _ = _ := by abel
      _ = _ := key
      _ = _ := by abel
  exact add_right_cancel key'

/-- The Thue–Morse pair: `a 0 = {0}`, `b 0 = {1}`, and
`a (l+1) = a l ∪ (b l + 2^(l+1))`, `b (l+1) = b l ∪ (a l + 2^(l+1))`. -/
def tm : ℕ → Multiset ℕ × Multiset ℕ
  | 0 => ({0}, {1})
  | l + 1 => ((tm l).1 + (tm l).2.map (· + 2 ^ (l + 1)), (tm l).2 + (tm l).1.map (· + 2 ^ (l + 1)))

theorem pairSums_tm (l : ℕ) : pairSums (tm l).1 = pairSums (tm l).2 := by
  induction l with
  | zero => simp [tm, pairSums]
  | succ l ih => exact pairSums_step ih _

theorem card_tm (l : ℕ) : card (tm l).1 = 2 ^ l ∧ card (tm l).2 = 2 ^ l := by
  induction l with
  | zero => simp [tm]
  | succ l ih => simp [tm, ih.1, ih.2, pow_succ, mul_two]

theorem lt_tm (l : ℕ) : (∀ x ∈ (tm l).1, x < 2 ^ (l + 1)) ∧ ∀ x ∈ (tm l).2, x < 2 ^ (l + 1) := by
  induction l with
  | zero => simp [tm]
  | succ l ih =>
    have hp : 2 ^ (l + 1 + 1) = 2 ^ (l + 1) + 2 ^ (l + 1) := by rw [pow_succ]; ring
    constructor
    · intro x hx
      simp only [tm, mem_add, mem_map] at hx
      rcases hx with hx | ⟨y, hy, rfl⟩
      · have := ih.1 x hx; omega
      · have := ih.2 y hy; omega
    · intro x hx
      simp only [tm, mem_add, mem_map] at hx
      rcases hx with hx | ⟨y, hy, rfl⟩
      · have := ih.2 x hx; omega
      · have := ih.1 y hy; omega

theorem nodup_tm (l : ℕ) : (tm l).1.Nodup ∧ (tm l).2.Nodup := by
  induction l with
  | zero => simp [tm]
  | succ l ih =>
    have hinj : Function.Injective (· + 2 ^ (l + 1)) := add_left_injective _
    constructor
    · refine nodup_add.2 ⟨ih.1, ih.2.map hinj, ?_⟩
      rw [Multiset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx'
      have := (lt_tm l).1 _ hx; omega
    · refine nodup_add.2 ⟨ih.2, ih.1.map hinj, ?_⟩
      rw [Multiset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx'
      have := (lt_tm l).2 _ hx; omega

theorem zero_mem_tm (l : ℕ) : 0 ∈ (tm l).1 ∧ 0 ∉ (tm l).2 := by
  induction l with
  | zero => simp [tm]
  | succ l ih =>
    simp only [tm, mem_add, mem_map]
    refine ⟨Or.inl ih.1, ?_⟩
    rintro (h | ⟨y, -, hy⟩)
    · exact ih.2 h
    · have : 0 < 2 ^ (l + 1) := by positivity
      omega

/-- The complex Thue–Morse sets. -/
noncomputable def setA (l : ℕ) : Finset ℂ := ⟨(tm l).1.map Nat.cast, (nodup_tm l).1.map Nat.cast_injective⟩

noncomputable def setB (l : ℕ) : Finset ℂ := ⟨(tm l).2.map Nat.cast, (nodup_tm l).2.map Nat.cast_injective⟩

theorem sumMultiset_two_eq (A : Finset ℂ) :
    Erdos494.sumMultiset A 2 = (A.val.powersetCard 2).map Multiset.sum := by
  rw [Erdos494.sumMultiset, ← Finset.map_val_val_powersetCard, map_map]
  exact map_congr rfl fun s _ => by
    simp only [Function.comp_apply, Finset.sum_eq_multiset_sum, Multiset.map_id]

theorem sumMultiset_cast (m : Multiset ℕ) (h : (m.map (Nat.cast : ℕ → ℂ)).Nodup) :
    Erdos494.sumMultiset ⟨m.map Nat.cast, h⟩ 2 = (pairSums m).map Nat.cast := by
  rw [sumMultiset_two_eq, pairSums, powersetCard_map, map_map, map_map]
  exact map_congr rfl fun s _ => by simp [Function.comp_apply, Nat.cast_multiset_sum]

theorem card_pow_two_not_unique (l : ℕ) : ¬Erdos494.Erdos494Unique 2 (2 ^ l) := by
  intro h
  have hAB := h (setA l) (setB l) (by simp [setA, (card_tm l).1]) (by simp [setB, (card_tm l).2])
    (by rw [setA, setB, sumMultiset_cast, sumMultiset_cast, pairSums_tm])
  have h0 : (0 : ℂ) ∈ setA l := by
    simp only [setA, Finset.mem_mk, mem_map]
    exact ⟨0, (zero_mem_tm l).1, Nat.cast_zero⟩
  rw [hAB] at h0
  simp only [setB, Finset.mem_mk, mem_map, Nat.cast_eq_zero] at h0
  obtain ⟨x, hx, rfl⟩ := h0
  exact (zero_mem_tm l).2 hx

theorem k_eq_2_card_pow_two :
    ∀ card : ℕ, (∃ l : ℕ, card = 2 ^ l) → ¬Erdos494.Erdos494Unique 2 card := by
  rintro _ ⟨l, rfl⟩
  exact card_pow_two_not_unique l

end ErdosSwarm.Erdos494.PowTwo
