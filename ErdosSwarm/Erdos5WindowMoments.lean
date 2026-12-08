import ErdosSwarm.Erdos5PrimePairSieve

/-!
# Prime counts in sliding windows

A prime in `(x, x+H]` has the form `x+i+1` with `i < H`. Summing over
`x < X` is therefore symmetric in `X` and `H`. For the second factorial
moment, a pair `p < q` has separation `h = q-p`, and the offset `p-x`
can take at most `H-h` positive values. These bounds retain the endpoints
at the start of the natural numbers and at the cutoff.
-/

open Finset

namespace ErdosSwarm.Erdos5

/-- Number of primes in the integer interval `(x, x+H]`. -/
def primesInWindow (x H : ℕ) : ℕ :=
  ((Ioc x (x + H)).filter Nat.Prime).card

/-- The half-open endpoints give an exact difference of prime counts. -/
theorem primesInWindow_eq_sub (x H : ℕ) :
    primesInWindow x H = (x + H).primeCounting - x.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    ← card_sdiff_of_subset (Nat.primesLE_mono (Nat.le_add_right x H))]
  unfold primesInWindow
  congr 1
  ext p
  simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
  by_cases hp : p.Prime <;> simp [hp, and_comm]

/-- Interchanging the number of starts and the window length preserves the total. -/
theorem sum_primesInWindow_comm (X H : ℕ) :
    ∑ x ∈ range X, primesInWindow x H = ∑ i ∈ range H, primesInWindow i X := by
  have shift (a b : ℕ) :
      (∑ i ∈ range a, primesInWindow i b) + ∑ i ∈ range a, i.primeCounting =
        ∑ i ∈ range a, (b + i).primeCounting := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [primesInWindow_eq_sub,
      Nat.sub_add_cancel (Nat.monotone_primeCounting (Nat.le_add_right i b)), Nat.add_comm]
  have h₁ := sum_range_add Nat.primeCounting H X
  have h₂ := sum_range_add Nat.primeCounting X H
  rw [Nat.add_comm X H] at h₂
  have hX := shift X H
  have hH := shift H X
  omega

/-- Each prime in `(H,X]` contributes all `H` possible starts. -/
theorem mul_primeCounting_sub_le_sum_primesInWindow (X H : ℕ) :
    H * (X.primeCounting - H.primeCounting) ≤ ∑ x ∈ range X, primesInWindow x H := by
  rw [sum_primesInWindow_comm]
  calc
    _ = ∑ _i ∈ range H, (X.primeCounting - H.primeCounting) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      rw [primesInWindow_eq_sub]
      exact tsub_le_tsub (Nat.monotone_primeCounting (Nat.le_add_left X i))
        (Nat.monotone_primeCounting (mem_range.mp hi).le)

/-- Each of the `H` offsets contributes at most all primes up to `X+H`. -/
theorem sum_primesInWindow_le_mul_primeCounting (X H : ℕ) :
    ∑ x ∈ range X, primesInWindow x H ≤ H * (X + H).primeCounting := by
  rw [sum_primesInWindow_comm]
  calc
    _ ≤ ∑ _i ∈ range H, (X + H).primeCounting := by
      refine sum_le_sum fun i hi => ?_
      rw [primesInWindow_eq_sub]
      have hi' := mem_range.mp hi
      exact (Nat.sub_le _ _).trans (Nat.monotone_primeCounting (by omega))
    _ = _ := by simp

/-- Count unordered prime pairs by their positive separation. A pair at separation
`h` can occur at no more than `H-h` offsets in the window. -/
theorem sum_choose_two_primesInWindow_le (X H : ℕ) :
    ∑ x ∈ range X, (primesInWindow x H).choose 2 ≤
      ∑ h ∈ Ioc 0 H, (H - h) * primePairCount (X + H) h := by
  let W (x : ℕ) := (Ioc x (x + H)).filter Nat.Prime
  let pairs (x : ℕ) := ((W x) ×ˢ (W x)).filter fun pq => pq.1 < pq.2
  let records (h : ℕ) := (Ioc 0 (H - h)) ×ˢ
    ((range (X + H + 1)).filter fun p => p.Prime ∧ (p + h).Prime)
  calc
    _ = ((range X).sigma pairs).card := by
      rw [card_sigma]
      exact sum_congr rfl fun x _ => (card_product_filter_lt (s := W x)).symm
    _ ≤ ((Ioc 0 H).sigma records).card := by
      -- Record the separation, offset and smaller prime. These recover the entire triple.
      apply card_le_card_of_injOn (fun e => ⟨e.2.2 - e.2.1, (e.2.1 - e.1, e.2.1)⟩)
      · rintro ⟨x, p, q⟩ he
        simp only [mem_coe, mem_sigma, mem_range, pairs, W, mem_filter, mem_product,
          mem_Ioc] at he
        obtain ⟨hx, ⟨⟨⟨hxp, hpH⟩, hp⟩, ⟨⟨_, hqH⟩, hq⟩⟩, hpq⟩ := he
        simp only [mem_coe, mem_sigma, records, mem_product, mem_Ioc, mem_filter, mem_range]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, hp,
          by rwa [Nat.add_sub_of_le hpq.le]⟩
      · rintro ⟨x, p, q⟩ hx ⟨y, a, b⟩ hy he
        simp only [mem_coe, mem_sigma, pairs, W, mem_filter, mem_product, mem_Ioc] at hx hy
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at he ⊢
        omega
    _ = _ := by simp [card_sigma, records, Nat.card_Ioc, primePairCount]

/-- The number of windows containing at least two primes is at most the
same weighted sum over prime-pair shifts. -/
theorem card_two_le_primesInWindow_le (X H : ℕ) :
    ((range X).filter fun x => 2 ≤ primesInWindow x H).card ≤
      ∑ h ∈ Ioc 0 H, (H - h) * primePairCount (X + H) h := by
  refine le_trans ?_ (sum_choose_two_primesInWindow_le X H)
  rw [card_filter]
  refine sum_le_sum fun x _ => ?_
  split_ifs with hx
  · simpa only [Nat.choose_self] using Nat.choose_le_choose 2 hx
  · exact Nat.zero_le _

end ErdosSwarm.Erdos5
