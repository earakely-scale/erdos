import FormalConjectures.ErdosProblems.«494»

/-!
# Erdős #494: Selfridge–Straus for `k = 2`

FC `Erdos494.erdos_494.variants.k_eq_2_card_not_pow_two` (category `research solved`): if
`|A| = |B| = n` is not a power of two and the finite sets `A, B ⊆ ℂ` have the same multiset of
pair sums `{a + b : a ≠ b}`, then `A = B`.

Write `p_t(A) = ∑_{a ∈ A} a ^ t`. Counting ordered pairs gives
`2 ∑_{pairs} (a + b) ^ t = ∑_{i ≤ t} C(t, i) p_i p_{t-i} - 2 ^ t p_t`.
The left side is determined by the pair-sum multiset. If `A` and `B` already agree in `p_i`
for `i < t`, the only terms that can differ are the two `i ∈ {0, t}` terms (each `n p_t`) and
`2 ^ t p_t`, so `(2n - 2 ^ t)(p_t(A) - p_t(B)) = 0`. Since `2n` is not a power of two, all
power sums agree (`eq_of_sumMultiset_two_eq`, by strong induction on `t`). Equal power sums
force `A = B`: for `z ∈ A \ B`, the polynomial `P = ∏_{w ∈ (A ∪ B) \ {z}} (X - w)` has
`∑_A P = P(z) ≠ 0` but `∑_B P = 0` (`subset_of_psum_eq`).
-/

namespace ErdosSwarm.Erdos494

open Finset Polynomial

/-- The power sum `∑_{a ∈ A} a ^ t`. -/
noncomputable def psum (A : Finset ℂ) (t : ℕ) : ℂ := ∑ a ∈ A, a ^ t

/-- Twice the `t`-th power sum of the pair sums equals `∑_{a,b} (a+b)^t − ∑_a (2a)^t`. -/
theorem two_mul_sum_pairs_pow (A : Finset ℂ) (t : ℕ) :
    2 * ∑ s ∈ A.powersetCard 2, (s.sum id) ^ t =
      ∑ a ∈ A, ∑ b ∈ A, (a + b) ^ t - ∑ a ∈ A, (2 * a) ^ t := by
  induction A using Finset.induction_on with
  | empty => rw [Finset.powersetCard_eq_empty.2 (by simp)]; simp
  | insert x A hx ih =>
    have hdisj : Disjoint (A.powersetCard 2) ((A.powersetCard 1).image (insert x)) := by
      rw [Finset.disjoint_left]
      intro s hs hs'
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs'
      exact hx ((Finset.mem_powersetCard.1 hs).1 (Finset.mem_insert_self x u))
    have hinj : Set.InjOn (insert x) (A.powersetCard 1 : Set (Finset ℂ)) := by
      intro u hu v hv huv
      have hu' : x ∉ u := fun h => hx ((Finset.mem_powersetCard.1 hu).1 h)
      have hv' : x ∉ v := fun h => hx ((Finset.mem_powersetCard.1 hv).1 h)
      rw [← Finset.erase_insert hu', ← Finset.erase_insert hv']
      exact congrArg (fun w => w.erase x) huv
    have hcross : ∑ s ∈ (A.powersetCard 1).image (insert x), (s.sum id) ^ t =
        ∑ a ∈ A, (x + a) ^ t := by
      rw [Finset.sum_image hinj, Finset.powersetCard_one, Finset.sum_map]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hxa : x ∉ ({a} : Finset ℂ) := by
        rw [Finset.mem_singleton]; rintro rfl; exact hx ha
      simp [Finset.sum_insert hxa]
    rw [show (2 : ℕ) = Nat.succ 1 from rfl, Finset.powersetCard_succ_insert hx,
      Finset.sum_union hdisj, hcross, mul_add, ih]
    simp only [Finset.sum_insert hx]
    have hsym : ∑ a ∈ A, (a + x) ^ t = ∑ a ∈ A, (x + a) ^ t :=
      Finset.sum_congr rfl fun a _ => by rw [add_comm]
    rw [Finset.sum_add_distrib, hsym, show x + x = 2 * x by ring]
    ring

/-- Binomial expansion of `∑_{a,b} (a+b)^t`. -/
theorem sum_sum_add_pow (A : Finset ℂ) (t : ℕ) :
    ∑ a ∈ A, ∑ b ∈ A, (a + b) ^ t =
      ∑ i ∈ range (t + 1), (t.choose i : ℂ) * psum A i * psum A (t - i) := by
  calc ∑ a ∈ A, ∑ b ∈ A, (a + b) ^ t
      = ∑ a ∈ A, ∑ b ∈ A, ∑ i ∈ range (t + 1), (t.choose i : ℂ) * a ^ i * b ^ (t - i) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [add_pow]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ a ∈ A, ∑ i ∈ range (t + 1), ∑ b ∈ A, (t.choose i : ℂ) * a ^ i * b ^ (t - i) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i ∈ range (t + 1), ∑ a ∈ A, ∑ b ∈ A, (t.choose i : ℂ) * a ^ i * b ^ (t - i) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [psum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm

/-- If two finite sets have the same power sums, every polynomial has the same sum over them. -/
theorem sum_eval_eq {A B : Finset ℂ} (h : ∀ t, psum A t = psum B t) (P : ℂ[X]) :
    ∑ a ∈ A, P.eval a = ∑ b ∈ B, P.eval b := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm, Finset.sum_comm (s := B)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact congrArg _ (h i)

/-- Equal power sums force inclusion (Lagrange-type polynomial vanishing off one point). -/
theorem subset_of_psum_eq {A B : Finset ℂ} (h : ∀ t, psum A t = psum B t) : A ⊆ B := by
  classical
  intro z hz
  by_contra hzB
  set P : ℂ[X] := ∏ w ∈ (A ∪ B).erase z, (X - C w) with hP
  have hev : ∀ y, P.eval y = ∏ w ∈ (A ∪ B).erase z, (y - w) := by
    intro y; simp [hP, Polynomial.eval_prod]
  have hzero : ∀ y ∈ A ∪ B, y ≠ z → P.eval y = 0 := by
    intro y hy hyz
    rw [hev]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hyz, hy⟩) (sub_self y)
  have hz0 : P.eval z ≠ 0 := by
    rw [hev, Finset.prod_ne_zero_iff]
    intro w hw
    exact sub_ne_zero.2 (Finset.ne_of_mem_erase hw).symm
  have hA : ∑ a ∈ A, P.eval a = P.eval z :=
    Finset.sum_eq_single z (fun y hy hyz => hzero y (Finset.mem_union_left _ hy) hyz)
      (fun h' => absurd hz h')
  have hB : ∑ b ∈ B, P.eval b = 0 :=
    Finset.sum_eq_zero fun y hy =>
      hzero y (Finset.mem_union_right _ hy) (by rintro rfl; exact hzB hy)
  exact hz0 (hA ▸ hB ▸ sum_eval_eq h P)

theorem eq_of_psum_eq {A B : Finset ℂ} (h : ∀ t, psum A t = psum B t) : A = B :=
  Finset.Subset.antisymm (subset_of_psum_eq h) (subset_of_psum_eq fun t => (h t).symm)

/-- Equal multisets of pair sums give equal power sums of the pair sums. -/
theorem sum_pairs_pow_eq {A B : Finset ℂ}
    (h : Erdos494.sumMultiset A 2 = Erdos494.sumMultiset B 2) (t : ℕ) :
    ∑ s ∈ A.powersetCard 2, (s.sum id) ^ t = ∑ s ∈ B.powersetCard 2, (s.sum id) ^ t := by
  have := congrArg (fun m : Multiset ℂ => (m.map (· ^ t)).sum) h
  simp only [Erdos494.sumMultiset, Multiset.map_map] at this
  exact this

/-- **Selfridge–Straus** for `k = 2`: if `|A| = |B| = n` is not a power of two and `A`, `B` have
the same multiset of pair sums, then `A = B`. -/
theorem eq_of_sumMultiset_two_eq {n : ℕ} (hn : ∀ l : ℕ, n ≠ 2 ^ l) {A B : Finset ℂ}
    (hA : A.card = n) (hB : B.card = n)
    (h : Erdos494.sumMultiset A 2 = Erdos494.sumMultiset B 2) : A = B := by
  apply eq_of_psum_eq
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | s
    · simp [psum, hA, hB]
    · have key := sum_pairs_pow_eq h (s + 1)
      have eA := two_mul_sum_pairs_pow A (s + 1)
      have eB := two_mul_sum_pairs_pow B (s + 1)
      rw [sum_sum_add_pow, Finset.sum_range_succ, Finset.sum_range_succ'] at eA eB
      have hmid : ∑ i ∈ range s, ((s + 1).choose (i + 1) : ℂ) * psum A (i + 1) *
            psum A (s + 1 - (i + 1)) =
          ∑ i ∈ range s, ((s + 1).choose (i + 1) : ℂ) * psum B (i + 1) *
            psum B (s + 1 - (i + 1)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [ih (i + 1) (by omega), ih (s + 1 - (i + 1)) (by omega)]
      have hA0 : psum A 0 = n := by simp [psum, hA]
      have hB0 : psum B 0 = n := by simp [psum, hB]
      have h2 : ∑ a ∈ A, (2 * a) ^ (s + 1) = 2 ^ (s + 1) * psum A (s + 1) := by
        simp [psum, mul_pow, Finset.mul_sum]
      have h2' : ∑ a ∈ B, (2 * a) ^ (s + 1) = 2 ^ (s + 1) * psum B (s + 1) := by
        simp [psum, mul_pow, Finset.mul_sum]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_zero, Nat.sub_self, hA0, hB0, h2, h2'] at eA eB
      have hne : (2 * n : ℂ) - 2 ^ (s + 1) ≠ 0 := by
        intro h0
        apply hn s
        have : ((2 * n : ℕ) : ℂ) = ((2 ^ (s + 1) : ℕ) : ℂ) := by
          push_cast; exact sub_eq_zero.1 h0
        have := Nat.cast_injective this
        rw [pow_succ] at this
        omega
      have hlin : ((2 * n : ℂ) - 2 ^ (s + 1)) * (psum A (s + 1) - psum B (s + 1)) = 0 := by
        rw [← hmid] at eB
        linear_combination eB - eA + 2 * key
      exact sub_eq_zero.1 ((mul_eq_zero.1 hlin).resolve_left hne)

theorem k_eq_2_card_not_pow_two :
    ∀ card : ℕ, (∀ l : ℕ, card ≠ 2 ^ l) → Erdos494.Erdos494Unique 2 card :=
  fun _ hn _ _ hA hB h => eq_of_sumMultiset_two_eq hn hA hB h

end ErdosSwarm.Erdos494
