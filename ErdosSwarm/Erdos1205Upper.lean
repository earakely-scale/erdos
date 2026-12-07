import FormalConjectures.ErdosProblems.«1205»

/-!
# Erdős Problem 1205: the pigeonhole bound `F(x) ≤ H_x + 1`

`F x` is the largest `k ≤ x` such that some choice of residues `a_n mod n` (`1 ≤ n ≤ x`) makes
every `m ∈ {1, …, x}` satisfy at least `k` of the congruences `m ≡ a_n (mod n)`.

* A class `a mod n` contains at most `⌊x/n⌋ + 1 ≤ x/n + 1` integers of `{1, …, x}`
  (`card_covers_le`): `m ↦ ⌊m/n⌋` is injective on the class and lands in `{0, …, ⌊x/n⌋}`.
* Double counting (`sum_coverage_eq`): `Σ_m coverage(m) = Σ_n #{m : m ≡ a_n (mod n)}`.
* If every `m` is covered `k` times, `x k ≤ Σ_n (x/n + 1) = x H_x + x`, so `k ≤ H_x + 1`.
-/

open Finset

namespace ErdosSwarm.Erdos1205

open _root_.Erdos1205

/-- A residue class modulo `i + 1` contains at most `⌊x/(i+1)⌋ + 1` of the integers
`m + 1 ∈ {1, …, x}`. -/
theorem card_covers_le {x : ℕ} (a : Assignment x) (i : Fin x) [DecidablePred (Covers a · i)] :
    #{m | Covers a m i} ≤ x / (i.1 + 1) + 1 := by
  calc #{m | Covers a m i} ≤ #(range (x / (i.1 + 1) + 1)) := by
        refine card_le_card_of_injOn (fun m : Fin x => (m.1 + 1) / (i.1 + 1)) ?_ ?_
        · intro m _
          simp only [coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
        · intro m hm m' hm' h
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hm hm'
          unfold Covers at hm hm'
          have h1 := Nat.div_add_mod (m.1 + 1) (i.1 + 1)
          have h2 := Nat.div_add_mod (m'.1 + 1) (i.1 + 1)
          simp only at h
          rw [hm, h] at h1
          rw [hm'] at h2
          exact Fin.ext (by omega)
    _ = x / (i.1 + 1) + 1 := card_range _

/-- The same bound over `ℝ`: at most `x/(i+1) + 1`. -/
theorem card_covers_le_real {x : ℕ} (a : Assignment x) (i : Fin x)
    [DecidablePred (Covers a · i)] :
    (#{m | Covers a m i} : ℝ) ≤ (x : ℝ) / ((i.1 : ℝ) + 1) + 1 := by
  have h := card_covers_le a i
  have h' : ((x / (i.1 + 1) : ℕ) : ℝ) ≤ (x : ℝ) / ((i.1 : ℝ) + 1) := by
    have := Nat.cast_div_le (α := ℝ) (m := x) (n := i.1 + 1)
    simpa using this
  calc (#{m | Covers a m i} : ℝ) ≤ ((x / (i.1 + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast h
    _ = ((x / (i.1 + 1) : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ (x : ℝ) / ((i.1 : ℝ) + 1) + 1 := by linarith

/-- **Pigeonhole:** if some assignment covers every `m ∈ {1, …, x}` at least `k` times, then
`k ≤ H_x + 1`. -/
theorem le_harmonic_add_one {x k : ℕ} (hx : 0 < x) (a : Assignment x)
    (ha : ∀ m : Fin x, k ≤ coverage a m) : (k : ℝ) ≤ (harmonic x : ℝ) + 1 := by
  classical
  have hsum : ((x * k : ℕ) : ℝ) ≤ ∑ m : Fin x, (coverage a m : ℝ) := by
    have h : x * k ≤ ∑ m : Fin x, coverage a m := by
      have := card_nsmul_le_sum (univ : Finset (Fin x)) (fun m => coverage a m) k
        (fun m _ => ha m)
      simpa [smul_eq_mul] using this
    exact_mod_cast h
  have hswap : ∑ m : Fin x, (coverage a m : ℝ) =
      ∑ i : Fin x, (#{m | Covers a m i} : ℝ) := by
    simp only [coverage]
    push_cast [card_filter]
    exact sum_comm
  have hbound : ∑ i : Fin x, (#{m | Covers a m i} : ℝ) ≤
      ∑ i : Fin x, ((x : ℝ) / ((i.1 : ℝ) + 1) + 1) :=
    sum_le_sum fun i _ => card_covers_le_real a i
  have heval : ∑ i : Fin x, ((x : ℝ) / ((i.1 : ℝ) + 1) + 1) =
      (x : ℝ) * ((harmonic x : ℝ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (x : ℝ) / ((i : ℝ) + 1) + 1) x, sum_add_distrib,
      sum_const, card_range, harmonic]
    push_cast
    rw [mul_add, mul_sum]
    simp [div_eq_mul_inv]
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have key : (x : ℝ) * k ≤ (x : ℝ) * ((harmonic x : ℝ) + 1) := by
    have e : ((x * k : ℕ) : ℝ) = (x : ℝ) * k := by push_cast; ring
    linarith
  exact le_of_mul_le_mul_left key hxr

/-- **Erdős #1205, pigeonhole bound:** `F(x) ≤ H_x + 1`. -/
theorem F_le_harmonic_add_one (x : ℕ) : (F x : ℝ) ≤ (harmonic x : ℝ) + 1 := by
  classical
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [F_zero]
  have h0 : IsCovering x 0 := ⟨Nat.zero_le _, fun i => ⟨0, by omega⟩, fun _ => Nat.zero_le _⟩
  have hspec : IsCovering x (F x) := by
    unfold F
    exact Nat.findGreatest_spec (Nat.zero_le x) h0
  obtain ⟨_, a, ha⟩ := hspec
  exact le_harmonic_add_one hx a ha

end ErdosSwarm.Erdos1205
