import ErdosSwarm.Erdos5Lower
import FormalConjectures.ErdosProblems.«454»

/-!
# Erdős Problem 454: Pomerance's `2 ≤ limsup (f n - 2 p_n)`

Let `f n = min_{0 < i < n} (p_{n+i} + p_{n-i})` (FC `Erdos454.f`, with `p_0 = 2`). Pomerance
(*The prime number graph*, Math. Comp. 1979) showed `f n ≥ 2 p_n + 2` for infinitely many `n`,
which is FC `erdos_454.variants.two_le_limsup`.

The proof is the strict supporting-line argument for the points `(j, p_j)`:

* `eventually_lt_nth_prime`: `p_j` is superlinear. For every slope `s`, eventually
  `s j + 2 < p_j`, from the accepted `ErdosSwarm.Erdos5.le_nth_prime` (`c j log j ≤ p_j`).
* `exists_strict_convex`: for a slope `s` let `n` be the *largest* minimiser of
  `g j = p_j - s j` (it exists because `g j > g 0` for large `j`). Then `g (n+i) > g n` and
  `g (n-i) ≥ g n`, so `2 p_n < p_{n+i} + p_{n-i}` for `0 < i ≤ n`. The slope `s = p_{N+1} + 1`
  makes `g (N+1) < g j` for every `j ≤ N`, so `n > N`.
* `two_mul_add_two_le_f`: at such an `n ≥ 2`, both `p_{n+i}` and `p_{n-i}` are odd primes, so
  their sum is even and exceeds `2 p_n` by at least `2`. Hence `2 p_n + 2 ≤ f n`.
* `two_le_limsup`: the FC statement, from `Filter.le_limsup_of_frequently_le`.
-/

open Filter

namespace ErdosSwarm.Erdos454

/-- The primes grow superlinearly: for every slope `s`, eventually `s j + 2 < p_j`. -/
theorem eventually_lt_nth_prime (s : ℕ) :
    ∀ᶠ j : ℕ in atTop, s * j + 2 < Nat.nth Nat.Prime j := by
  obtain ⟨c, hc, h⟩ := ErdosSwarm.Erdos5.le_nth_prime
  have hlog : ∀ᶠ j : ℕ in atTop, ((s : ℝ) + 3) / c < Real.log j :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  filter_upwards [h, hlog, eventually_ge_atTop 1] with j hj hl hj1
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hl' : (s : ℝ) + 3 < c * Real.log j := by
    rw [div_lt_iff₀ hc] at hl
    linarith
  have h2 : ((s : ℝ) + 3) * j < c * j * Real.log j := by
    have := mul_lt_mul_of_pos_right hl' (by linarith : (0 : ℝ) < j)
    linarith
  have h3 : ((s * j + 2 : ℕ) : ℝ) < (Nat.nth Nat.Prime j : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast h3

/-- Strict convexity of `j ↦ p_j` at arbitrarily large indices: for every `N` there is
`n > N` with `2 p_n < p_{n+i} + p_{n-i}` for all `0 < i ≤ n`. -/
theorem exists_strict_convex (N : ℕ) :
    ∃ n, N < n ∧ ∀ i, 0 < i → i ≤ n →
      2 * Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + i) + Nat.nth Nat.Prime (n - i) := by
  set p : ℕ → ℕ := Nat.nth Nat.Prime with hp
  set s : ℕ := p (N + 1) + 1 with hs
  let g : ℕ → ℤ := fun j => (p j : ℤ) - s * j
  obtain ⟨B, hB⟩ := eventually_atTop.1 (eventually_lt_nth_prime s)
  have hg0 : ∀ j, B ≤ j → g 0 < g j := by
    intro j hj
    have h := hB j hj
    have hp0 : p 0 = 2 := Nat.nth_prime_zero_eq_two
    simp only [g, hp0]
    push_cast
    have : ((s * j + 2 : ℕ) : ℤ) < (p j : ℤ) := by exact_mod_cast h
    push_cast at this
    linarith
  obtain ⟨m, hm, hmin⟩ :=
    (Finset.range (B + 1)).exists_min_image g ⟨0, Finset.mem_range.2 (Nat.succ_pos B)⟩
  set S := (Finset.range (B + 1)).filter (fun j => g j = g m) with hS
  have hSne : S.Nonempty := ⟨m, Finset.mem_filter.2 ⟨hm, rfl⟩⟩
  set n := S.max' hSne with hn
  have hnS : n ∈ S := S.max'_mem hSne
  have hgn : g n = g m := (Finset.mem_filter.1 hnS).2
  have hg0m : g m ≤ g 0 := hmin 0 (Finset.mem_range.2 (Nat.succ_pos B))
  -- `g n` is the minimum of `g`
  have hle : ∀ j, g n ≤ g j := by
    intro j
    rcases lt_or_ge j (B + 1) with hj | hj
    · rw [hgn]; exact hmin j (Finset.mem_range.2 hj)
    · have := hg0 j (by omega); rw [hgn]; linarith
  -- and every larger index is strictly worse
  have hlt : ∀ j, n < j → g n < g j := by
    intro j hj
    rcases lt_or_ge j (B + 1) with hjB | hjB
    · rcases (hle j).lt_or_eq with h | h
      · exact h
      · exfalso
        have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hjB, by rw [← h, hgn]⟩
        have := S.le_max' j hjS
        omega
    · have := hg0 j (by omega); rw [hgn]; linarith
  refine ⟨n, ?_, ?_⟩
  · -- `g (N+1) < g j` for every `j ≤ N`
    by_contra hcon
    replace hcon := not_lt.1 hcon
    have h1 := hle (N + 1)
    have hpn : (0 : ℤ) ≤ p n := Int.natCast_nonneg _
    have hsn : (s : ℤ) * n + s ≤ s * (N + 1) := by
      have : (n : ℤ) + 1 ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ hcon
      nlinarith [Int.natCast_nonneg s]
    simp only [g] at h1
    push_cast at h1 hsn
    have hs' : (s : ℤ) = p (N + 1) + 1 := by rw [hs]; push_cast; ring
    linarith
  · intro i hi hin
    have h1 := hlt (n + i) (by omega)
    have h2 := hle (n - i)
    simp only [g] at h1 h2
    push_cast [Nat.cast_sub hin] at h1 h2
    have : (2 * p n : ℤ) < p (n + i) + p (n - i) := by linarith
    exact_mod_cast this

/-- FC's `Prime` on `ℕ` (under `open Nat`) is `_root_.Prime`, which agrees with `Nat.Prime`. -/
theorem prime_eq : (_root_.Prime : ℕ → Prop) = Nat.Prime :=
  funext fun _ => propext Nat.prime_iff.symm

/-- `p_k` is odd for `k ≥ 1`. -/
theorem odd_nth_prime {k : ℕ} (hk : 0 < k) : Odd (Nat.nth Nat.Prime k) := by
  have h2 : 2 < Nat.nth Nat.Prime k := by
    have := Nat.nth_strictMono Nat.infinite_setOfPred_prime hk
    rwa [Nat.nth_prime_zero_eq_two] at this
  exact (Nat.prime_nth_prime k).odd_of_ne_two h2.ne'

/-- At a strictly convex index `n ≥ 2`, the parity of odd primes gives `2 p_n + 2 ≤ f n`. -/
theorem two_mul_add_two_le_f {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ i, 0 < i → i < n →
      2 * Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + i) + Nat.nth Nat.Prime (n - i)) :
    2 * Nat.nth Nat.Prime n + 2 ≤ Erdos454.f n := by
  rw [Erdos454.f, if_neg (by omega), prime_eq]
  have : Nonempty {i : Fin n // 0 < (i : ℕ)} := ⟨⟨⟨1, by omega⟩, Nat.one_pos⟩⟩
  apply le_ciInf
  rintro ⟨⟨i, hi⟩, hi0⟩
  have hc := h i hi0 hi
  obtain ⟨a, ha⟩ := odd_nth_prime (k := n + i) (by omega)
  obtain ⟨b, hb⟩ := odd_nth_prime (k := n - i) (by omega)
  show 2 * Nat.nth Nat.Prime n + 2 ≤ Nat.nth Nat.Prime (n + i) + Nat.nth Nat.Prime (n - i)
  omega

/-- Pomerance: `f n - 2 p_n ≥ 2` for infinitely many `n`. -/
theorem frequently_two_mul_add_two_le_f :
    ∃ᶠ n : ℕ in atTop, 2 * Nat.nth Nat.Prime n + 2 ≤ Erdos454.f n := by
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hNn, hconv⟩ := exists_strict_convex (N + 1)
  exact ⟨n, by omega, two_mul_add_two_le_f (by omega) fun i hi hin => hconv i hi hin.le⟩

/-- FC `erdos_454.variants.two_le_limsup` (Pomerance 1979). -/
theorem two_le_limsup : type_of% @_root_.Erdos454.erdos_454.variants.two_le_limsup := by
  apply le_limsup_of_frequently_le _ (by isBoundedDefault)
  refine frequently_two_mul_add_two_le_f.mono fun n hn => ?_
  rw [prime_eq]
  have h : ((Erdos454.f n - 2 * Nat.nth Nat.Prime n : ℕ) : ℕ∞) =
      (Erdos454.f n : ℕ∞) - 2 * (Nat.nth Nat.Prime n : ℕ∞) := by
    push_cast; rfl
  rw [← h]
  exact_mod_cast (by omega : 2 ≤ Erdos454.f n - 2 * Nat.nth Nat.Prime n)

end ErdosSwarm.Erdos454
