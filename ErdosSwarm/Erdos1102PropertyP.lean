import FormalConjectures.ErdosProblems.«1102»

/-!
# Erdős #1102: slowly growing sequences with property P

FC's `Erdos1102.HasPropertyP A` says that for every `n ≥ 1` only finitely many `a ∈ A` make
`n + a` squarefree. This file proves FC's solved statement `erdos_1102.exists_sequence_with_P`:
for every `f : ℕ → ℕ` with `f → ∞` and `f j ≠ 0`, some strictly increasing `A` has property P
and `A j / j ≤ f j` for all `j`.

Construction. Let `q i` be the `i`-th prime and `M k = ∏_{i < k} (q i)²`. By the Chinese
remainder theorem pick `r k < M k` with `r k ≡ -(i + 1) (mod (q i)²)` for every `i < k`.
Let `κ j` be the largest `k ≤ j` with `2 M k ≤ f j'` for all `j' ≥ j`; it is monotone and tends
to infinity because `f` does. Put `A j = M (κ j) · j + r (κ j)`.

* `A` is strictly increasing: `A j < M (κ j) (j + 1) ≤ A (j + 1)`, since `M` is monotone.
* Property P: once `κ j ≥ n`, `(q (n - 1))² ∣ n + A j`, so only the finitely many `A j` with
  `κ j < n` can make `n + A j` squarefree.
* Growth: `A j ≤ 2 M (κ j) j ≤ f j · j` when `κ j ≠ 0`, and `A j = j` when `κ j = 0`.
-/

namespace ErdosSwarm.Erdos1102

open Set Filter

/-- The square of the `i`-th prime, the modulus used for the shift `i + 1`. -/
noncomputable def sq (i : ℕ) : ℕ := Nat.nth Nat.Prime i ^ 2

/-- The residue `-(i + 1)` modulo `sq i`. -/
noncomputable def res (i : ℕ) : ℕ := sq i - (i + 1)

theorem sq_ne_zero (i : ℕ) : sq i ≠ 0 :=
  pow_ne_zero _ (Nat.prime_nth_prime i).ne_zero

theorem lt_sq (i : ℕ) : i + 1 < sq i := by
  have h2 := Nat.add_two_le_nth_prime i
  have hp := (Nat.prime_nth_prime i).two_le
  unfold sq
  nlinarith

theorem sq_pairwise (k : ℕ) :
    Set.Pairwise (↑(Finset.range k) : Set ℕ) (Function.onFun Nat.Coprime sq) := by
  intro i _ j _ hij
  have hne : Nat.nth Nat.Prime i ≠ Nat.nth Nat.Prime j :=
    fun h => hij (Nat.nth_injective Nat.infinite_setOfPred_prime h)
  exact Nat.Coprime.pow 2 2
    ((Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)).2 hne)

/-- The product of the first `k` moduli. -/
noncomputable def M (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, sq i

/-- The Chinese-remainder residue for the first `k` moduli. -/
noncomputable def r (k : ℕ) : ℕ :=
  (Nat.chineseRemainderOfFinset res sq (Finset.range k) (fun i _ => sq_ne_zero i)
    (sq_pairwise k)).1

theorem r_modEq {k i : ℕ} (hi : i < k) : r k ≡ res i [MOD sq i] :=
  (Nat.chineseRemainderOfFinset res sq (Finset.range k) (fun i _ => sq_ne_zero i)
    (sq_pairwise k)).2 i (Finset.mem_range.2 hi)

theorem r_lt_M (k : ℕ) : r k < M k :=
  Nat.chineseRemainderOfFinset_lt_prod res sq (fun i _ => sq_ne_zero i) (sq_pairwise k)

theorem M_pos (k : ℕ) : 0 < M k :=
  Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (sq_ne_zero i)

theorem M_mono {k k' : ℕ} (h : k ≤ k') : M k ≤ M k' :=
  Nat.le_of_dvd (M_pos k') (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h))

theorem sq_dvd_M {k i : ℕ} (hi : i < k) : sq i ∣ M k :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi)

open Classical in
/-- The phase of index `j`: the largest `k ≤ j` with `2 M k ≤ f j'` for all `j' ≥ j`. -/
noncomputable def κ (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  Nat.findGreatest (fun k => ∀ j' ≥ j, 2 * M k ≤ f j') j

open Classical in
theorem κ_mono (f : ℕ → ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : κ f j₁ ≤ κ f j₂ :=
  Nat.findGreatest_mono (fun _ hk j' hj' => hk j' (h.trans hj')) h

open Classical in
theorem two_M_κ_le (f : ℕ → ℕ) (j : ℕ) (h0 : κ f j ≠ 0) : 2 * M (κ f j) ≤ f j :=
  Nat.findGreatest_of_ne_zero rfl h0 j le_rfl

open Classical in
theorem le_κ_eventually (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) (K : ℕ) :
    ∃ J, ∀ j ≥ J, K ≤ κ f j := by
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (hf.eventually_ge_atTop (2 * M K))
  refine ⟨max J₀ K, fun j hj => ?_⟩
  exact Nat.le_findGreatest (le_of_max_le_right hj)
    (fun j' hj' => hJ₀ j' ((le_of_max_le_left hj).trans hj'))

/-- The sequence. -/
noncomputable def A (f : ℕ → ℕ) (j : ℕ) : ℕ := M (κ f j) * j + r (κ f j)

theorem A_strictMono (f : ℕ → ℕ) : StrictMono (A f) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have hk := κ_mono f (Nat.le_succ j)
  have h1 : A f j < M (κ f j) * (j + 1) := by
    unfold A
    have := r_lt_M (κ f j)
    rw [Nat.mul_succ]
    omega
  have h2 : M (κ f j) * (j + 1) ≤ M (κ f (j + 1)) * (j + 1) :=
    Nat.mul_le_mul_right _ (M_mono hk)
  unfold A at h1 ⊢
  omega

theorem sq_dvd_add_A (f : ℕ → ℕ) {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ κ f j) :
    sq (n - 1) ∣ n + A f j := by
  have hi : n - 1 < κ f j := by omega
  have hM : M (κ f j) * j ≡ 0 [MOD sq (n - 1)] :=
    Nat.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_left (sq_dvd_M hi) j)
  have hsum := (hM.add (r_modEq hi)).add_right n
  have hres : 0 + res (n - 1) + n = sq (n - 1) := by
    have := lt_sq (n - 1)
    unfold res
    omega
  rw [hres] at hsum
  have h0 : sq (n - 1) ≡ 0 [MOD sq (n - 1)] := Nat.modEq_zero_iff_dvd.2 dvd_rfl
  have := Nat.modEq_zero_iff_dvd.1 (hsum.trans h0)
  unfold A
  rwa [add_comm n]

theorem A_hasPropertyP (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    Erdos1102.HasPropertyP (range (A f)) := by
  intro n hn
  obtain ⟨J, hJ⟩ := le_κ_eventually f hf n
  refine ((Set.finite_Iio J).image (A f)).subset ?_
  rintro _ ⟨⟨j, rfl⟩, hsf⟩
  refine ⟨j, Set.mem_Iio.2 (lt_of_not_ge fun hj => ?_), rfl⟩
  have hdvd := sq_dvd_add_A f hn (hJ j hj)
  have hp := Nat.prime_nth_prime (n - 1)
  have hu := hsf (Nat.nth Nat.Prime (n - 1)) (by simpa [sq, pow_two] using hdvd)
  exact hp.not_isUnit hu

open Classical in
theorem A_le (f : ℕ → ℕ) (h_pos : ∀ n, f n ≠ 0) (j : ℕ) : A f j ≤ f j * j := by
  by_cases h0 : κ f j = 0
  · have hr : r (κ f j) = 0 := by
      rw [h0]
      have := r_lt_M 0
      rw [M, Finset.prod_range_zero] at this
      omega
    have hM : M (κ f j) = 1 := by rw [h0, M, Finset.prod_range_zero]
    have := Nat.one_le_iff_ne_zero.2 (h_pos j)
    unfold A
    rw [hr, hM]
    nlinarith
  · have h2 := two_M_κ_le f j h0
    have hr := r_lt_M (κ f j)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have : κ f 0 = 0 := Nat.le_zero.1 (Nat.findGreatest_le 0)
      exact absurd this h0
    unfold A
    nlinarith

/-- **Erdős #1102**, `exists_sequence_with_P`. -/
theorem exists_sequence_with_P :
    type_of% @_root_.Erdos1102.erdos_1102.exists_sequence_with_P := by
  intro f h_inf h_pos
  refine ⟨A f, A_strictMono f, A_hasPropertyP f h_inf, fun j => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [div_le_iff₀ hj']
    exact_mod_cast A_le f h_pos j

end ErdosSwarm.Erdos1102
