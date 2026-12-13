import FormalConjectures.ErdosProblems.«835»

/-!
# Erdős Problem 835: Johnson's bound for the Johnson graph

The vertices of the Johnson graph `J(n, k)` are the `k`-subsets of `Fin n`; two of them are
adjacent when they meet in `k - 1` points. An independent set of `J(n, k)` is therefore a family
of `k`-sets any two of which meet in at most `k - 2` points, i.e. a binary constant-weight code
of length `n`, weight `k` and distance `≥ 4`. We prove FC's
`Erdos835.indepNum_johnson_le_johnsonBound` (`α(J(n, k)) ≤ johnsonBound n 4 k`), which is
`sorry` upstream.

`card_le_johnsonBound` proves the bound for any family `C` of `k`-subsets of a finset `U` with
`#U = n`, by induction on `n` (the ambient type `Fin N` stays fixed, so no reindexing is needed).
For `k ≥ 2`, count the pairs `(x, s)` with `x ∈ s ∈ C`: there are `#C * k` of them. For each
`x ∈ U`, the sets `s.erase x` with `x ∈ s ∈ C` are distinct `(k - 1)`-subsets of `U.erase x`
(of size `n - 1`) meeting pairwise in at most `k - 3` points, so by induction there are at most
`johnsonBound (n - 1) 4 (k - 1)` of them. Hence `#C * k ≤ n * johnsonBound (n - 1) 4 (k - 1)`,
which is the recursion defining `johnsonBound`. For `k = 1` two distinct singletons would have to
meet in `-1` points, so `#C ≤ 1`; for `k = 0` or `n = 0` the only possible member is `∅`.

As an application we re-prove, without `sorry`, FC's `div_johnsonBound_le_chromaticNum_johnson`
(`⌈C(n, k) / johnsonBound n 4 k⌉ ≤ χ(J(n, k))`) and
`chromaticNumber_johnson_2k_k_lower_bound_odd` (`k + 1 < χ(J(2k, k))` for odd `3 ≤ k ≤ 300`);
upstream both are proved from the `sorry`'d bound. The proofs follow the upstream ones with our
bound in its place.
-/

namespace ErdosSwarm.Erdos835

open Finset SimpleGraph

/-- **Johnson's bound** for families of `k`-subsets of an `n`-element finset `U` any two of which
meet in at most `k - 2` points. -/
theorem card_le_johnsonBound {N : ℕ} : ∀ (n k : ℕ) (U : Finset (Fin N)), #U = n →
    ∀ C : Finset (Finset (Fin N)), (∀ s ∈ C, s ⊆ U ∧ #s = k) →
    (∀ s ∈ C, ∀ t ∈ C, s ≠ t → #(s ∩ t) + 2 ≤ k) →
    #C ≤ Erdos835.johnsonBound n 4 k := by
  intro n
  induction n with
  | zero =>
    intro k U hU C hC _
    have hU' : U = ∅ := card_eq_zero.1 hU
    have hsub : C ⊆ {∅} := by
      intro s hs
      have h := (hC s hs).1
      rw [hU', subset_empty] at h
      simp [h]
    calc #C ≤ #({∅} : Finset (Finset (Fin N))) := card_le_card hsub
      _ = Erdos835.johnsonBound 0 4 k := by simp [Erdos835.johnsonBound]
  | succ n ih =>
    intro k U hU C hC hCC
    cases k with
    | zero =>
      have hsub : C ⊆ {∅} := by
        intro s hs
        simp [card_eq_zero.1 (hC s hs).2]
      calc #C ≤ #({∅} : Finset (Finset (Fin N))) := card_le_card hsub
        _ = Erdos835.johnsonBound (n + 1) 4 0 := by simp [Erdos835.johnsonBound]
    | succ k =>
      rw [Erdos835.johnsonBound]
      split_ifs with hk
      · rw [card_le_one]
        intro s hs t ht
        by_contra hst
        have := hCC s hs t ht hst
        omega
      · rw [Nat.le_div_iff_mul_le (Nat.succ_pos k)]
        have hcount : ∑ x ∈ U, #(C.bipartiteAbove (fun x s => x ∈ s) x) = #C * (k + 1) := by
          rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, sum_const_nat]
          intro s hs
          have hsU : U.bipartiteBelow (fun x s => x ∈ s) s = s := by
            ext x
            simp only [bipartiteBelow, mem_filter, and_iff_right_iff_imp]
            exact fun hx => (hC s hs).1 hx
          rw [hsU, (hC s hs).2]
        have hx : ∀ x ∈ U, #(C.bipartiteAbove (fun x s => x ∈ s) x) ≤
            Erdos835.johnsonBound n 4 k := by
          intro x hxU
          set Cx := C.bipartiteAbove (fun x s => x ∈ s) x with hCx
          have hmem : ∀ s ∈ Cx, s ∈ C ∧ x ∈ s := by
            intro s hs
            simpa [hCx, bipartiteAbove] using hs
          have hinj : Set.InjOn (fun s => s.erase x) (Cx : Set (Finset (Fin N))) := by
            intro s hs t ht hst
            exact erase_injOn' x (hmem s hs).2 (hmem t ht).2 hst
          rw [← card_image_of_injOn hinj]
          apply ih k (U.erase x) (by rw [card_erase_of_mem hxU, hU]; rfl)
          · intro s' hs'
            obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
            obtain ⟨hsC, hxs⟩ := hmem s hs
            refine ⟨erase_subset_erase x (hC s hsC).1, ?_⟩
            rw [card_erase_of_mem hxs, (hC s hsC).2]
            rfl
          · intro s' hs' t' ht' hst'
            obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
            obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
            obtain ⟨hsC, hxs⟩ := hmem s hs
            obtain ⟨htC, hxt⟩ := hmem t ht
            have hst : s ≠ t := fun h => hst' (h ▸ rfl)
            have h1 := hCC s hsC t htC hst
            have h2 : s.erase x ∩ t.erase x = (s ∩ t).erase x := by
              ext y
              simp only [mem_inter, mem_erase]
              tauto
            have h3 : x ∈ s ∩ t := mem_inter.2 ⟨hxs, hxt⟩
            rw [h2, card_erase_of_mem h3]
            have h4 : 1 ≤ #(s ∩ t) := card_pos.2 ⟨x, h3⟩
            omega
        calc #C * (k + 1) = ∑ x ∈ U, #(C.bipartiteAbove (fun x s => x ∈ s) x) := hcount.symm
          _ ≤ ∑ _x ∈ U, Erdos835.johnsonBound n 4 k := sum_le_sum hx
          _ = (n + 1) * Erdos835.johnsonBound n 4 k := by rw [sum_const, hU, smul_eq_mul]

/-- **Johnson's bound** for the independence number of the Johnson graph. -/
theorem indepNum_le_johnsonBound (n k : ℕ) : α(J(n, k)) ≤ Erdos835.johnsonBound n 4 k := by
  obtain ⟨S, hS⟩ := (J(n, k)).exists_isNIndepSet_indepNum
  rw [← hS.card_eq, ← card_map (Function.Embedding.subtype _)]
  apply card_le_johnsonBound n k univ (by simp)
  · intro s hs
    obtain ⟨s', _, rfl⟩ := mem_map.1 hs
    exact ⟨subset_univ _, s'.2⟩
  · intro s hs t ht hst
    obtain ⟨s', hs', rfl⟩ := mem_map.1 hs
    obtain ⟨t', ht', rfl⟩ := mem_map.1 ht
    have hne : s' ≠ t' := fun h => hst (h ▸ rfl)
    have hind := hS.isIndepSet (mem_coe.2 hs') (mem_coe.2 ht') hne
    rcases not_johnson_adj_iff_lt.1 hind with h | h
    · exact absurd h hne
    · simp only [Function.Embedding.coe_subtype]
      omega

/-- FC's `Erdos835.indepNum_johnson_le_johnsonBound`, verbatim. -/
theorem indepNum_johnson_le_johnsonBound :
    type_of% @Erdos835.indepNum_johnson_le_johnsonBound :=
  fun {n k} => indepNum_le_johnsonBound n k

/-- FC's `Erdos835.div_johnsonBound_le_chromaticNum_johnson` without `sorry`: the chromatic number
of `J(n, k)` is at least `C(n, k) / α(J(n, k)) ≥ C(n, k) / johnsonBound n 4 k`. -/
theorem div_johnsonBound_le_chromaticNum_johnson :
    type_of% @Erdos835.div_johnsonBound_le_chromaticNum_johnson := by
  intro n k
  obtain hnk | hkn := lt_or_ge n k
  · simp [Nat.choose_eq_zero_of_lt, *]
  have : Nonempty {s : Finset (Fin n) // #s = k} := by
    simpa [Finset.Nonempty] using Finset.powersetCard_nonempty (s := .univ).2 <| by simpa
  grw [← card_div_indepNum_le_chromaticNumber, indepNum_le_johnsonBound] <;> simp

/-- `johnsonBound n 4 w` is positive when `w ≤ n`. -/
theorem johnsonBound_pos : ∀ n w : ℕ, w ≤ n → 0 < Erdos835.johnsonBound n 4 w := by
  intro n
  induction n with
  | zero => intro w _; simp [Erdos835.johnsonBound]
  | succ n ih =>
    intro w hw
    cases w with
    | zero => simp [Erdos835.johnsonBound]
    | succ w =>
      rw [Erdos835.johnsonBound]
      split_ifs
      · exact Nat.one_pos
      · have h := ih w (by omega)
        exact Nat.div_pos (by nlinarith) (Nat.succ_pos w)

/-- Removing the floors along the chain `(a + j, 2 + j)` of the recursion:
`johnsonBound (a + j) 4 (2 + j) * (2 + j)! * a! ≤ 2 * johnsonBound a 4 2 * (a + j)!`. -/
theorem johnsonBound_chain (a : ℕ) : ∀ j : ℕ,
    Erdos835.johnsonBound (a + j) 4 (2 + j) * (2 + j).factorial * a.factorial ≤
      2 * Erdos835.johnsonBound a 4 2 * (a + j).factorial := by
  intro j
  induction j with
  | zero => simp [Nat.factorial, mul_comm]
  | succ j ih =>
    have hrec : Erdos835.johnsonBound (a + j + 1) 4 (2 + j + 1) =
        (a + j + 1) * Erdos835.johnsonBound (a + j) 4 (2 + j) / (2 + j + 1) := by
      rw [Erdos835.johnsonBound, if_neg (by omega)]
    have hdiv := Nat.div_mul_le_self ((a + j + 1) * Erdos835.johnsonBound (a + j) 4 (2 + j))
      (2 + j + 1)
    show Erdos835.johnsonBound (a + j + 1) 4 (2 + j + 1) * (2 + j + 1).factorial *
        a.factorial ≤ 2 * Erdos835.johnsonBound a 4 2 * (a + j + 1).factorial
    rw [hrec, Nat.factorial_succ (2 + j), Nat.factorial_succ (a + j)]
    calc (a + j + 1) * Erdos835.johnsonBound (a + j) 4 (2 + j) / (2 + j + 1) *
          ((2 + j + 1) * (2 + j).factorial) * a.factorial
        = (a + j + 1) * Erdos835.johnsonBound (a + j) 4 (2 + j) / (2 + j + 1) * (2 + j + 1) *
          ((2 + j).factorial * a.factorial) := by ring
      _ ≤ (a + j + 1) * Erdos835.johnsonBound (a + j) 4 (2 + j) *
          ((2 + j).factorial * a.factorial) := Nat.mul_le_mul_right _ hdiv
      _ = (a + j + 1) * (Erdos835.johnsonBound (a + j) 4 (2 + j) * (2 + j).factorial *
          a.factorial) := by ring
      _ ≤ (a + j + 1) * (2 * Erdos835.johnsonBound a 4 2 * (a + j).factorial) :=
          Nat.mul_le_mul_left _ ih
      _ = 2 * Erdos835.johnsonBound a 4 2 * ((a + j + 1) * (a + j).factorial) := by ring

/-- For odd `k ≥ 3`, `(k + 1) * johnsonBound (2k) 4 k < C(2k, k)`: the first step of the
recursion, `johnsonBound (k + 2) 4 2 = ⌊(k + 2) / 2⌋ = (k + 1) / 2`, loses a factor
`(k + 1) / (k + 2)` against `C(2k, k) / (k + 1)`. -/
theorem mul_johnsonBound_lt_choose (k : ℕ) (hk : 2 < k) (h : Odd k) :
    (k + 1) * Erdos835.johnsonBound (2 * k) 4 k < (2 * k).choose k := by
  obtain ⟨m, rfl⟩ := h
  have hB : Erdos835.johnsonBound (2 * m + 1 + 2) 4 2 = m + 1 := by
    rw [show 2 * m + 1 + 2 = (2 * m + 2) + 1 by ring, Erdos835.johnsonBound, if_neg (by omega)]
    rw [show Erdos835.johnsonBound (2 * m + 2) 4 1 = 1 by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, Erdos835.johnsonBound, if_pos (by omega)]]
    omega
  have hc := johnsonBound_chain (2 * m + 1 + 2) (2 * m + 1 - 2)
  rw [hB, show 2 * m + 1 + 2 + (2 * m + 1 - 2) = 2 * (2 * m + 1) by omega,
    show 2 + (2 * m + 1 - 2) = 2 * m + 1 by omega] at hc
  have hpos := johnsonBound_pos (2 * (2 * m + 1)) (2 * m + 1) (by omega)
  have hch := Nat.choose_mul_factorial_mul_factorial (show 2 * m + 1 ≤ 2 * (2 * m + 1) by omega)
  rw [show 2 * (2 * m + 1) - (2 * m + 1) = 2 * m + 1 by omega] at hch
  rw [← hch, Nat.factorial_succ (2 * m + 1 + 1), Nat.factorial_succ (2 * m + 1)] at hc
  set J := Erdos835.johnsonBound (2 * (2 * m + 1)) 4 (2 * m + 1)
  set C := (2 * (2 * m + 1)).choose (2 * m + 1)
  set F := (2 * m + 1).factorial
  have hF : 0 < F := Nat.factorial_pos _
  have h1 : J * (2 * m + 1 + 1 + 1) * (F * F) ≤ C * (F * F) := by
    have h2 : (J * (2 * m + 1 + 1 + 1) * (F * F)) * (2 * m + 2) ≤ (C * (F * F)) * (2 * m + 2) := by
      calc J * (2 * m + 1 + 1 + 1) * (F * F) * (2 * m + 2)
          = J * F * ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1) * F)) := by ring
        _ ≤ 2 * (m + 1) * (C * F * F) := hc
        _ = C * (F * F) * (2 * m + 2) := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have h3 : J * (2 * m + 1 + 1 + 1) ≤ C := Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos hF hF)
  nlinarith

/-- FC's `Erdos835.johnson_chromaticNumber_odd` (stated with `sorry` upstream):
`k + 1 < χ(J(2k, k))` for every odd `k > 2`, from Johnson's bound. -/
theorem johnson_chromaticNumber_odd :
    type_of% @Erdos835.johnson_chromaticNumber_odd := by
  intro k hk h
  have hlt := mul_johnsonBound_lt_choose k hk h
  have hpos := johnsonBound_pos (2 * k) k (by omega)
  have hceil : k + 1 < ⌈((2 * k).choose k / Erdos835.johnsonBound (2 * k) 4 k : ℚ≥0)⌉₊ := by
    rw [Nat.lt_ceil, lt_div_iff₀ (by exact_mod_cast hpos)]
    exact_mod_cast hlt
  calc ((k + 1 : ℕ) : ℕ∞) < (⌈((2 * k).choose k / Erdos835.johnsonBound (2 * k) 4 k : ℚ≥0)⌉₊ : ℕ∞) :=
        by exact_mod_cast hceil
    _ ≤ J(2 * k, k).chromaticNumber := div_johnsonBound_le_chromaticNum_johnson

/-- FC's `Erdos835.chromaticNumber_johnson_2k_k_lower_bound_odd` (odd `3 ≤ k ≤ 300`) without
`sorry`, as a special case of `johnson_chromaticNumber_odd`. -/
theorem chromaticNumber_johnson_2k_k_lower_bound_odd :
    type_of% @Erdos835.chromaticNumber_johnson_2k_k_lower_bound_odd :=
  fun {k} hk _ hk_odd => johnson_chromaticNumber_odd k (by omega) hk_odd

end ErdosSwarm.Erdos835
