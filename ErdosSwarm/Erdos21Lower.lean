import ErdosSwarm.Erdos21Choose

/-!
# The Erdős–Lovász lower bound `(8/3) n - 3 ≤ f n` (Erdős #21)

Let `G` be an intersecting family of `n`-sets (`n ≥ 2`) in which every set of at most `k` points
is disjoint from some member. Fix a member `A`. Double counting the pairs `(x, B)` with
`x ∈ A ∩ B` (`A` contributes `n`, every other member at least `1`) gives a point `x` of degree `d`
with `n + |G| ≤ n d + 1` (`exists_deg`). The members avoiding `x` form a family of the same kind
for `k - 1`: a set `S` meeting all of them gives the set `insert x S` meeting all of `G`. So
`|G| = d + |G'|`, and `n d ≥ n + |G| - 1` forces `d ≥ 2`, `d ≥ 3` once `|G| ≥ n + 2`, and
`d ≥ 4` once `|G| ≥ 2n + 2`.

With `a = n / 2 - 1` and `b = (2n - 2 + a) / 3 + 1 + a`, induction on `k` (`greedy`, with the
arithmetic in `step`) gives
`2k + 1 ≤ |G|`, `3k ≤ |G| + a` and `4k ≤ |G| + b`.
An Erdős–Lovász family of order `n` is such a family for `k = n - 1`, and
`4(n - 1) ≤ |F| + b` gives `8n ≤ 3|F| + 9` (`eight_mul_le_card`). The family of all `n`-subsets of
a `(2n - 1)`-set (`isErdosLovaszFamily_powersetCard`) shows the infimum defining `f n` is over a
nonempty set, so `(8/3) n - 3 ≤ f n` (`lower`), which is
`Erdos21.erdos_21.variants.lower`. This is the greedy argument of Erdős and Lovász (1975). For
`n = 3`, `greedy` at `k = 2` gives `|F| ≥ 6`, which is sharp (`f 3 = 6`).
-/

namespace ErdosSwarm.Erdos21.Lower

/-- In an intersecting family of `n`-sets, some point lies in many members:
`n + |G| ≤ n · deg x + 1`. Double count the pairs `(x, B)` with `x ∈ A ∩ B` for a fixed member `A`:
`A` contributes `n` and each other member at least `1`. -/
theorem exists_deg (n : ℕ) (G : Finset (Finset ℕ)) (hsize : ∀ A ∈ G, A.card = n)
    (hmeet : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) (A : Finset ℕ) (hA : A ∈ G) :
    ∃ x, n + G.card ≤ n * (G.filter fun C => x ∈ C).card + 1 := by
  classical
  have hdc : ∑ x ∈ A, (G.filter fun C => x ∈ C).card = ∑ B ∈ G, (A ∩ B).card := by
    simp only [Finset.card_filter, ← Finset.filter_mem_eq_inter]
    exact Finset.sum_comm
  have hlow : n + G.card ≤ ∑ B ∈ G, (A ∩ B).card + 1 := by
    rw [← Finset.add_sum_erase G _ hA, Finset.inter_self, hsize A hA]
    have : (G.erase A).card ≤ ∑ B ∈ G.erase A, (A ∩ B).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun B hB =>
        Finset.card_pos.mpr (hmeet A hA B (Finset.mem_of_mem_erase hB))
    have := Finset.card_erase_add_one hA
    omega
  have hne : A.Nonempty := by simpa using hmeet A hA A hA
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => n + G.card) (g := fun x => n * (G.filter fun C => x ∈ C).card + 1) (by
      rw [Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum, hdc, Finset.sum_const,
        hsize A hA, smul_eq_mul, smul_eq_mul, mul_one]
      calc n * (n + G.card) ≤ n * (∑ B ∈ G, (A ∩ B).card + 1) := Nat.mul_le_mul_left n hlow
        _ = _ := by ring)
  exact ⟨x, hx⟩

/-- The arithmetic step of the greedy bound. -/
theorem step (n k m m' d : ℕ) (hn : 2 ≤ n) (hm : m = d + m')
    (h1 : 2 * k + 1 ≤ m') (h2 : 3 * k ≤ m' + (n / 2 - 1))
    (h3 : 4 * k ≤ m' + ((2 * n - 2 + (n / 2 - 1)) / 3 + 1 + (n / 2 - 1)))
    (hd : n + m ≤ n * d + 1) :
    2 * (k + 1) + 1 ≤ m ∧ 3 * (k + 1) ≤ m + (n / 2 - 1) ∧
      4 * (k + 1) ≤ m + ((2 * n - 2 + (n / 2 - 1)) / 3 + 1 + (n / 2 - 1)) := by
  rcases Nat.lt_or_ge d 4 with h | h
  · interval_cases d <;> omega
  · omega

/-- The greedy bound: an intersecting family of `n`-sets (`n ≥ 2`) in which every set of at most
`k` points misses some member satisfies three linear lower bounds. -/
theorem greedy (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (G : Finset (Finset ℕ))
    (hsize : ∀ A ∈ G, A.card = n) (hmeet : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hmiss : ∀ S : Finset ℕ, S.card ≤ k → ∃ A ∈ G, Disjoint S A) :
    2 * k + 1 ≤ G.card ∧ 3 * k ≤ G.card + (n / 2 - 1) ∧
      4 * k ≤ G.card + ((2 * n - 2 + (n / 2 - 1)) / 3 + 1 + (n / 2 - 1)) := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨A, hA, -⟩ := hmiss ∅ (by simp)
    have := Finset.card_pos.mpr ⟨A, hA⟩
    omega
  | succ k ih =>
    obtain ⟨A, hA, -⟩ := hmiss ∅ (by simp)
    obtain ⟨x, hx⟩ := exists_deg n G hsize hmeet A hA
    obtain ⟨h1, h2, h3⟩ := ih (G.filter fun C => x ∉ C)
      (fun C hC => hsize C (Finset.mem_filter.mp hC).1)
      (fun C hC D hD => hmeet C (Finset.mem_filter.mp hC).1 D (Finset.mem_filter.mp hD).1)
      (fun S hS => by
        obtain ⟨C, hC, hdisj⟩ := hmiss (insert x S)
          ((Finset.card_insert_le x S).trans (by omega))
        rw [Finset.disjoint_insert_left] at hdisj
        exact ⟨C, Finset.mem_filter.mpr ⟨hC, hdisj.1⟩, hdisj.2⟩)
    exact step n k G.card _ _ hn
      (Finset.card_filter_add_card_filter_not (s := G) (fun C => x ∈ C)).symm h1 h2 h3 hx

/-- An Erdős–Lovász family of order `n` has `3|F| ≥ 8n - 9`. -/
theorem eight_mul_le_card (n : ℕ) (F : Finset (Finset ℕ))
    (hF : Erdos21.IsErdosLovaszFamily n F) : 8 * n ≤ 3 * F.card + 9 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · omega
  · have := (greedy n hn (n - 1) F hF.1 hF.2.1 hF.2.2).2.2
    omega

/-- The Erdős–Lovász lower bound `(8/3) n - 3 ≤ f n`, given that some Erdős–Lovász family of
order `n` exists. -/
theorem lower_of_exists (n : ℕ) (h : ∃ F, Erdos21.IsErdosLovaszFamily n F) :
    (8 / 3 : ℝ) * n - 3 ≤ Erdos21.f n := by
  obtain ⟨F, hF⟩ := h
  have hmem := Nat.sInf_mem (s := {m : ℕ | ∃ F : Finset (Finset ℕ),
    Erdos21.IsErdosLovaszFamily n F ∧ F.card = m}) ⟨F.card, F, hF, rfl⟩
  obtain ⟨G, hG, hcard⟩ := hmem
  have h8 := eight_mul_le_card n G hG
  have : (8 * n : ℝ) ≤ 3 * Erdos21.f n + 9 := by
    unfold Erdos21.f
    rw [← hcard]
    exact_mod_cast h8
  linarith

/-- The Erdős–Lovász lower bound `(8/3) n - 3 ≤ f n`. -/
theorem lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ Erdos21.f n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (0 : ℝ) ≤ Erdos21.f 0 := Nat.cast_nonneg _
    push_cast
    linarith
  · exact lower_of_exists n ⟨_, isErdosLovaszFamily_powersetCard n hn⟩

end ErdosSwarm.Erdos21.Lower
