import FormalConjectures.ErdosProblems.«712»

/-!
# Erdős Problem 712: the normalised clique extremal numbers converge

FC's textbook variant `Erdos712.erdos_712.variants.limit_exists`: for all `r k`,
`ex_r(n, K_k^r) / C(n, r)` tends to a limit in `[0, 1]`.

This is the averaging argument of Katona, Nemetz and Simonovits (1964). Take an admissible
`r`-graph `H` on `n + 1` vertices. Deleting a vertex `v` leaves the edges avoiding `v`, which form
an admissible `r`-graph on `n` vertices (`restrictAway`), so there are at most `ex(n)` of them.
Each edge avoids exactly `n + 1 - r` vertices, so summing over `v` gives
`|H| (n + 1 - r) ≤ (n + 1) ex(n)`. With `C(n, r) (n + 1) = C(n + 1, r) (n + 1 - r)` the ratio
`ex(n) / C(n, r)` is antitone from `n = r` on. It lies in `[0, 1]`, so it converges, and the
limit lies in `[0, 1]`.
-/

namespace ErdosSwarm.Erdos712

open Finset Filter Topology

/-- The vertices of `Fin n` that `v.succAbove` sends into `e`: `e` seen after deleting `v`. -/
def restrictAway {n : ℕ} (v : Fin (n + 1)) (e : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun x => v.succAbove x ∈ e

lemma map_restrictAway {n : ℕ} {v : Fin (n + 1)} {e : Finset (Fin (n + 1))} (hv : v ∉ e) :
    (restrictAway v e).map (Fin.succAboveEmb v) = e := by
  ext y
  simp only [restrictAway, Finset.mem_map, mem_filter, mem_univ, true_and, Fin.succAboveEmb_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    have hyv : y ≠ v := fun h => hv (h ▸ hy)
    obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hyv
    exact ⟨x, hy, rfl⟩

lemma card_restrictAway {n : ℕ} {v : Fin (n + 1)} {e : Finset (Fin (n + 1))} (hv : v ∉ e) :
    (restrictAway v e).card = e.card := by
  conv_rhs => rw [← map_restrictAway hv]
  rw [card_map]

/-- Every admissible family has at most `extremalNumber` edges. -/
lemma card_le_extremalNumber {n r : ℕ} {P : Finset (Finset (Fin n)) → Prop}
    {H : Finset (Finset (Fin n))} (h1 : H ⊆ (univ : Finset (Fin n)).powersetCard r) (h2 : P H) :
    H.card ≤ Hypergraph.extremalNumber n r P := by
  classical
  unfold Hypergraph.extremalNumber
  apply le_sup (f := card)
  rw [mem_filter, mem_powerset]
  exact ⟨h1, h2⟩

/-- A bound `|H| d ≤ m` for every admissible family bounds `extremalNumber * d`. -/
lemma extremalNumber_mul_le {n r d m : ℕ} {P : Finset (Finset (Fin n)) → Prop}
    (h : ∀ H : Finset (Finset (Fin n)), H ⊆ (univ : Finset (Fin n)).powersetCard r → P H →
      H.card * d ≤ m) :
    Hypergraph.extremalNumber n r P * d ≤ m := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rw [← Nat.le_div_iff_mul_le hd]
  unfold Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  rw [mem_filter, mem_powerset] at hH
  rw [Nat.le_div_iff_mul_le hd]
  exact h H hH.1 hH.2

/-- `ex_r(n, K_k^r) ≤ C(n, r)`. -/
theorem cliqueExtremalNumber_le_choose (n r k : ℕ) :
    Hypergraph.cliqueExtremalNumber n r k ≤ n.choose r := by
  have := extremalNumber_mul_le (n := n) (r := r) (d := 1) (m := n.choose r)
    (P := fun H ↦ ¬ H.ContainsCompleteHypergraph r k) (fun H hH _ => by
      rw [mul_one]
      calc H.card ≤ ((univ : Finset (Fin n)).powersetCard r).card := card_le_card hH
        _ = n.choose r := by rw [card_powersetCard, card_univ, Fintype.card_fin])
  simpa [Hypergraph.cliqueExtremalNumber] using this

/-- Deleting a vertex: the edges of an admissible `H` avoiding `v` form an admissible family on
`n` vertices, so there are at most `ex_r(n, K_k^r)` of them. -/
theorem card_filter_not_mem_le {n r k : ℕ} {H : Finset (Finset (Fin (n + 1)))}
    (hH : H ⊆ (univ : Finset (Fin (n + 1))).powersetCard r)
    (hfree : ¬ H.ContainsCompleteHypergraph r k) (v : Fin (n + 1)) :
    (H.filter fun e => v ∉ e).card ≤ Hypergraph.cliqueExtremalNumber n r k := by
  have hinj :
      Set.InjOn (restrictAway v) (H.filter fun e => v ∉ e : Set (Finset (Fin (n + 1)))) := by
    intro e he f hf hef
    simp only [coe_filter, Set.mem_ofPred_eq] at he hf
    rw [← map_restrictAway he.2, ← map_restrictAway hf.2, hef]
  rw [← card_image_of_injOn hinj]
  apply card_le_extremalNumber
  · intro T hT
    obtain ⟨e, he, rfl⟩ := mem_image.1 hT
    rw [mem_filter] at he
    have hr := (mem_powersetCard.1 (hH he.1)).2
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_restrictAway he.2, hr]⟩
  · rintro ⟨S, hS, hSH⟩
    apply hfree
    refine ⟨S.map (Fin.succAboveEmb v), by rw [card_map, hS], ?_⟩
    intro T' hT'
    rw [mem_powersetCard] at hT'
    have hvT' : v ∉ T' := by
      intro hv
      obtain ⟨x, -, hx⟩ := Finset.mem_map.1 (hT'.1 hv)
      exact Fin.succAbove_ne v x hx
    have hT : restrictAway v T' ∈ S.powersetCard r := by
      rw [mem_powersetCard]
      refine ⟨?_, by rw [card_restrictAway hvT', hT'.2]⟩
      intro x hx
      simp only [restrictAway, mem_filter, mem_univ, true_and] at hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 (hT'.1 hx)
      rw [Fin.succAboveEmb_apply] at hyx
      rwa [← Fin.succAbove_right_injective hyx]
    obtain ⟨e, he, hee⟩ := mem_image.1 (hSH hT)
    rw [mem_filter] at he
    have heT : e = T' := by rw [← map_restrictAway he.2, hee, map_restrictAway hvT']
    exact heT ▸ he.1

/-- The averaging inequality `ex(n + 1) (n + 1 - r) ≤ (n + 1) ex(n)`. -/
theorem cliqueExtremalNumber_succ_mul_le (n r k : ℕ) :
    Hypergraph.cliqueExtremalNumber (n + 1) r k * (n + 1 - r) ≤
      (n + 1) * Hypergraph.cliqueExtremalNumber n r k := by
  apply extremalNumber_mul_le
  intro H hH hfree
  have hsum : ∑ v : Fin (n + 1), (H.filter fun e => v ∉ e).card = H.card * (n + 1 - r) := by
    simp only [card_filter]
    rw [sum_comm, card_eq_sum_ones, sum_mul, one_mul]
    apply sum_congr rfl
    intro e he
    rw [← card_filter, filter_not, filter_mem_eq_inter, univ_inter,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      (mem_powersetCard.1 (hH he)).2]
  calc H.card * (n + 1 - r) = ∑ v : Fin (n + 1), (H.filter fun e => v ∉ e).card := hsum.symm
    _ ≤ ∑ _v : Fin (n + 1), Hypergraph.cliqueExtremalNumber n r k :=
        sum_le_sum fun v _ => card_filter_not_mem_le hH hfree v
    _ = (n + 1) * Hypergraph.cliqueExtremalNumber n r k := by simp

/-- From `n = r` on, `ex_r(n, K_k^r) / C(n, r)` is antitone. -/
theorem ratio_succ_le {n r : ℕ} (k : ℕ) (hn : r ≤ n) :
    (Hypergraph.cliqueExtremalNumber (n + 1) r k : ℝ) / (n + 1).choose r ≤
      (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r := by
  have hc : 0 < n.choose r := Nat.choose_pos hn
  have hc' : 0 < (n + 1).choose r := Nat.choose_pos (by omega)
  have hd : 0 < n + 1 - r := by omega
  have key := cliqueExtremalNumber_succ_mul_le n r k
  have hid := Nat.choose_mul_succ_eq n r
  have hnat : Hypergraph.cliqueExtremalNumber (n + 1) r k * n.choose r ≤
      Hypergraph.cliqueExtremalNumber n r k * (n + 1).choose r := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc Hypergraph.cliqueExtremalNumber (n + 1) r k * n.choose r * (n + 1 - r)
        = Hypergraph.cliqueExtremalNumber (n + 1) r k * (n + 1 - r) * n.choose r := by ring
      _ ≤ (n + 1) * Hypergraph.cliqueExtremalNumber n r k * n.choose r :=
          Nat.mul_le_mul_right _ key
      _ = Hypergraph.cliqueExtremalNumber n r k * (n.choose r * (n + 1)) := by ring
      _ = Hypergraph.cliqueExtremalNumber n r k * ((n + 1).choose r * (n + 1 - r)) := by rw [hid]
      _ = Hypergraph.cliqueExtremalNumber n r k * (n + 1).choose r * (n + 1 - r) := by ring
  rw [div_le_div_iff₀ (by exact_mod_cast hc') (by exact_mod_cast hc)]
  exact_mod_cast hnat

/-- FC `Erdos712.erdos_712.variants.limit_exists`. -/
theorem limit_exists (r k : ℕ) :
    ∃ π ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r)
        atTop (𝓝 π) := by
  set a : ℕ → ℝ := fun n ↦ (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r with ha
  have hbound : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos (n.choose r) with h0 | hpos
    · simp [ha, h0]
    · exact div_le_one_of_le₀ (by exact_mod_cast cliqueExtremalNumber_le_choose n r k)
        (by positivity)
  have hanti : Antitone fun m ↦ a (m + r) := by
    apply antitone_nat_of_succ_le
    intro m
    have e : m + 1 + r = (m + r) + 1 := by ring
    simp only [ha, e]
    exact ratio_succ_le k (by omega)
  have hbdd : BddBelow (Set.range fun m ↦ a (m + r)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact (hbound _).1⟩
  have ht := tendsto_atTop_ciInf hanti hbdd
  rw [tendsto_add_atTop_iff_nat r] at ht
  exact ⟨_, isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hbound), ht⟩

end ErdosSwarm.Erdos712
