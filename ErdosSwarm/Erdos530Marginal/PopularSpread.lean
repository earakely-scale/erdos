import ErdosSwarm.Erdos530Marginal.HPerfectMarginals
import ErdosSwarm.Erdos530Marginal.PopularComponent

/-!
# Erdős #530: spread the marginals evenly over popular clique components

Paper: `experiments/erdos530/upper-flat-components/NOTES.md`, §2. One finite step towards a Lean proof
of its bound; no bound for Sidon subsets is proved here.

**Lean-checked here**, for a graph `G` on `U` in which every site has fewer than `L` neighbours in `U`, a
selection rule with retention `0 < b < 1`, and `c ≥ 0` with `(1 - (1 - b)^t)² ≤ c t` for all `t ≥ 1`:
* `sum_marg_clique_le`: the marginals on a clique `K ⊆ U` sum to at most `1 - (1 - b)^|K|`.
* `exists_spread_weights`: there are weights `w ≥ 0` on `U` such that the marginals on `U` sum to at most
  `#(walkBad G U θ L) + ∑_{v ∈ U} w v`, and the squares of `w` on every component of the graph of popular
  edges sum to at most `c`.

**Proof.** On a component that is a clique of `t` sites put weight `(1 - (1 - b)^t) / t`, and zero on
every other component. By `isClique_component` the sites of the other components are all in `walkBad`,
and a marginal is at most `1`. On a clique component the weights sum to `1 - (1 - b)^t`, and their squares
to `(1 - (1 - b)^t)² / t ≤ c`. No selection rule with marginals `w` is claimed.
-/

namespace ErdosSwarm.Erdos530Marginal
open Finset
open scoped Classical

/-- **The marginals on a clique**: at most one site of a clique is selected, and only if the clique meets
the retained set. -/
theorem sum_marg_clique_le {G : SimpleGraph ℕ} {U K : Finset ℕ} (hKU : K ⊆ U)
    (hK : G.IsClique (K : Set ℕ)) {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∑ v ∈ K, marg U b sel v ≤ 1 - (1 - b) ^ #K := by
  rw [← bern_disjoint hKU b]
  unfold marg
  rw [← bern_sum, le_sub_iff_add_le, ← bern_add]
  refine (bern_mono U hb0 hb1 fun S hS => ?_).trans (bern_const U b 1).le
  obtain ⟨hs, hi⟩ := hsel S hS
  rw [sum_boole]
  split_ifs with hd
  · rw [filter_eq_empty_iff.2 fun v hv hv' => disjoint_left.1 hd (hs hv') hv]
    simp
  · have : #(K.filter (· ∈ sel S)) ≤ 1 := by
      refine card_le_one.2 fun a ha d hd => ?_
      rw [mem_filter] at ha hd
      by_contra had
      exact hi ha.2 hd.2 had (hK ha.1 hd.1 had)
    rw [add_zero]
    exact_mod_cast this

/-- **Even weights on popular components.** The marginals on `U` cost at most one per site of `walkBad`
plus the total of weights `w ≥ 0` whose squares sum to at most `c` on every popular component. -/
theorem exists_spread_weights {G : SimpleGraph ℕ} {U : Finset ℕ} {θ L : ℕ}
    (hdeg : ∀ v ∈ U, #(U.filter (G.Adj v)) < L) {sel : Finset ℕ → Finset ℕ}
    (hsel : Selection G U sel) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {c : ℝ} (hc : 0 ≤ c)
    (hbc : ∀ t : ℕ, 0 < t → (1 - (1 - b) ^ t) ^ 2 ≤ c * t) :
    ∃ w : ℕ → ℝ, (∀ v ∈ U, 0 ≤ w v) ∧
      ∑ v ∈ U, marg U b sel v ≤ #(walkBad G U θ L) + ∑ v ∈ U, w v ∧
      ∀ v ∈ U, ∑ x ∈ U.filter ((popularOn G U θ).Reachable v), w x ^ 2 ≤ c := by
  set K : ℕ → Finset ℕ := fun v => U.filter ((popularOn G U θ).Reachable v) with hKdef
  have hKU (v : ℕ) : K v ⊆ U := filter_subset _ _
  have hself {v : ℕ} (hv : v ∈ U) : v ∈ K v := mem_filter.2 ⟨hv, .refl _⟩
  have hKeq {v x : ℕ} (hx : x ∈ K v) : K x = K v := by
    have h := (mem_filter.1 hx).2
    exact filter_congr fun y _ => ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩
  set w : ℕ → ℝ := fun v =>
    if G.IsClique (K v : Set ℕ) then (1 - (1 - b) ^ #(K v)) / #(K v) else 0 with hw
  have hpow (t : ℕ) : 0 ≤ 1 - (1 - b) ^ t :=
    sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))
  -- the two sums over a component
  have hpos {v : ℕ} (hv : v ∈ U) : (0 : ℝ) < #(K v) := Nat.cast_pos.2 (card_pos.2 ⟨v, hself hv⟩)
  have hwK {v x : ℕ} (hx : x ∈ K v) : w x = w v := by simp only [hw, hKeq hx]
  refine ⟨w, fun v _ => ?_, ?_, fun v hv => ?_⟩
  · simp only [hw]
    split_ifs
    · exact div_nonneg (hpow _) (Nat.cast_nonneg _)
    · exact le_rfl
  · set Q := U.filter fun v => G.IsClique (K v : Set ℕ) with hQ
    have hbad : ∑ v ∈ U.filter (fun v => ¬ G.IsClique (K v : Set ℕ)), marg U b sel v ≤
        #(walkBad G U θ L) := by
      refine (sum_le_card_nsmul _ _ 1 fun v hv =>
        (marg_mem_Icc hsel hb0.le hb1.le (mem_filter.1 hv).1).2.trans hb1.le).trans ?_
      rw [nsmul_eq_mul, mul_one, Nat.cast_le]
      refine card_le_card fun v hv => ?_
      obtain ⟨hv, hn⟩ := mem_filter.1 hv
      by_contra h
      exact hn ((isClique_component hv h (hdeg v hv)).subset fun x hx =>
        (mem_filter.1 (mem_coe.1 hx)).2)
    have hgood : ∑ v ∈ Q, marg U b sel v ≤ ∑ v ∈ Q, w v := by
      have hmap : ∀ v ∈ Q, K v ∈ Q.image K := fun v hv => mem_image_of_mem K hv
      rw [← sum_fiberwise_of_maps_to hmap, ← sum_fiberwise_of_maps_to hmap]
      refine sum_le_sum fun T hT => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hT
      obtain ⟨haU, hcl⟩ := mem_filter.1 ha
      have hfib : Q.filter (fun v => K v = K a) = K a := by
        ext x
        refine ⟨fun hx => ?_, fun hx => ?_⟩
        · obtain ⟨hx, he⟩ := mem_filter.1 hx
          exact he ▸ hself (mem_filter.1 hx).1
        · exact mem_filter.2 ⟨mem_filter.2 ⟨hKU a hx, by rwa [hKeq hx]⟩, hKeq hx⟩
      rw [hfib]
      refine (sum_marg_clique_le (hKU a) hcl hsel hb0.le hb1.le).trans_eq ?_
      rw [sum_congr rfl fun x hx => hwK hx, sum_const, nsmul_eq_mul]
      simp only [hw, if_pos hcl]
      rw [mul_div_cancel₀ _ (hpos haU).ne']
    have hwQ : ∑ v ∈ Q, w v ≤ ∑ v ∈ U, w v := by
      refine le_of_eq ?_
      rw [hQ, sum_filter]
      refine sum_congr rfl fun v _ => ?_
      simp only [hw]
      split_ifs <;> rfl
    rw [← sum_filter_not_add_sum_filter U fun v => G.IsClique (K v : Set ℕ)]
    exact add_le_add hbad (hgood.trans hwQ)
  · change ∑ x ∈ K v, w x ^ 2 ≤ c
    rw [sum_congr rfl fun x hx => by rw [hwK hx], sum_const, nsmul_eq_mul]
    by_cases hcl : G.IsClique (K v : Set ℕ)
    · have h := hbc _ (card_pos.2 ⟨v, hself hv⟩)
      have h0 := hpos hv
      simp only [hw, if_pos hcl]
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    · simp only [hw, if_neg hcl]
      simpa using hc

end ErdosSwarm.Erdos530Marginal
