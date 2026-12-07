import ErdosSwarm.Erdos530Gap96.RepBounds
import ErdosSwarm.Erdos530Gap103.IncidenceList

/-!
# W3a: common hits of two distinct integer isometries (Erdős #530, 24/25 plan)

`experiments/erdos530/upper-deletion-sharper/NOTES.md` §3, first paragraph of the proof of the
distance-packing lemma: *images of `S` under two distinct isometries meet in at most `J`
points, by (4) applied to their composition with an inverse.*

For finite `S, B ⊆ ℕ` and the integer isometries `iso g z = ±z + t` of `Erdos530Gap103`, let
`x` be a common hit of `g ≠ g'`, so `iso g x = a` and `iso g' x = a'` with `a, a' ∈ S`.

* Same sign, shifts `t' < t`: `a − a' = t − t' > 0`, so `(a, a')` is one of the `diffCount S d`
  representations of `d = t − t'` (`card_hits_inter_le_diffCount`).
* Opposite signs `(false, t)`, `(true, t')`: `a + a' = t + t'`, so `(a, a')` is one of the
  ordered representations counted by `sumCount S (t + t')`, the diagonal `a = a'` included
  (`card_hits_inter_le_sumCount`).

In both cases `x ↦ (a, a')` is injective on the common hits, because `iso g` is injective.
Seeds need not be Sidon: repeated differences and diagonal sums are allowed.

`card_hits_inter_le` gives the bound `J` from the two hypotheses of (4), and
`card_hits_inter_le_multBound` instantiates it at `J = multBound (√M)` through W1's
`rep_bounds`.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap103

/-- An isometry is injective on `ℕ`. -/
theorem iso_natCast_injective (g : Bool × ℤ) : Function.Injective fun x : ℕ => iso g x := by
  intro x y h
  rcases g with ⟨s, t⟩
  cases s <;> simp only [iso, Bool.false_eq_true, ↓reduceIte] at h <;> omega

/-- Same sign, shifts `t' < t`: the common hits inject into the representations
`a = a' + (t − t')` of `S`. -/
theorem card_hits_inter_le_diffCount (S B : Finset ℕ) (s : Bool) {t t' : ℤ} (htt : t' < t) :
    (hits S B (s, t) ∩ hits S B (s, t')).card ≤ diffCount S (t - t').toNat := by
  classical
  unfold diffCount
  refine card_le_card_of_injOn
    (fun x => ((iso (s, t) x).toNat, (iso (s, t') x).toNat)) ?_ ?_
  · intro x hx
    rw [mem_coe, mem_inter, mem_hits, mem_hits] at hx
    obtain ⟨⟨-, a, ha, hxa⟩, -, a', ha', hxa'⟩ := hx
    have hdiff : (a : ℤ) = a' + (t - t') := by
      rw [← hxa, ← hxa']
      cases s <;> simp only [iso, Bool.false_eq_true, ↓reduceIte] <;> ring
    rw [mem_coe, mem_filter, mem_product]
    simp only [hxa, hxa', Int.toNat_natCast]
    exact ⟨⟨ha, ha'⟩, by omega⟩
  · intro x hx y hy hxy
    rw [mem_coe, mem_inter, mem_hits, mem_hits] at hx hy
    obtain ⟨⟨-, a, -, hxa⟩, -⟩ := hx
    obtain ⟨⟨-, b, -, hyb⟩, -⟩ := hy
    have h1 : (iso (s, t) x).toNat = (iso (s, t) y).toNat := congrArg Prod.fst hxy
    rw [hxa, hyb, Int.toNat_natCast, Int.toNat_natCast] at h1
    apply iso_natCast_injective (s, t)
    simp only [hxa, hyb, h1]

/-- Opposite signs: the common hits of `(false, t)` and `(true, t')` inject into the ordered
representations `a + a' = t + t'` of `S`, the diagonal `a = a'` included. -/
theorem card_hits_inter_le_sumCount (S B : Finset ℕ) (t t' : ℤ) :
    (hits S B (false, t) ∩ hits S B (true, t')).card ≤ sumCount S (t + t').toNat := by
  classical
  unfold sumCount
  refine card_le_card_of_injOn
    (fun x => ((iso (false, t) x).toNat, (iso (true, t') x).toNat)) ?_ ?_
  · intro x hx
    rw [mem_coe, mem_inter, mem_hits, mem_hits] at hx
    obtain ⟨⟨-, a, ha, hxa⟩, -, a', ha', hxa'⟩ := hx
    have hsum : (a : ℤ) + a' = t + t' := by
      rw [← hxa, ← hxa']
      simp only [iso, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [mem_coe, mem_filter, mem_product]
    simp only [hxa, hxa', Int.toNat_natCast]
    exact ⟨⟨ha, ha'⟩, by omega⟩
  · intro x hx y hy hxy
    rw [mem_coe, mem_inter, mem_hits, mem_hits] at hx hy
    obtain ⟨⟨-, a, -, hxa⟩, -⟩ := hx
    obtain ⟨⟨-, b, -, hyb⟩, -⟩ := hy
    have h1 : (iso (false, t) x).toNat = (iso (false, t) y).toNat := congrArg Prod.fst hxy
    rw [hxa, hyb, Int.toNat_natCast, Int.toNat_natCast] at h1
    apply iso_natCast_injective (false, t)
    simp only [hxa, hyb, h1]

/-- **W3a, common hits.** If every positive difference and every sum has at most `J`
(ordered) representations in `S`, two distinct integer isometries have at most `J` common
hits in `B`. -/
theorem card_hits_inter_le {S B : Finset ℕ} {J : ℝ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J)
    {g g' : Bool × ℤ} (hne : g ≠ g') :
    ((hits S B g ∩ hits S B g').card : ℝ) ≤ J := by
  rcases g with ⟨s, t⟩
  rcases g' with ⟨s', t'⟩
  by_cases hs : s = s'
  · subst hs
    have htt : t ≠ t' := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne htt with h | h
    · rw [inter_comm]
      refine le_trans ?_ (hdiff (t' - t).toNat (by omega))
      exact_mod_cast card_hits_inter_le_diffCount S B s h
    · refine le_trans ?_ (hdiff (t - t').toNat (by omega))
      exact_mod_cast card_hits_inter_le_diffCount S B s h
  · cases s <;> cases s'
    · exact absurd rfl hs
    · refine le_trans ?_ (hsum (t + t').toNat)
      exact_mod_cast card_hits_inter_le_sumCount S B t t'
    · rw [inter_comm]
      refine le_trans ?_ (hsum (t' + t).toNat)
      exact_mod_cast card_hits_inter_le_sumCount S B t' t
    · exact absurd rfl hs

/-- **W3a at the plan's parameters.** Under W1's hypotheses, two distinct integer isometries
have at most `J = multBound (√M)` common hits, by (4) from `rep_bounds`. -/
theorem card_hits_inter_le_multBound {M : ℕ} {U S B : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M) (hS : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ))
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2))
    {g g' : Bool × ℤ} (hne : g ≠ g') :
    ((hits S B g ∩ hits S B g').card : ℝ) ≤ multBound (Real.sqrt M) :=
  have h := rep_bounds hm hU hn hS hind hquads
  card_hits_inter_le h.2.1 h.2.2 hne

/-! ### The bounds are attained without a Sidon hypothesis -/

/-- Same sign, repeated differences: in `S = B = {0, 1, 2, 3}` the difference `1` has three
representations, and `z ↦ z + 1` and the identity have three common hits. -/
example : (hits {0, 1, 2, 3} {0, 1, 2, 3} (false, 1) ∩ hits {0, 1, 2, 3} {0, 1, 2, 3} (false, 0)).card =
    diffCount {0, 1, 2, 3} 1 := by
  have h : hits {0, 1, 2, 3} {0, 1, 2, 3} (false, 1) ∩ hits {0, 1, 2, 3} {0, 1, 2, 3} (false, 0) =
      {0, 1, 2} := by
    ext x
    simp [mem_hits, iso]
    omega
  rw [h]
  decide

/-- Opposite signs, a diagonal sum: in `S = B = {0, 1, 2}` the sum `2` has the three ordered
representations `(0, 2), (1, 1), (2, 0)`, and the identity and `z ↦ 2 − z` have three common
hits, among them the fixed point `1`. -/
example : (hits {0, 1, 2} {0, 1, 2} (false, 0) ∩ hits {0, 1, 2} {0, 1, 2} (true, 2)).card =
    sumCount {0, 1, 2} 2 := by
  have h : hits {0, 1, 2} {0, 1, 2} (false, 0) ∩ hits {0, 1, 2} {0, 1, 2} (true, 2) =
      {0, 1, 2} := by
    ext x
    simp [mem_hits, iso]
    omega
  rw [h]
  decide

end ErdosSwarm.Erdos530Gap96
