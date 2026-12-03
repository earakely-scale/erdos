import ErdosSwarm.Erdos329
import ErdosSwarm.Erdos329Spacing

/-!
# Prime-square blocks for Erdős problem 329

Any finite Sidon set extends to an infinite Sidon set with upper square-root
density at least `1 / √2`. Suppose the old elements are below `t`. For a large
prime `p`, shift a `t`-spaced Sidon block from `[1, (p - 1)²]` by `p²`.
At the cutoff `2p²` its contribution is at least `p - t` points. Taking
`p ≥ (n + 1)(t + 1)` at stage `n` makes the relative loss tend to zero.
-/

namespace ErdosSwarm.Erdos329

open Filter Finset
open _root_.Erdos329 (sqrtPartialDensity sidonUpperDensity)

private abbrev SidonFinset := {F : Finset ℕ // IsSidon (F : Set ℕ)}

private theorem exists_extension (n : ℕ) (F : SidonFinset) :
    ∃ G : SidonFinset, F.val ⊆ G.val ∧ ∃ N ≥ n,
      (n : ℝ) / (n + 1) / Real.sqrt 2 ≤ sqrtPartialDensity (G.val : Set ℕ) N := by
  let t := F.val.sup id + 1
  have ht : 1 ≤ t := Nat.le_add_left _ _
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes ((n + 1) * (t + 1))
  have htp : t + 1 ≤ p := (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans hlarge
  have hnp : n + 1 ≤ p := (Nat.le_mul_of_pos_right _ (Nat.succ_pos t)).trans hlarge
  obtain ⟨B, hB, hsid, hcard, hgap⟩ := exists_spaced_sidon_prime_sq p hp t
  let D := B.image (p ^ 2 + ·)
  have hD (x : ℕ) (hx : x ∈ D) : p ^ 2 ≤ x ∧ x ≤ p ^ 2 + (p - 1) ^ 2 := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (mem_Icc.mp (hB hb)).2 _⟩
  -- The unused tail of the second square separates mixed sums from sums of two new points.
  have hroom : (p - 1) ^ 2 + 1 + t ≤ p ^ 2 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    simp only [Nat.add_one_sub_one]
    nlinarith
  have hG : IsSidon (↑(F.val ∪ D) : Set ℕ) := by
    rw [coe_union]
    apply sidon_union (t := t) (L := p ^ 2) (U := p ^ 2 + (p - 1) ^ 2 + 1) F.property
    · simpa only [D, coe_image] using Erdos530.isSidon_image_add_left (p ^ 2) hsid
    · intro x hx
      exact Nat.lt_succ_of_le (le_sup (f := id) hx)
    · exact fun x hx => (hD x hx).1
    · exact fun x hx => Nat.lt_succ_of_le (hD x hx).2
    · nlinarith [Nat.mul_le_mul_left p hp.two_le]
    · omega
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      simpa only [add_right_inj, Nat.add_assoc, Nat.add_le_add_iff_left] using hgap a ha b hb
  have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
  refine ⟨⟨F.val ∪ D, hG⟩, subset_union_left, 2 * p ^ 2, by omega, ?_⟩
  let C := (↑(F.val ∪ D) : Set ℕ) ∩ Set.Icc 1 (2 * p ^ 2)
  have hDC : (D : Set ℕ) ⊆ C := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := hD x hx
    exact ⟨mem_union_right _ hx, by omega, by omega⟩
  have hBC : B.card ≤ C.ncard := by
    simpa only [Set.ncard_coe_finset, D, card_image_of_injective _ (add_right_injective (p ^ 2))]
      using Set.ncard_le_ncard hDC ((Set.finite_Icc _ _).subset Set.inter_subset_right)
  have hretained : p ≤ C.ncard + t := by omega
  -- At most t of p points are missing and (n + 1)t ≤ p.
  have hratio : n * p ≤ (n + 1) * C.ncard := by
    nlinarith only [Nat.mul_le_mul_left (n + 1) hretained, hlarge, Nat.zero_le n]
  change (n : ℝ) / (n + 1) / Real.sqrt 2 ≤ C.ncard / Real.sqrt ((2 * p ^ 2 : ℕ) : ℝ)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (Nat.cast_nonneg p), mul_comm (Real.sqrt 2), ← div_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg 2)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [div_le_div_iff₀ (by positivity) hp0, mul_comm (C.ncard : ℝ)]
  exact_mod_cast hratio

private theorem sqrtPartialDensity_mono {B C : Set ℕ} (hBC : B ⊆ C) (N : ℕ) :
    sqrtPartialDensity B N ≤ sqrtPartialDensity C N := by
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hBC)
    ((Set.finite_Icc 1 N).subset Set.inter_subset_right)

private theorem infinite_of_upperDensity_pos {A : Set ℕ} (h : 0 < sidonUpperDensity A) :
    A.Infinite := by
  intro hfin
  have hlim : Tendsto (sqrtPartialDensity A) atTop (nhds 0) := by
    apply squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      (fun N => div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (A.ncard : ℝ))
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Icc 1 N)) hfin
  exact h.not_ge hlim.limsup_eq.le

/-- Every finite Sidon set can be included as a seed in a single infinite Sidon
set of upper square-root density at least `1 / √2`. -/
theorem exists_infinite_sidon_superset_one_div_sqrt_two_le {F : Finset ℕ}
    (hF : IsSidon (F : Set ℕ)) :
    ∃ A : Set ℕ, (F : Set ℕ) ⊆ A ∧ A.Infinite ∧ IsSidon A ∧
      1 / Real.sqrt 2 ≤ sidonUpperDensity A := by
  choose extend hextend using exists_extension
  let stages : ℕ → SidonFinset := Nat.rec ⟨F, hF⟩ extend
  have hmono : Monotone (fun n => (stages n).val) :=
    monotone_nat_of_le_succ fun n => (hextend n (stages n)).1
  let A : Set ℕ := ⋃ n, ((stages n).val : Set ℕ)
  have hsub (n : ℕ) : ((stages n).val : Set ℕ) ⊆ A :=
    Set.subset_iUnion (fun k : ℕ => ((stages k).val : Set ℕ)) n
  have hA : IsSidon A := by
    intro a ha b hb c hc d hd heq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hc
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hd
    exact (stages (i + j + k + l)).property
      a (hmono (by omega : i ≤ _) hi) b (hmono (by omega : j ≤ _) hj)
      c (hmono (by omega : k ≤ _) hk) d (hmono (by omega : l ≤ _) hl) heq
  have hdensity : 1 / Real.sqrt 2 ≤ sidonUpperDensity A := by
    -- An eventual upper bound also bounds the densities at all sufficiently late block endpoints.
    apply le_limsup_of_le (isBoundedUnder_of_eventually_le (a := 2)
      (Eventually.of_forall (sidon_density_le hA)))
    intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.mp hb
    apply le_of_tendsto ((tendsto_natCast_div_add_atTop (1 : ℝ)).div_const (Real.sqrt 2))
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨N, hN, hd⟩ := (hextend n (stages n)).2
    exact hd.trans ((sqrtPartialDensity_mono (hsub (n + 1)) N).trans (hm N (hn.trans hN)))
  exact ⟨A, hsub 0, infinite_of_upperDensity_pos (lt_of_lt_of_le (by positivity) hdensity),
    hA, hdensity⟩

/-- Prime-square blocks give one infinite Sidon set with upper square-root density
at least `1 / √2`. -/
theorem exists_infinite_sidon_one_div_sqrt_two_le :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧ 1 / Real.sqrt 2 ≤ sidonUpperDensity A := by
  obtain ⟨A, _, hA⟩ := exists_infinite_sidon_superset_one_div_sqrt_two_le
    (F := ∅) (by simp [IsSidon])
  exact ⟨A, hA⟩

end ErdosSwarm.Erdos329
