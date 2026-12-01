import FormalConjectures.ErdosProblems.«1088»

/-!
# Erdős #1088: existence of the least cardinality

Lift a point by adjoining its squared norm and a constant coordinate. In these coordinates,
spheres and bisectors are kernels of linear forms. From a sufficiently large finite set we
can extract a large subset on which every linear form either vanishes identically or has
few zeros. Then choose points greedily, avoiding the spheres and bisectors determined by
the points already chosen.
-/

namespace ErdosSwarm.Erdos1088

open scoped Classical EuclideanGeometry Finset
open _root_.Erdos1088

private lemma find_subset {X V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (v : X → V) (K n k : ℕ) (S : Finset X) (W : Submodule ℝ V)
    (hW : ∀ x ∈ S, v x ∈ W) (hdim : Module.finrank ℝ W ≤ k)
    (hS : (K + 1) ^ k * (n + 1) ≤ S.card) :
    ∃ (T : Finset X) (B : ℕ), T ⊆ S ∧ K * B + n < T.card ∧
      ∀ l : V →ₗ[ℝ] ℝ, (∃ x ∈ T, l (v x) ≠ 0) →
        (T.filter fun x => l (v x) = 0).card ≤ B := by
  classical
  induction k generalizing S W with
  | zero =>
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
    refine ⟨S, 0, Finset.Subset.rfl, ?_, ?_⟩
    · simp at hS
      simpa using hS
    · rintro l ⟨x, hx, hx0⟩
      have hv : v x = 0 := by simpa [hbot] using hW x hx
      exact (hx0 (by simp [hv])).elim
  | succ k ih =>
    let B := (K + 1) ^ k * (n + 1)
    by_cases h : ∀ l : V →ₗ[ℝ] ℝ, (∃ x ∈ S, l (v x) ≠ 0) →
        (S.filter fun x => l (v x) = 0).card ≤ B
    · refine ⟨S, B, Finset.Subset.rfl, lt_of_lt_of_le ?_ hS, h⟩
      have hn : n < B := by
        have hp : 0 < (K + 1) ^ k := pow_pos (Nat.succ_pos K) _
        exact (Nat.lt_succ_self n).trans_le (Nat.le_mul_of_pos_left _ hp)
      rw [pow_succ', mul_assoc]
      change K * B + n < (K + 1) * B
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left hn _
    · push Not at h
      obtain ⟨l, ⟨x, hx, hx0⟩, hl⟩ := h
      let S' := S.filter fun y => l (v y) = 0
      let W' := W ⊓ LinearMap.ker l
      have hlt : W' < W := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        have hm : v x ∈ W' := heq ▸ hW x hx
        exact hx0 (LinearMap.mem_ker.mp hm.2)
      have hdim' : Module.finrank ℝ W' ≤ k :=
        Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hdim)
      have hW' : ∀ y ∈ S', v y ∈ W' := by
        intro y hy
        obtain ⟨hyS, hy0⟩ := Finset.mem_filter.mp hy
        exact ⟨hW y hyS, LinearMap.mem_ker.mpr hy0⟩
      obtain ⟨T, bound, hT, hcard, hgood⟩ := ih S' W' hW' hdim' hl.le
      exact ⟨T, bound, hT.trans (Finset.filter_subset _ _), hcard, hgood⟩

variable {d : ℕ}

private abbrev Lift (d : ℕ) := ℝ^d × (ℝ × ℝ)

private noncomputable def lift (x : ℝ^d) : Lift d := (x, ‖x‖ ^ 2, 1)

private noncomputable def sphere (a : ℝ^d) (r : ℝ) : Lift d →ₗ[ℝ] ℝ :=
  (-2 : ℝ) • (innerₗ (ℝ^d) a).comp (LinearMap.fst ℝ _ _) +
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ _ _) +
    (‖a‖ ^ 2 - r ^ 2) • (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ _ _)

private lemma sphere_apply (a x : ℝ^d) (r : ℝ) :
    sphere a r (lift x) = dist a x ^ 2 - r ^ 2 := by
  simp only [sphere, lift, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul, innerₗ_apply_apply, dist_eq_norm,
    norm_sub_sq_real]
  ring

private lemma sphere_eq_zero {a x : ℝ^d} {r : ℝ} (hr : 0 ≤ r) :
    sphere a r (lift x) = 0 ↔ dist a x = r := by
  rw [sphere_apply, sub_eq_zero, sq_eq_sq₀ dist_nonneg hr]

private lemma bisector_eq_zero {a b x : ℝ^d} :
    (sphere a 0 - sphere b 0) (lift x) = 0 ↔ dist a x = dist b x := by
  simpa only [LinearMap.sub_apply, sphere_apply, zero_pow (by decide : 2 ≠ 0),
    sub_zero, sub_eq_zero] using
    (sq_eq_sq₀ (dist_nonneg (x := a) (y := x)) (dist_nonneg (x := b) (y := x)))

private lemma mem_distanceSet {X : Type*} [MetricSpace X] {A : Finset X} {r : ℝ} :
    r ∈ distanceSet A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ dist a b = r := by
  classical
  simp only [distanceSet, Finset.mem_image, Prod.exists, Finset.mem_offDiag]
  aesop

private lemma distanceSet_insert {X : Type*} [MetricSpace X] [DecidableEq X]
    (A : Finset X) {x : X} (hx : x ∉ A) :
    distanceSet (insert x A) = distanceSet A ∪ A.image (fun a => dist a x) := by
  classical
  ext r
  simp only [Finset.mem_union, Finset.mem_image, mem_distanceSet, Finset.mem_insert]
  constructor
  · rintro ⟨a, ha, b, hb, hab, hr⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hab (ha.trans hb.symm)).elim
    · exact Or.inr ⟨b, hb, (dist_comm b x).trans (ha ▸ hr)⟩
    · exact Or.inr ⟨a, ha, hb ▸ hr⟩
    · exact Or.inl ⟨a, ha, b, hb, hab, hr⟩
  · rintro (⟨a, ha, b, hb, hab, hr⟩ | ⟨a, ha, hr⟩)
    · exact ⟨a, Or.inr ha, b, Or.inr hb, hab, hr⟩
    · exact ⟨a, Or.inr ha, x, Or.inl rfl, fun h => hx (h ▸ ha), hr⟩

private lemma distinct_insert {A : Finset (ℝ^d)} {x : ℝ^d} (hx : x ∉ A)
    (hA : PairwiseDistancesDistinct A)
    (hinj : Set.InjOn (fun a => dist a x) (A : Set (ℝ^d)))
    (hnew : ∀ a ∈ A, dist a x ∉ distanceSet A) :
    PairwiseDistancesDistinct (insert x A) := by
  classical
  have hdis : Disjoint (distanceSet A) (A.image fun a => dist a x) := by
    refine Finset.disjoint_left.mpr ?_
    intro r hr hri
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hri
    exact hnew a ha hr
  unfold PairwiseDistancesDistinct distinctDistances at *
  rw [distanceSet_insert A hx, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injOn hinj, hA, Finset.card_insert_of_notMem hx,
    Nat.choose_succ_succ' A.card 1, Nat.choose_one_right, Nat.add_comm]

private lemma choose_next {B : ℕ} {T A : Finset (ℝ^d)} (hAT : A ⊆ T)
    (hzeros : ∀ l : Lift d →ₗ[ℝ] ℝ, (∃ x ∈ T, l (lift x) ≠ 0) →
      (T.filter fun x => l (lift x) = 0).card ≤ B)
    (hsize : (A.card * A.card + A.card * (distanceSet A).card) * B + A.card < T.card) :
    ∃ x ∈ T, x ∉ A ∧ Set.InjOn (fun a => dist a x) (A : Set (ℝ^d)) ∧
      ∀ a ∈ A, dist a x ∉ distanceSet A := by
  classical
  let bisectors := A.offDiag.image fun p => sphere p.1 0 - sphere p.2 0
  let spheres := (A ×ˢ distanceSet A).image fun p => sphere p.1 p.2
  let forms := bisectors ∪ spheres
  have hoff : A.offDiag.card ≤ A.card * A.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨h₁, h₂, _⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_product.mpr ⟨h₁, h₂⟩
  have hforms : forms.card ≤ A.card * A.card + A.card * (distanceSet A).card := by
    calc
      _ ≤ bisectors.card + spheres.card := Finset.card_union_le _ _
      _ ≤ A.offDiag.card + (A ×ˢ distanceSet A).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ _ := by
        rw [Finset.card_product]
        exact Nat.add_le_add_right hoff _
  let bad := forms.biUnion fun l => T.filter fun x => l (lift x) = 0
  have hbad : bad.card ≤ forms.card * B := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun l hl => hzeros l ?_
    rcases Finset.mem_union.mp hl with hb | hs
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨ha, _, hne⟩ := Finset.mem_offDiag.mp hab
      refine ⟨a, hAT ha, fun h => hne (dist_eq_zero.mp ?_)⟩
      simpa only [dist_self, dist_comm b a] using (bisector_eq_zero.mp h).symm
    · obtain ⟨⟨a, r⟩, har, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨ha, hr⟩ := Finset.mem_product.mp har
      obtain ⟨b, _, c, _, hbc, rfl⟩ := mem_distanceSet.mp hr
      refine ⟨a, hAT ha, fun h => hbc (dist_eq_zero.mp ?_)⟩
      simpa only [dist_self] using ((sphere_eq_zero dist_nonneg).mp h).symm
  have hnot : ¬ T ⊆ bad ∪ A := by
    intro h
    exact (not_le_of_gt hsize) <| calc
      T.card ≤ (bad ∪ A).card := Finset.card_le_card h
      _ ≤ bad.card + A.card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (hbad.trans (Nat.mul_le_mul_right B hforms)) _
  obtain ⟨x, hxT, hx⟩ := Finset.not_subset.mp hnot
  simp only [Finset.mem_union, not_or] at hx
  refine ⟨x, hxT, hx.2, ?_, ?_⟩
  · intro a ha b hb heq
    by_contra hne
    apply hx.1
    refine Finset.mem_biUnion.mpr ⟨sphere a 0 - sphere b 0, ?_, ?_⟩
    · apply Finset.mem_union_left spheres
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨hxT, bisector_eq_zero.mpr heq⟩
  · intro a ha hr
    apply hx.1
    refine Finset.mem_biUnion.mpr ⟨sphere a (dist a x), ?_, ?_⟩
    · apply Finset.mem_union_right bisectors
      exact Finset.mem_image.mpr ⟨(a, dist a x), Finset.mem_product.mpr ⟨ha, hr⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨hxT, (sphere_eq_zero dist_nonneg).mpr rfl⟩

private def collisionBound (n : ℕ) : ℕ := n * n + n * n.choose 2

private lemma collisionBound_mono : Monotone collisionBound := by
  intro a b hab
  exact Nat.add_le_add (Nat.mul_le_mul hab hab)
    (Nat.mul_le_mul hab (Nat.choose_le_choose 2 hab))

private lemma build_subset (n B : ℕ) {T : Finset (ℝ^d)}
    (hT : collisionBound n * B + n < T.card)
    (hzeros : ∀ l : Lift d →ₗ[ℝ] ℝ, (∃ x ∈ T, l (lift x) ≠ 0) →
      (T.filter fun x => l (lift x) = 0).card ≤ B) :
    HasSubsetWithDistinctDistances n T := by
  classical
  induction n with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp [PairwiseDistancesDistinct,
      distinctDistances, distanceSet]⟩
  | succ n ih =>
    have hn : collisionBound n * B + n ≤ collisionBound (n + 1) * B + (n + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_right B (collisionBound_mono (Nat.le_succ n)))
        (Nat.le_succ n)
    obtain ⟨A, hAT, hcard, hA⟩ := ih (hn.trans_lt hT)
    have hsize : (A.card * A.card + A.card * (distanceSet A).card) * B + A.card < T.card := by
      have hdist : (distanceSet A).card = A.card.choose 2 := hA
      simpa [hdist, hcard, collisionBound] using hn.trans_lt hT
    obtain ⟨x, hx, hxA, hinj, hnew⟩ := choose_next hAT hzeros hsize
    exact ⟨insert x A, Finset.insert_subset hx hAT, by simp [hxA, hcard],
      distinct_insert hxA hA hinj hnew⟩

theorem f_isLeast (d n : ℕ) : IsLeast (cardSet d n) (f d n) := by
  classical
  unfold f
  apply isLeast_csInf
  let W : Submodule ℝ (Lift d) := ⊤
  let k := Module.finrank ℝ W
  let m := (collisionBound n + 1) ^ k * (n + 1)
  have hp : 0 < (collisionBound n + 1) ^ k := pow_pos (Nat.succ_pos _) _
  have hnm : n ≤ m :=
    (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hp)
  refine ⟨m, hnm, ?_⟩
  intro S hS
  obtain ⟨T, B, hTS, hcard, hzeros⟩ :=
    find_subset lift (collisionBound n) n k S W (fun _ _ => Submodule.mem_top)
      le_rfl hS.ge
  obtain ⟨A, hAT, hAn, hdist⟩ := build_subset n B hcard hzeros
  exact ⟨A, hAT.trans hTS, hAn, hdist⟩

end ErdosSwarm.Erdos1088
