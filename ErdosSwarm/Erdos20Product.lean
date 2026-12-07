import ErdosSwarm.Erdos20LowerF

/-!
# Products of sunflower-free uniform families

On disjoint ground sets, form all unions of a member of each family. In a sunflower
of these unions, the projection to either ground set has a common pairwise intersection.
If two projections coincide, uniformity forces all projections to coincide. Thus at
least one factor contains a sunflower of the original size.
-/

namespace ErdosSwarm.Erdos20

open _root_.Erdos20 (f)

private theorem f_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) : 0 < f n k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (Nat.zero_le _).trans_lt (pow_lt_f (k := j) hn (by omega))

/-- Below the threshold there is a uniform family of at least the given size
containing no sunflower with the specified number of petals. -/
theorem lt_f_iff_exists_sunflower_free {n k t : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    t < f n k ↔ ∃ (α : Type) (F : Set (Set α)),
      (∀ A ∈ F, A.ncard = n) ∧ t ≤ F.ncard ∧
      ¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  classical
  constructor
  · intro h
    by_contra! hall
    apply h.not_ge
    apply Nat.sInf_le
    intro α F ⟨hu, hF⟩
    exact hall α F hu hF
  · rintro ⟨α, F, hu, hF, hfree⟩
    by_contra! h
    exact hfree (Nat.sInf_mem (Nat.nonempty_of_pos_sInf (f_pos hn hk)) F ⟨hu, h.trans hF⟩)

/-- If the projected petals have constant size and a common pairwise intersection,
they must all coincide whenever the target family is sunflower-free. -/
private theorem projection_constant {ι α : Type*} {S : Set ι} {F : Set (Set α)}
    {p : ι → Set α} {K : Set α} {n k : ℕ} (hn : 1 ≤ n)
    (hu : ∀ A ∈ F, A.ncard = n)
    (hfree : ¬ ∃ T ⊆ F, T.ncard = k ∧ IsSunflower T)
    (hcard : S.ncard = k) (hpF : Set.MapsTo p S F)
    (hpair : S.Pairwise fun a b => p a ∩ p b = K) :
    ∀ a ∈ S, ∀ b ∈ S, p a = p b := by
  classical
  by_cases hp : Set.InjOn p S
  · exact (hfree ⟨p '' S, hpF.image_subset, hp.ncard_image.trans hcard, K, hpair.image⟩).elim
  · unfold Set.InjOn at hp
    push Not at hp
    obtain ⟨i, hi, j, hj, heq, hij⟩ := hp
    have hcore : p i = K := by simpa [← heq] using hpair hi hj hij
    have hall (a : ι) (ha : a ∈ S) : p i = p a := by
      by_cases hia : i = a
      · rw [hia]
      · apply Set.eq_of_subset_of_ncard_le
        · rw [hcore, ← hpair hi ha hia]
          exact Set.inter_subset_right
        · rw [hu _ (hpF ha), hu _ (hpF hi)]
        · exact Set.finite_of_ncard_pos (by rwa [hu _ (hpF ha)])
    exact fun a ha b hb => (hall a ha).symm.trans (hall b hb)

/-- The largest sizes of sunflower-free families are supermultiplicative in the rank. -/
theorem pred_f_mul_le_pred_f_add {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    (f n k - 1) * (f m k - 1) ≤ f (n + m) k - 1 := by
  obtain ⟨α, F, huF, hsizeF, hfreeF⟩ := (lt_f_iff_exists_sunflower_free hn hk).mp
    (Nat.sub_lt (f_pos hn hk) Nat.zero_lt_one)
  obtain ⟨β, G, huG, hsizeG, hfreeG⟩ := (lt_f_iff_exists_sunflower_free hm hk).mp
    (Nat.sub_lt (f_pos hm hk) Nat.zero_lt_one)
  let join := (Set.sumEquiv (α := α) (β := β)).symm
  let P := join '' (F ×ˢ G)
  have hlt : (f n k - 1) * (f m k - 1) < f (n + m) k := by
    apply (lt_f_iff_exists_sunflower_free (by omega) hk).mpr
    refine ⟨α ⊕ β, P, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩
      have hfinA := Set.finite_of_ncard_pos (show 0 < A.ncard by rwa [huF A hA])
      have hfinB := Set.finite_of_ncard_pos (show 0 < B.ncard by rwa [huG B hB])
      rw [Set.sumEquiv_symm_apply, Set.ncard_union_eq Set.disjoint_image_inl_image_inr
        (hfinA.image _) (hfinB.image _), Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective, huF A hA, huG B hB]
    · change _ ≤ (join '' (F ×ˢ G)).ncard
      rw [Set.ncard_image_of_injective _ join.injective, Set.ncard_prod]
      exact Nat.mul_le_mul hsizeF hsizeG
    · rintro ⟨S, hSP, hcard, K, hK⟩
      have hparts {A} (hA : A ∈ S) : Set.sumEquiv A ∈ F ×ˢ G := by
        obtain ⟨AB, hAB, heq⟩ := hSP hA
        simpa only [← heq, join, OrderIso.apply_symm_apply] using hAB
      have hleft := projection_constant hn huF hfreeF hcard
        (show Set.MapsTo (Set.preimage (Sum.inl : α → α ⊕ β)) S F from fun _ h => (hparts h).1)
        (fun _ ha _ hb hab => congrArg (Set.preimage Sum.inl) (hK ha hb hab))
      have hright := projection_constant hm huG hfreeG hcard
        (show Set.MapsTo (Set.preimage (Sum.inr : β → α ⊕ β)) S G from fun _ h => (hparts h).2)
        (fun _ ha _ hb hab => congrArg (Set.preimage Sum.inr) (hK ha hb hab))
      obtain ⟨A, hA, B, hB, hne⟩ := (Set.one_lt_ncard_iff_nontrivial_and_finite.mp
        (show 1 < S.ncard by omega)).1
      exact hne (Set.sumEquiv.injective (Prod.ext (hleft A hA B hB) (hright A hA B hB)))
  omega

/-- A single rank gives an exponential lower bound along all its positive multiples. -/
theorem pred_f_pow_le_pred_f_mul {n k r : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hr : 1 ≤ r) :
    (f n k - 1) ^ r ≤ f (n * r) k - 1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr'
    · simp
    · rw [pow_succ, Nat.mul_succ]
      exact (Nat.mul_le_mul_right _ (ih hr')).trans
        (pred_f_mul_le_pred_f_add (Nat.mul_pos hn hr') hn hk)

end ErdosSwarm.Erdos20
