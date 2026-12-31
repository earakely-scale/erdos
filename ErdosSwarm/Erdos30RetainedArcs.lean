import ErdosSwarm.Erdos30GapArcs

/-!
# Counting arcs that avoid specified gaps

Keep a set C of the clockwise gaps and discard r others. For each
width j we can still use k−jr arcs made entirely from C. All these
arcs have distinct lengths, even across widths. Moreover, at each
of the j positions the chosen arcs leave (j−1)r distinct lengths
of C unused. Charging their minimum possible sum improves the bound
on the total length of the discarded gaps.
-/

namespace ErdosSwarm.Erdos30

open Finset Fin.NatCast

private theorem triangular_cost (A : Finset ℕ) (h : ∀ x ∈ A, 0 < x) :
    A.card * (A.card+1) ≤ 2 * ∑ x ∈ A, x := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A hmax ih =>
    have ha := h a (mem_insert_self ..)
    have hA (x) (hx : x ∈ A) := h x (mem_insert_of_mem hx)
    have hb := card_le_card (show A ⊆ Ioo 0 a from fun x hx =>
      mem_Ioo.mpr ⟨hA _ hx, hmax _ hx⟩)
    rw [Nat.card_Ioo] at hb
    have hne : a ∉ A := fun e => (hmax a e).false
    rw [card_insert_of_notMem hne, sum_insert hne]
    nlinarith only [ih hA, show A.card + 1 ≤ a by omega]

private theorem select_starts {n r : ℕ} (g : Fin (n+1) → ℕ)
    (hi : Function.Injective g) {C : Finset ℕ} (hC : C ⊆ univ.image g)
    (hr : C.card + r = n+1) (j : ℕ) :
    ∃ P : Finset (Fin (n+1)), P.card = n+1-j*r ∧
      ∀ i ∈ P, ∀ b ∈ range j, g (i+Nat.cast b) ∈ C := by
  let bad (b : ℕ) := univ.filter fun i => g (i+Nat.cast b) ∉ C
  have cost (b : ℕ) : (bad b).card ≤ r := by
    have h := card_le_card_of_injOn (s := bad b) (t := univ.image g \ C)
      (fun i => g (i+Nat.cast b)) (fun i h => mem_sdiff.mpr
        ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp h).2⟩)
      (fun _ _ _ _ he => add_right_cancel (hi he))
    rw [card_sdiff_of_subset hC, card_image_of_injective _ hi, card_univ,
      Fintype.card_fin] at h
    omega
  have hb : ((range j).biUnion bad).card ≤ j*r := by
    apply card_biUnion_le.trans
    simpa using (sum_le_sum (s := range j) fun b _ => cost b)
  have hk : n+1-j*r ≤ (univ \ (range j).biUnion bad).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨P,hP,hcard⟩ := exists_subset_card_eq hk
  refine ⟨P,hcard,fun i hi' b hb' => ?_⟩
  by_contra hn
  exact (mem_sdiff.mp (hP hi')).2 (mem_biUnion.mpr
    ⟨b,hb',mem_filter.mpr ⟨mem_univ _,hn⟩⟩)

private theorem width_cost {n a r : ℕ} (g : Fin (n+1) → ℕ) (hi : Function.Injective g)
    {C : Finset ℕ} (hp : ∀ c ∈ C, 0 < c) (hr : C.card+r = n+1)
    (ha : (a+1)*r ≤ n+1) {P : Finset (Fin (n+1))} (hc : P.card = n+1-(a+1)*r)
    (hm : ∀ i ∈ P, ∀ b ∈ range (a+1), g (i+Nat.cast b) ∈ C) :
    2 * (∑ i ∈ P, ∑ b ∈ range (a+1), g (i+Nat.cast b)) +
      (a+1) * (a*r * (a*r+1)) ≤ (a+1) * (2 * ∑ c ∈ C, c) := by
  have step (b) (hb : b ∈ range (a+1)) :
      2 * (∑ i ∈ P, g (i+Nat.cast b)) + a*r * (a*r+1) ≤ 2 * ∑ c ∈ C, c := by
    let f (i : Fin (n+1)) := g (i+Nat.cast b)
    have hf : Function.Injective f := fun _ _ e => add_right_cancel (hi e)
    have hsub : P.image f ⊆ C := image_subset_iff.mpr fun i h => hm i h b hb
    have hcard : (C \ P.image f).card = a*r := by
      rw [card_sdiff_of_subset hsub, card_image_of_injective _ hf, hc]
      rw [add_mul, one_mul] at ha ⊢
      omega
    have h := triangular_cost (C \ P.image f) (fun c he => hp c (mem_sdiff.mp he).1)
    rw [hcard] at h
    have he := sum_sdiff (f := fun c => c) hsub
    rw [sum_image hf.injOn] at he
    unfold f at he h
    omega
  rw [sum_comm]
  simpa only [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
    using sum_le_sum step

/-- A lower bound on the sum of any k−r gaps, where k is the number of
marks. In the sums, a indexes arcs of width a+1. -/
theorem retained_gap_sum {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hk : 2 ≤ S.card) {C : Finset ℕ}
    (hC : C ⊆ cyclicGaps S) {r J : ℕ} (hr : C.card+r = S.card)
    (hJ : J < S.card) (hJr : J*r ≤ S.card) :
    let U := ∑ a ∈ range J, (S.card-(a+1)*r)
    U * (U+1) + ∑ a ∈ range J, (a+1) * (a*r * (a*r+1)) ≤
      ∑ a ∈ range J, (a+1) * (2 * ∑ c ∈ C, c) := by
  obtain ⟨n,hn,g,hi,hcov,hinj⟩ := exists_gap_order S hS hk J hJ
  rw [hn] at hr hJr ⊢
  have hp (c) (hc : c ∈ C) := (cut_of_mem_cyclicGaps (hC hc)).1
  rw [← hcov] at hC
  choose P hc hm using fun a : ℕ => select_starts g hi hC hr (a+1)
  let T := (range J).sigma P
  let A (x : Σ _ : ℕ, Fin (n+1)) := ∑ b ∈ range (x.1+1), g (x.2+Nat.cast b)
  have inj : Set.InjOn A T := by
    rintro ⟨a,i⟩ hx ⟨b,j⟩ hy e
    have eq : (a,i) = (b,j) := hinj
      (mem_product.mpr ⟨(mem_sigma.mp hx).1,mem_univ i⟩)
      (mem_product.mpr ⟨(mem_sigma.mp hy).1,mem_univ j⟩) e
    cases eq
    rfl
  have h := triangular_cost (T.image A) (by
    intro d hd
    obtain ⟨⟨a,i⟩,hx,rfl⟩ := mem_image.mp hd
    have hb : 0 ∈ range (a+1) := mem_range.mpr (by omega)
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,hb,hp _ (hm a i (mem_sigma.mp hx).2 0 hb)⟩)
  rw [card_image_of_injOn inj, sum_image inj, card_sigma, sum_sigma] at h
  simp only [hc, A] at h
  apply (Nat.add_le_add_right h _).trans
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun a ha => width_cost g hi hp hr
    ((Nat.mul_le_mul_right r (mem_range.mp ha)).trans hJr) (hc a) (hm a)

end ErdosSwarm.Erdos30
