import ErdosSwarm.Erdos30CyclicGap
import Mathlib

/-!
# Consecutive arcs of a cyclic Sidon set

Use all strings of one through J successive gaps. Each gap contributes
J(J+1)/2 times to the total length, and an odd arc must contain at least
one odd gap. Reduction modulo the circumference distinguishes the arcs.
This is a finite counting lemma for Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset Fin.NatCast

variable {m : ℕ} [NeZero m]

private theorem gap_index {n : ℕ} (hn : 0 < n)
    (p : Fin (n+1) → ZMod m) (hp : StrictMono fun i => (p i).val)
    (i j : Fin (n+1)) (hji : j ≠ i) :
    (p (i+1) - p i).val ≤ (p j - p i).val := by
  have wrap (a b : Fin (n+1)) (h : a < b) :
      (p a - p b).val = m + (p a).val - (p b).val := by
    have he := sub_ne_zero.mpr (fun e : p b = p a => (hp h).ne (congrArg ZMod.val e.symm))
    rw [← neg_sub (p b), ZMod.neg_val, if_neg he, ZMod.val_sub (hp h).le]
    have hlt : (p a).val < (p b).val := hp h
    have := (p b).val_lt
    omega
  by_cases hi : i = Fin.last n
  · subst i
    have hj := lt_of_le_of_ne (Fin.le_last j) hji
    rw [← finRotate_apply, finRotate_last, wrap _ _ (show (0 : Fin (n+1)) < Fin.last n from hn),
      wrap _ _ hj]
    have := hp.monotone (Fin.zero_le j)
    omega
  have hnext : i < i+1 := by
    rw [Fin.lt_def, Fin.val_add_one, if_neg hi]
    omega
  rw [ZMod.val_sub (hp hnext).le]
  rcases lt_or_gt_of_ne hji with h | h
  · rw [wrap _ _ h]
    have := (p (i+1)).val_lt
    omega
  · rw [ZMod.val_sub (hp h).le]
    have := hp.monotone (show i+1 ≤ j by
      rw [Fin.le_def, Fin.val_add_one, if_neg hi]
      exact h)
    omega

private theorem arc_total {k : ℕ} [NeZero k] (g : Fin k → ℕ) (J : ℕ) :
    (∑ x ∈ range J ×ˢ (univ : Finset (Fin k)), ∑ j ∈ range (x.1+1), g (x.2+Nat.cast j)) =
      J*(J+1)/2 * ∑ i, g i := by
  have tri : (∑ i ∈ range J, (i+1)) = J*(J+1)/2 := by
    have h := sum_range_id (J+1)
    rw [sum_range_succ', Nat.add_sub_cancel, mul_comm (J+1)] at h
    simpa using h
  rw [sum_product, ← tri, sum_mul]
  apply sum_congr rfl
  intro a _
  dsimp only
  rw [sum_comm]
  simp only [← finCycle_apply, Equiv.sum_comp, sum_const, card_range, smul_eq_mul]

/-- Enumerate the gaps in cyclic order with no repetitions, with all
positive arc lengths through J steps distinct across starts and widths. -/
theorem exists_gap_order (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m)))
    (hk : 2 ≤ S.card) (J : ℕ) (hJ : J < S.card) :
    ∃ n : ℕ, S.card = n+1 ∧ ∃ g : Fin (n+1) → ℕ, Function.Injective g ∧
      univ.image g = cyclicGaps S ∧
      Set.InjOn (fun x : ℕ × Fin (n+1) => ∑ j ∈ range (x.1+1), g (x.2+Nat.cast j))
        ↑(range J ×ˢ (univ : Finset (Fin (n+1)))) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show S.card ≠ 0 by omega)
  let : LinearOrder (ZMod m) := LinearOrder.lift' ZMod.val (ZMod.val_injective m)
  let p := S.orderEmbOfFin hn
  have hp : StrictMono fun i => (p i).val := p.strictMono
  have mem (i) : p i ∈ S := S.orderEmbOfFin_mem hn i
  let g (i : Fin (n+1)) := (p (i+1) - p i).val
  have diff (i : Fin (n+1)) (a : ℕ) (ha : a < n+1) (ha' : 0 < a) :
      p (i+Nat.cast a) ≠ p i := by
    intro he
    have h := congrArg Fin.val (add_left_cancel (show i + (Nat.cast a : Fin (n+1)) = i + 0 by
      rw [add_zero]; exact p.injective he))
    rw [Fin.val_natCast, Nat.mod_eq_of_lt ha, Fin.val_zero] at h
    omega
  have one (i : Fin (n+1)) : p (i+1) ≠ p i := by
    simpa using diff i 1 (by omega) (by omega)
  have hg (i) : g i ∈ cyclicGaps S := by
    refine mem_cyclicGaps_iff.mpr ⟨_,mem i,_,mem (i+1),one i,rfl,?_⟩
    intro c hc hne
    obtain ⟨j,rfl⟩ := S.range_orderEmbOfFin hn |>.symm ▸ (show c ∈ (S : Set (ZMod m)) from hc)
    exact gap_index (by omega) p hp i j (fun e => hne (congrArg p e))
  have hi : Function.Injective g := by
    intro i j hij
    have h := ZMod.val_injective m hij
    rcases hS _ (mem (i+1)) _ (mem (j+1)) _ (mem j) _ (mem i)
      (sub_eq_sub_iff_add_eq_add.mp h) with e | e
    · exact p.injective e.2.symm
    · exact absurd e.1 (one i)
  have hcov : univ.image g = cyclicGaps S := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hg i)
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin,
      (card_sum_cyclicGaps S hS hk).1, hn]
  let B := range J ×ˢ (univ : Finset (Fin (n+1)))
  let A (x : ℕ × Fin (n+1)) := ∑ j ∈ range (x.1+1), g (x.2+Nat.cast j)
  have tel (a : ℕ) (i : Fin (n+1)) :
      (↑(∑ j ∈ range a, g (i+Nat.cast j)) : ZMod m) = p (i+Nat.cast a) - p i := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [sum_range_succ, Nat.cast_add, ih, Nat.cast_succ, ← add_assoc]
      unfold g
      rw [ZMod.natCast_zmod_val]
      abel
  have inj : Set.InjOn A B := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb he
    have ha' : a < J := mem_range.mp (mem_product.mp ha).1
    have hb' : b < J := mem_range.mp (mem_product.mp hb).1
    have h := congrArg (Nat.cast : ℕ → ZMod m) he
    simp only [A, tel] at h
    rcases hS _ (mem (i+Nat.cast (a+1))) _ (mem (j+Nat.cast (b+1))) _ (mem j) _ (mem i)
      (sub_eq_sub_iff_add_eq_add.mp h) with e | e
    · obtain rfl := p.injective e.2
      have eq := congrArg Fin.val (add_left_cancel (p.injective e.1))
      rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : a+1 < n+1),
        Nat.mod_eq_of_lt (by omega : b+1 < n+1)] at eq
      exact Prod.ext (by dsimp; omega) rfl
    · exact absurd e.1 (diff i (a+1) (by omega) (by omega))
  exact ⟨n, hn, g, hi, hcov, inj⟩

/-- A set of J times as many positive lengths as marks, with controlled
total length and number of odd lengths. No primality assumption is needed. -/
theorem exists_gap_arcs (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m)))
    (hk : 2 ≤ S.card) (J : ℕ) (hJ : J < S.card) :
    ∃ D : Finset ℕ, (∀ d ∈ D, 0 < d) ∧ D.card = J*S.card ∧
      (∑ d ∈ D, d) = J*(J+1)/2*m ∧
      (∑ d ∈ D, d%2) ≤ J*(J+1)/2 * ∑ g ∈ cyclicGaps S, g%2 := by
  obtain ⟨n, hn, g, hi, hcov, inj⟩ := exists_gap_order S hS hk J hJ
  have hg (i) : g i ∈ cyclicGaps S := hcov ▸ mem_image_of_mem g (mem_univ i)
  have hsum (f : ℕ → ℕ) : (∑ i, f (g i)) = ∑ d ∈ cyclicGaps S, f d := by
    rw [← hcov, sum_image hi.injOn]
  let B := range J ×ˢ (univ : Finset (Fin (n+1)))
  let A (x : ℕ × Fin (n+1)) := ∑ j ∈ range (x.1+1), g (x.2+Nat.cast j)
  change Set.InjOn A B at inj
  refine ⟨B.image A, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨⟨a,i⟩,_,rfl⟩ := mem_image.mp hd
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr (by omega),
      (cut_of_mem_cyclicGaps (hg _)).1⟩
  · rw [card_image_of_injOn inj, card_product, card_range, card_univ, Fintype.card_fin, hn]
  · rw [sum_image inj, arc_total g J, hsum (fun d => d), (card_sum_cyclicGaps S hS hk).2]
  · rw [sum_image inj, ← hsum (fun d => d%2), ← arc_total (fun i => g i % 2) J]
    apply sum_le_sum
    intro x _
    have h (a : ℕ) : (∑ j ∈ range a, g (x.2+Nat.cast j))%2 ≤ ∑ j ∈ range a, g (x.2+Nat.cast j)%2 := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [sum_range_succ, sum_range_succ, Nat.add_mod]
        exact (Nat.mod_le _ _).trans (Nat.add_le_add_right ih _)
    exact h _

end ErdosSwarm.Erdos30
